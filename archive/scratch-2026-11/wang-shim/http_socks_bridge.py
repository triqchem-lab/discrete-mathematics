#!/usr/bin/env python3
"""http_socks_bridge.py — 迷你 HTTP CONNECT/绝对URI 代理桥: 本地 HTTP 代理 → 上游 SOCKS5。
零依赖(asyncio)。为 bazel 的下载器提供标准 http 代理入口(其不支持 socks5h 方案)。
用法: python3 http_socks_bridge.py [本地端口=3128] [socks地址=127.0.0.1:10808]
"""
import asyncio
import struct
import sys

LOCAL_PORT = int(sys.argv[1]) if len(sys.argv) > 1 else 3128
SOCKS_HOST, SOCKS_PORT = ("127.0.0.1", int(sys.argv[2]) if len(sys.argv) > 2 else 10808)


async def socks5_connect(target_host, target_port):
    """连上游 SOCKS5, 完成 CONNECT 握手, 返回读写流"""
    r, w = await asyncio.open_connection(SOCKS_HOST, SOCKS_PORT)
    # greeting: 无认证
    w.write(b"\x05\x01\x00")
    await w.drain()
    resp = await r.readexactly(2)
    assert resp == b"\x05\x00", resp
    # CONNECT 域名方式(避免本地解析)
    w.write(b"\x05\x01\x00\x03" + bytes([len(target_host)]) +
            target_host.encode() + struct.pack(">H", target_port))
    await w.drain()
    resp = await r.readexactly(10)
    assert resp[0:2] == b"\x05\x00", resp
    return r, w


async def pipe(r, w):
    try:
        while True:
            data = await r.read(65536)
            if not data:
                break
            w.write(data)
            await w.drain()
    except Exception:
        pass
    finally:
        try:
            w.close()
        except Exception:
            pass


async def handle(reader, writer):
    try:
        line = await reader.readline()
        parts = line.split()
        if not parts:
            return
        if parts[0] == b"CONNECT":
            host_port = parts[1].decode()
            host, port = host_port.rsplit(":", 1)
            host = host.strip("[]")
            r, w = await socks5_connect(host, int(port))
            writer.write(b"HTTP/1.1 200 Connection established\r\n\r\n")
            await writer.drain()
            await asyncio.gather(pipe(reader, w), pipe(r, writer))
        elif parts[0] == b"GET" or parts[0] == b"POST" or parts[0] == b"HEAD":
            # 绝对 URI 形式: 解析 host:port, 改写为相对路径转发
            url = parts[1].decode()
            rest = url.split("://", 1)[1]
            host_end = rest.find("/")
            host_port, path = (rest[:host_end], rest[host_end:]) if host_end >= 0 else (rest, "/")
            host, port = (host_port.rsplit(":", 1) + ["80"])[:2]
            r, w = await socks5_connect(host, int(port))
            headers = [parts[0].decode() + b" ".decode() + path.encode()]
            headers[0] = parts[0].decode() + " " + path + " HTTP/1.1"
            await writer.drain()
            first = True
            while True:
                hline = await reader.readline()
                if not first and (hline == b"\r\n" or hline == b"\n" or hline == b""):
                    w.write(hline)
                    break
                if first:
                    # 跳过原始请求行(已改写)
                    first = False
                    w.write(headers[0].encode() + b"\r\n")
                    continue
                if hline.lower().startswith(b"proxy-"):
                    continue
                w.write(hline)
            await w.drain()
            await asyncio.gather(pipe(reader, w), pipe(r, writer))
    except Exception:
        pass
    finally:
        try:
            writer.close()
        except Exception:
            pass


async def main():
    server = await asyncio.start_server(handle, "127.0.0.1", LOCAL_PORT)
    print(f"http->socks bridge on 127.0.0.1:{LOCAL_PORT} -> {SOCKS_HOST}:{SOCKS_PORT}", flush=True)
    async with server:
        await server.serve_forever()


if __name__ == "__main__":
    asyncio.run(main())
