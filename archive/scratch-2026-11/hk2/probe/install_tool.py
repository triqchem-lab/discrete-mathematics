#!/usr/bin/env python3
"""把 /tmp/hk2/probe/orbit_lookup_main.cc 收进仓库 standalone/orbit_lookup.cc。

只做一件事: 读进内存 → 换掉头部注释块（原块以 `#include <algorithm>` 之前的那段 `//` 行为界）→ 写出。
写完打印新旧字节数（截断事故的教训: 改完先看大小）。
"""
import sys

src = sys.argv[1]
dst = sys.argv[2]

s = open(src, encoding='utf-8').read()
marker = '#include <algorithm>'
i = s.index(marker)
body = s[i:]

header = '''// orbit_lookup.cc —— 「子空间 → 证书界」查表 + 一个首因子配置的容量约束检查。
//
// 用途: 「容量–剖面」探针（PROVEN §二十三）。容量约束: 若 ⟨3,3,3⟩ 有 r 项分解, 首因子 a_t ∈ A,
//   W ⊆ A 是子空间, N(W) = #{t : a_t ∈ W}, 则把第一变元限制到 V ⊆ W^⊥ 会消掉首因子落在 W 里的项,
//   剩下 r − N(W) 项给出 T|_{V×B×C} 的分解 ⟹ L(V) ≤ r − N(W)。取 V = W^⊥ 最强:
//       N(W) + L(W^⊥) ≤ r。
//   证书里一个条目的约束行张成的正是某个 W, 所以给定 W 的一组基, 规范化成证书的约束行,
//   在 OrbitMap 里查一次就得到 L(W^⊥)。OrbitMap（上游 search/orbit_map.h）: Store 侧 = 右乘 GL₃
//   (11,232 个), Query 侧 = 左乘 GL₃ × 转置 (22,464 个); 装入全部 736 个轨道约 830 万个表项。
//
// 命令（从标准输入逐行读）:
//   S <seed> <K>                 自检: 每个证书条目 c 取 K 个随机群像 g·c (g = query∘store), 规范化后
//                                Get 必须命中同一个界, 且由见证还原出 c。输出 SELFTEST <条目数> <像数> <失败数>
//   Q <id> <k> <k 个 9 位数字串>  查询: k 行约束 = W 的基; 第 p 个字符是坐标 p (= i·3 + j, 行主序)。
//                                输出 R <id> <界> <证书位置> <query_elem(l|t<<16)> <store_elem(R 的数据)>
//   C <r> <n> <n 个 9 位数字串>   检查 n 个首因子在 r 项分解下的全部容量约束:
//                                D <dim> <候选数> <违规数> (dim = 1..8); Z <候选总数> <违规总数> <超出之和>
//   E <n> <g1> … <g8> <n 行>      类型无关的放宽检查: 违规 = N(W) > g[dim W]。ED 各维候选数; Z <违规数> <超出>
//   G <n> <n 行>                  配置矩阵零空间码的重量分布（探索用）: GW w=1..9 的码字直线数; G <秩> <罚项>;
//                                GP 各点参与的罚项; H <违规超平面数> <超出之和> <最大占用>（按 r = 19）
//
// 候选子空间的枚举（C 与 E 共用, 子集法, 可证明完备）: 只需检查「自己里面的点张成自己」的 W
//   （否则取其点的张成 S ⊆ W, N 相同而 L(S^⊥) ≥ L(W^⊥), 约束只会更紧）。
//   thr(d) = r − max{L : 余维 d} + 1。违规的 W 满足 N(W) ≥ thr(dim W) =: t, 而它的点张成 W,
//   所以其中有 t 个点张成恰为 W（取 W 的一组基, 再用 W 里其余的点补到 t 个）。
//   ⚠ 首版用「自顶向下取超平面 + 按阈值剪枝」, 对任意 (n, r) 并不安全（祖先维数更大、阈值也更大,
//   中间节点可能被剪掉）; 随机配置下靠鸽巢原理碰巧完备。已废弃, 换成子集法后全部数字逐项不变。
//
// 验证证据（2026-11-28, 驱动 engineering/wang_capacity_probe.py）:
//   · 自检: 736 条目 × 4..6 个随机群像, 0 失败;
//   · 见证的独立复核: Python 用自己写的矩阵乘法重放 v ↦ (L·τᵗ(v))·R⁻¹, 60/60 落回证书条目的子空间;
//   · 与纯 Python 的子集枚举互证: 两个随机 19 点配置, 候选数与违规多重集逐项相同;
//   · 强验证: Laderman 真实 23 项分解的 23 个首因子在 r = 23 下检查 645 个候选子空间, 零违规
//     （真实分解必然满足容量约束）。
//
// 诚实边界: 「证书界」是下界, 不是受限制张量的真实秩。一个配置零违规只说明它满足
//   「按证书界写出的」容量约束, 不说明满足真实秩给出的（更强的）容量约束。
//
// 编译: bash engineering/wang_f3ext/build.sh 3 lookup /tmp/wang-f3/orbit_lookup
//   （等价于 build.sh 的 clang++ 一行, 主文件换成本文件）
// 运行: /tmp/wang-f3/orbit_lookup engineering/wang_f3ext/certs/matrix_q03_n333_v1.pb.txt < 命令
'''
out = header + body
open(dst, 'w', encoding='utf-8').write(out)
print('源 %d 字节 → 目标 %d 字节 (头注 %d 字节 + 正文 %d 字节)' % (len(s.encode('utf-8')), len(out.encode('utf-8')), len(header.encode('utf-8')), len(body.encode('utf-8'))))
