#!/usr/bin/env bash
# 内核检查件: 顺序编译并汇总（2026-11-29 入库; 原来是会话里的 chk.sh）。
#
# 用法（在仓库任意位置）:
#   bash engineering/kernel_checks/run_checks.sh                      # 全部 Check*.agda
#   bash engineering/kernel_checks/run_checks.sh CheckM22 CheckCapacity   # 只跑指定的（不带 .agda）
# 环境:
#   AGDA        Agda 可执行文件（缺省 agda; Mac 上可用 AGDA=~/.local/bin/agda）
#   CHECK_LOGS  日志目录（缺省 ${TMPDIR:-/tmp}/sovereign-kernel-checks）
#
# 判据: 退出码 = 0 且 检查件自身的警告/错误行数 = 0 才算通过; 全部通过才打印 ALL_PASS。
# 单看退出码不够 —— 仓库外的文件用错了 include 路径会报 ModuleNameDoesntMatchFileName, 警告也不会改退出码。
# 一次只编一个: 最重的几个检查件各要 3–5 GB 堆, 不要并行（16 GB 的机器上并行会换页）。
# 库内模块的接口必须是现成的（_build/）; 第一次在新机器上跑之前先编译库（见 README）。
set -u
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
AGDA="${AGDA:-agda}"
LOGS="${CHECK_LOGS:-${TMPDIR:-/tmp}/sovereign-kernel-checks}"
mkdir -p "$LOGS" || exit 2
cd "$ROOT" || exit 2
command -v "$AGDA" > /dev/null 2>&1 || { echo "找不到 Agda: ${AGDA}（用 AGDA=<路径> 指定）" >&2; exit 2; }
if [ $# -eq 0 ]; then
  set -- $(cd "$HERE" && ls Check*.agda | sed 's/\.agda$//')
fi
pass=0; fail=0; failed=()
for name in "$@"; do
  f="$HERE/$name.agda"
  if [ ! -f "$f" ]; then echo "$name: 没有这个检查件"; fail=$((fail + 1)); failed+=("$name"); continue; fi
  log="$LOGS/$name.log"
  start=$(date +%s)
  "$AGDA" --no-write-interfaces -i src -i "$HERE" "$f" > "$log" 2>&1
  rc=$?
  own=$(python3 -I -c '
import re, sys
s = open(sys.argv[1], encoding="utf-8", errors="replace").read()
print(len(re.findall(re.escape(sys.argv[2]) + r"\.agda:\d[\d.-]*: (?:warning|error)", s)))
' "$log" "$name")
  secs=$(( $(date +%s) - start ))
  if [ "$rc" -eq 0 ] && [ "$own" = "0" ]; then
    pass=$((pass + 1)); echo "$name  exit=$rc  自身警告/错误=$own  ${secs}s"
  else
    fail=$((fail + 1)); failed+=("$name"); echo "$name  exit=$rc  自身警告/错误=$own  ${secs}s   ✗  日志 $log"
  fi
done
# bash 3.2（macOS 自带）在 set -u 下展开空数组会报错, 所以先看个数
# bash 3.2 还会把紧跟在变量名后的多字节字符读进变量名（$fail（ → unbound variable）, 所以这种位置一律写 ${fail}
if [ "$fail" -gt 0 ]; then
for name in "${failed[@]}"; do
  [ -f "$LOGS/$name.log" ] || continue
  python3 -I -c '
import re, sys
s = open(sys.argv[1], encoding="utf-8", errors="replace").read()
n = 0
for m in re.finditer(re.escape(sys.argv[2]) + r"\.agda:\d[\d.-]*: (?:warning|error)", s):
    print(s[m.start():m.start() + 700]); print("----"); n += 1
    if n == 6: break
if n == 0:
    print(s[-1500:])
' "$LOGS/$name.log" "$name"
done
fi
echo "通过 $pass / 失败 ${fail}（日志在 ${LOGS}）"
if [ "$fail" -eq 0 ]; then echo "ALL_PASS"; else exit 1; fi
