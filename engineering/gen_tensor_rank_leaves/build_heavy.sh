#!/bin/bash
# 生成证书里 d = 3 的 18 条回溯重条目的分册（M55 的重条目部分）, 并按依赖次序逐个编译。
# 用法: engineering/gen_tensor_rank_leaves/build_heavy.sh [--no-compile]
#   生成到 src/Sovereign/Algebra/LinearAlgebra/TensorRankLeaves3Heavy<轨道>{Data,Part<k>,}GF3.agda:
#   叶子数 ≤ 1000 的 13 条单独一个模块; 其余 5 条 = 共享数据 + 3 个树模块（每个 ≤ 1000 片叶子, 带自己那片叶子的定义）+ 主模块。
#   每个模块记时间与峰值内存（macOS 的 /usr/bin/time -l; 其它系统把 time 改成自己的）。
#   ⚠ 单个模块的峰值内存可达 4.5 GB, 这里是顺序编译; 在 16 GB 的机器上不要与别的编译并行。
#   只想重新生成、不想编译: 加 --no-compile。
set -uo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
L="$ROOT/src/Sovereign/Algebra/LinearAlgebra"
AGDA="${SOVEREIGN_AGDA:-$HOME/.local/bin/agda}"
cd "$ROOT" || exit 2
COMPILE=1
[ "${1:-}" = "--no-compile" ] && COMPILE=0
LOG="$(mktemp -t heavy_build)"
for idx in 32 35 36 39 40 41 43 44 45 49 50 55 58 60 65 69 70 88; do
  S="$(mktemp -d -t heavy_$idx)"
  python3 -I "$HERE/gen_m55.py" "$ROOT" "$S/TensorRankLeaves3Heavy${idx}GF3.agda" "TensorRankLeaves3Heavy${idx}GF3" "$idx" >> "$LOG" 2>&1 \
    || { echo "轨道 $idx 生成失败, 见 $LOG"; continue; }
  cp "$S"/*.agda "$L"/ || exit 2
  [ "$COMPILE" = 1 ] || continue
  mods=""
  [ -f "$S/TensorRankLeaves3Heavy${idx}DataGF3.agda" ] && mods="$mods TensorRankLeaves3Heavy${idx}DataGF3"
  for k in 0 1 2 3 4 5 6 7 8 9; do
    [ -f "$S/TensorRankLeaves3Heavy${idx}Part${k}GF3.agda" ] && mods="$mods TensorRankLeaves3Heavy${idx}Part${k}GF3"
  done
  mods="$mods TensorRankLeaves3Heavy${idx}GF3"
  for m in $mods; do
    /usr/bin/time -l "$AGDA" -i src "$L/$m.agda" > "$S/$m.log" 2>&1
    rc=$?
    own="$(python3 -I -c "
import re
s = open('$S/$m.log', encoding='utf-8').read()
print(len(re.findall(r'$m\.agda:\d[\d.-]*: (?:warning|error)', s)))")"
    echo "$m exit=$rc 自身警告/错误=$own $(python3 -I -c "
import re
s = open('$S/$m.log', encoding='utf-8').read()
m = re.search(r'([\d.]+) real', s)
g = re.search(r'(\d+)\s+maximum resident set size', s)
print(('%.1f 秒 ' % float(m.group(1)) if m else '') + ('峰值 %.2f GB' % (int(g.group(1)) / 1e9) if g else ''))")"
  done
done
rm -f "$LOG"
