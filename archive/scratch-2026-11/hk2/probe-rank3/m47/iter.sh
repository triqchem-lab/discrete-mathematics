#!/bin/bash
# 深度检查 → 拷进仓库 → 编译 M47。用法: iter.sh <模块名> [N]
M="$1"; N="${2:-60}"
F="/tmp/hk2/probe-rank3/m47/$M.agda"
cd /Users/zesheng/work/discrete-mathematics || exit 2
python3 -I /tmp/hk2/probe-rank3/m45/depth.py "$F" | head -3
cp "$F" "src/Sovereign/Algebra/LinearAlgebra/$M.agda" || exit 2
bash /tmp/hk2/ag_full.sh "src/Sovereign/Algebra/LinearAlgebra/$M.agda" "$N" | rg -v "warning|when scope|^\s+open import|^\s+[A-Za-z_(]|^--$|^$" | head -${N}
