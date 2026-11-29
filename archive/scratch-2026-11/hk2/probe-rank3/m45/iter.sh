#!/bin/bash
# 深度检查 → 拷进仓库 → 编译 M45。用法: iter.sh <文件名(在 m45/gen 下)> <模块名> [N]
F="/tmp/hk2/probe-rank3/m45/gen/$1"; M="$2"; N="${3:-60}"
cd /Users/zesheng/work/discrete-mathematics || exit 2
python3 -I /tmp/hk2/probe-rank3/m45/depth.py "$F" | head -2
cp "$F" "src/Sovereign/Algebra/LinearAlgebra/$M.agda" || exit 2
bash /tmp/hk2/ag_full.sh "src/Sovereign/Algebra/LinearAlgebra/$M.agda" "$N" | rg -v "warning|when scope|^\s+open import|^\s+[A-Za-z_(]|^--$|^$" | head -${N}
