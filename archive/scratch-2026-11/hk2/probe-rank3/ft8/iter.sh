#!/bin/bash
# 深度检查 → 拷进仓库 → 编译。用法: iter.sh <模块名> [显示的错误行数 N]
M="$1"; N="${2:-40}"
F="/tmp/hk2/probe-rank3/ft8/$M.agda"
cd /Users/zesheng/work/discrete-mathematics || exit 2
python3 -I /tmp/hk2/probe-rank3/m45/depth.py "$F" | rg -v "^深度 0" | head -5
cp "$F" "src/Sovereign/Algebra/LinearAlgebra/$M.agda" || exit 2
bash /tmp/hk2/ag_full.sh "src/Sovereign/Algebra/LinearAlgebra/$M.agda" 3 | rg "exit=" 
~/.local/bin/agda -i src "src/Sovereign/Algebra/LinearAlgebra/$M.agda" 2>&1 | rg -A18 "$M.agda:[0-9]" | rg -v "^--$" | head -$N
