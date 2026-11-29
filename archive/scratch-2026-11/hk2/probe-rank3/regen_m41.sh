#!/bin/bash
# 从备份（M41 模块头 + §1）重新生成 M41: 依次运行 m41_gen/*.py（按文件名排序）, 括号自检。
cd /Users/zesheng/work/discrete-mathematics || exit 2
A=src/Sovereign/Algebra/LinearAlgebra/TensorRankForced3GF3.agda
cp /tmp/hk2/probe-rank3/m41_s0_backup.agda $A || exit 3
mkdir -p /tmp/hk2/probe-rank3/m41_gen
for g in /tmp/hk2/probe-rank3/m41_gen/*.py; do [ -e "$g" ] || continue; python3 "$g" $A || { echo "生成失败: $g"; exit 4; }; done
python3 -I /tmp/hk2/paren2.py $A | tail -1
wc -lc $A
