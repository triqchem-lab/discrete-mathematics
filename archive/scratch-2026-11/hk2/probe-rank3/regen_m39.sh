#!/bin/bash
# 从备份（M39 模块头 + import）重新生成 M39: 依次运行 m39_gen/*.py（按文件名排序）, 括号自检。
cd /Users/zesheng/work/discrete-mathematics || exit 2
A=src/Sovereign/Algebra/LinearAlgebra/Matrix3SliceRankGF3.agda
cp /tmp/hk2/probe-rank3/m39_s0_backup.agda $A || exit 3
for g in /tmp/hk2/probe-rank3/m39_gen/*.py; do python3 "$g" $A || { echo "生成失败: $g"; exit 4; }; done
python3 -I /tmp/hk2/paren2.py $A | tail -1
wc -lc $A
