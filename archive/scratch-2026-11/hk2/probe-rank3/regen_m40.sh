#!/bin/bash
# 从备份（M40 模块头 + import）重新生成 M40: 依次运行 m40_gen/*.py（按文件名排序）, 括号自检。
cd /Users/zesheng/work/discrete-mathematics || exit 2
A=src/Sovereign/Algebra/LinearAlgebra/Matrix3F27GF3.agda
cp /tmp/hk2/probe-rank3/m40_s0_backup.agda $A || exit 3
for g in /tmp/hk2/probe-rank3/m40_gen/*.py; do python3 "$g" $A || { echo "生成失败: $g"; exit 4; }; done
python3 -I /tmp/hk2/paren2.py $A | tail -1
wc -lc $A
