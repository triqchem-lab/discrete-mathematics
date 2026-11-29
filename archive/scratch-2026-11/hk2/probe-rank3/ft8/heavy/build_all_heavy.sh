#!/bin/bash
# 生成并顺序编译 18 条重条目分册。每条: 生成到 scratch → 数据 → 树模块 → 主模块; 每个模块记时间与峰值内存。
# 用法: build_all_heavy.sh   （日志 /tmp/hk2/probe-rank3/ft8/heavy/build_all.log）
R=/Users/zesheng/work/discrete-mathematics
H=/tmp/hk2/probe-rank3/ft8/heavy
OUT=$H/build_all.log
L=$R/src/Sovereign/Algebra/LinearAlgebra
cd $R || exit 2
: > $OUT
for idx in 32 35 36 39 40 41 43 44 45 49 50 55 58 60 65 69 70 88; do
  S=$H/h$idx
  rm -rf $S && mkdir -p $S
  python3 -I /tmp/hk2/probe-rank3/ft8/gen/gen_m55.py $R $S/TensorRankLeaves3Heavy${idx}GF3.agda TensorRankLeaves3Heavy${idx}GF3 $idx >> $OUT 2>&1 || { echo "轨道 $idx 生成失败" >> $OUT; continue; }
  mods="TensorRankLeaves3Heavy${idx}DataGF3"
  for k in 0 1 2 3 4 5 6 7 8 9; do
    [ -f $S/TensorRankLeaves3Heavy${idx}Part${k}GF3.agda ] && mods="$mods TensorRankLeaves3Heavy${idx}Part${k}GF3"
  done
  mods="$mods TensorRankLeaves3Heavy${idx}GF3"
  bash $H/compile_heavy.sh c$idx $S $mods
  cat $H/c$idx.log >> $OUT
done
echo done >> $OUT
