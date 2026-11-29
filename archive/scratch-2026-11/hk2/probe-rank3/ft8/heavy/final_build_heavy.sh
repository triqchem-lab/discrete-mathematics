#!/bin/bash
# 最终构建: 把 18 条重条目分册生成到 scratch, 拷进仓库目录（不再移出）, 按依赖次序逐个编译（写接口）, 每个模块记时间、峰值内存、
# 自身警告数与是否重编。用法: final_build_heavy.sh   （日志 /tmp/hk2/probe-rank3/ft8/heavy/final_build.log）
R=/Users/zesheng/work/discrete-mathematics
H=/tmp/hk2/probe-rank3/ft8/heavy
OUT=$H/final_build.log
L=$R/src/Sovereign/Algebra/LinearAlgebra
cd $R || exit 2
: > $OUT
for idx in 32 35 36 39 40 41 43 44 45 49 50 55 58 60 65 69 70 88; do
  S=$H/h$idx
  rm -rf $S && mkdir -p $S
  python3 -I /tmp/hk2/probe-rank3/ft8/gen/gen_m55.py $R $S/TensorRankLeaves3Heavy${idx}GF3.agda TensorRankLeaves3Heavy${idx}GF3 $idx >> $OUT 2>&1 || { echo "轨道 $idx 生成失败" >> $OUT; continue; }
  cp $S/*.agda $L/ || exit 2
  mods=""
  [ -f $S/TensorRankLeaves3Heavy${idx}DataGF3.agda ] && mods="$mods TensorRankLeaves3Heavy${idx}DataGF3"
  for k in 0 1 2 3 4 5 6 7 8 9; do
    [ -f $S/TensorRankLeaves3Heavy${idx}Part${k}GF3.agda ] && mods="$mods TensorRankLeaves3Heavy${idx}Part${k}GF3"
  done
  mods="$mods TensorRankLeaves3Heavy${idx}GF3"
  for m in $mods; do
    /usr/bin/time -l ~/.local/bin/agda -i src $L/$m.agda > $S/$m.log 2>&1
    rc=$?
    own=$(python3 -I -c "
import re
s = open('$S/$m.log', encoding='utf-8').read()
print(len(re.findall(r'$m\.agda:\d[\d.-]*: (?:warning|error)', s)))")
    rech=$(python3 -I -c "
s = open('$S/$m.log', encoding='utf-8').read()
print('重编' if ('Checking Sovereign.Algebra.LinearAlgebra.$m ' in s) else '未重编')")
    echo "$m exit=$rc 自身警告/错误=$own $rech $(rg ' real |maximum resident' $S/$m.log | tr -s ' ' | tr '\n' ' ')" >> $OUT
  done
done
echo done >> $OUT
