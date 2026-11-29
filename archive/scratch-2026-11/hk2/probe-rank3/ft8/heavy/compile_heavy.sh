#!/bin/bash
# 顺序编译重条目分册: 对每个轨道, 把 scratch 里的文件拷进仓库目录, 按 数据 → 树模块 → 主模块 的次序编译,
# 每个模块记时间与峰值内存, 结束后把文件移出仓库。用法: compile_heavy.sh <日志名> <目录> <模块名>...
# 例: compile_heavy.sh c35 /tmp/hk2/probe-rank3/ft8/heavy/h35 TensorRankLeaves3Heavy35DataGF3 TensorRankLeaves3Heavy35Part0GF3 …
R=/Users/zesheng/work/discrete-mathematics
L=$R/src/Sovereign/Algebra/LinearAlgebra
NAME=$1
S=$2
shift 2
OUT=/tmp/hk2/probe-rank3/ft8/heavy/$NAME.log
cd $R || exit 2
mkdir -p $S
cp $S/*.agda $L/ || exit 2
: > $OUT
for m in "$@"; do
  /usr/bin/time -l ~/.local/bin/agda -i src $L/$m.agda > $S/$m.log 2>&1
  rc=$?
  own=$(python3 -I -c "
import re, sys
s = open('$S/$m.log', encoding='utf-8').read()
print(len(re.findall(r'$m\.agda:\d[\d.-]*: (?:warning|error)', s)))")
  echo "$m exit=$rc 自身警告/错误=$own 重编模块数=$(rg -c '^Checking' $S/$m.log) $(rg ' real |maximum resident' $S/$m.log | tr -s ' ' | tr '\n' ' ')" >> $OUT
done
rm -f $L/TensorRankLeaves3Heavy*.agda $L/TensorRankLeaves3Heavy*.agdai
echo done >> $OUT
