#!/bin/bash
# 最终核对（顺序）: M55 → 18 条重条目分册（用仓库里的 build_heavy.sh, 会全部重编, 因为 M55 变了）→ M56 / M57 → 三个检查件。
R=/Users/zesheng/work/discrete-mathematics
L=$R/src/Sovereign/Algebra/LinearAlgebra
OUT=/tmp/hk2/probe-rank3/ft8/heavy/final_verify.log
cd $R || exit 2
: > $OUT
for m in TensorRankLeaves3TreeGF3 TensorRankLeaves3DegenerateGF3 TensorRankLeaves3FlatGF3; do
  /usr/bin/time -l ~/.local/bin/agda -i src $L/$m.agda > /tmp/hk2/probe-rank3/ft8/$m.log 2>&1
  rc=$?
  own=$(python3 -I -c "
import re
s = open('/tmp/hk2/probe-rank3/ft8/$m.log', encoding='utf-8').read()
print(len(re.findall(r'$m\.agda:\d[\d.-]*: (?:warning|error)', s)))")
  echo "$m exit=$rc 自身警告/错误=$own $(rg ' real |maximum resident' /tmp/hk2/probe-rank3/ft8/$m.log | tr -s ' ' | tr '\n' ' ')" >> $OUT
done
echo "---- 重条目分册 ----" >> $OUT
bash $R/engineering/gen_tensor_rank_leaves/build_heavy.sh >> $OUT 2>&1
echo "---- 检查件 ----" >> $OUT
for c in CheckTensorRankTransport CheckTensorRankLeaves3Rest CheckTensorRankLeaves3Heavy; do
  bash /tmp/hk2/probe-rank3/ft8/chk.sh $c >> $OUT 2>&1
done
echo done >> $OUT
