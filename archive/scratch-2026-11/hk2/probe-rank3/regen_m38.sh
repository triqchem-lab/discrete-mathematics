#!/bin/bash
# 从备份（M38 前三节版本）重新生成 M38: 依次运行 m38_gen/*.py（按文件名排序）, 再补 import, 括号自检。
cd /Users/zesheng/work/discrete-mathematics || exit 2
A=src/Sovereign/Algebra/LinearAlgebra/Matrix3SubspaceGF3.agda
cp /tmp/hk2/probe-rank3/m38_s3_backup.agda $A || exit 3
for g in /tmp/hk2/probe-rank3/m38_gen/*.py; do python3 "$g" $A || { echo "生成失败: $g"; exit 4; }; done
python3 - <<'PY'
p = 'src/Sovereign/Algebra/LinearAlgebra/Matrix3SubspaceGF3.agda'
s = open(p, encoding='utf-8').read()
pairs = [
 ("+-suc; ≤?)\n", "+-suc; _≤?_)\n"),
 ("open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)\n",
  "open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE; rank-pull)\n"),
 ("open import Sovereign.Algebra.LinearAlgebra.TensorRankFlattenGF3 using (sumX; sumX-swap; sumFin-scale₃)\n",
  "open import Sovereign.Algebra.LinearAlgebra.TensorRankFlattenGF3 using (sumX; sumX-swap; sumFin-scale₃; δc-sym; sumFin-swap₃)\n"),
 ("open import Sovereign.Algebra.LinearAlgebra.Matrix3RankGF3 using (find₂)\n",
  "open import Sovereign.Algebra.LinearAlgebra.Matrix3RankGF3 using (find₂)\n"
  "open import Sovereign.Algebra.LinearAlgebra.TensorRankLower11GF3 using (FT)\n"),
]
for old, new in pairs:
    assert s.count(old) == 1, (old[:50], s.count(old))
    s = s.replace(old, new)
open(p, 'w', encoding='utf-8').write(s)
PY
python3 -I /tmp/hk2/paren2.py $A | tail -1
