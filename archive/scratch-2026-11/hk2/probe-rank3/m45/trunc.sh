#!/bin/bash
# 截断探针: 取 m45_s1.agda 的前 N 行 + 模块结尾, 编译看未解元变量。用法: trunc.sh <末行号> <探针名>
N="$1"; P="$2"
mkdir -p /tmp/hk2/chk/Sovereign/Algebra/LinearAlgebra
python3 -I - "$N" "$P" <<'PY'
import sys
n, p = int(sys.argv[1]), sys.argv[2]
L = open('/tmp/hk2/probe-rank3/m45/gen/m45_s1.agda', encoding='utf-8').read().split('\n')
head = L[:n]
while head and not head[-1].strip():
    head.pop()
s = '\n'.join(head) + '\n'
s = s.replace('{-# OPTIONS --rewriting --guardedness #-}', '{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}')
s = s.replace('module Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3 where', 'module Sovereign.Algebra.LinearAlgebra.%s where' % p)
open('/tmp/hk2/chk/Sovereign/Algebra/LinearAlgebra/%s.agda' % p, 'w', encoding='utf-8').write(s)
print('探针', p, '行数', len(head), '末行:', head[-1][:60])
PY
~/.local/bin/agda -i src -i /tmp/hk2/chk /tmp/hk2/chk/Sovereign/Algebra/LinearAlgebra/$P.agda 2>&1 | rg "error|Unsolved metas|TensorRankLeafGF3|$P.agda:[0-9]" | head -12
~/.local/bin/agda -i src -i /tmp/hk2/chk /tmp/hk2/chk/Sovereign/Algebra/LinearAlgebra/$P.agda > /dev/null 2>&1; echo "agda exit=$?"
