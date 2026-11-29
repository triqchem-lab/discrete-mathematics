p = '/tmp/hk2/probe-rank3/m36_assemble.py'
s = open(p, encoding='utf-8').read()
old1 = ('    ("  trans (SL-cong (λ i j → ((A i j) ⊕ (T₂ ⊗ (B i j)))) (λ i j → ((T₂ ⊗ (B i j)) ⊕ (A i j))) y z\\n"\n'
        '     "                 (λ i j → ⊕-comm (A i j) (T₂ ⊗ (B i j))))\\n",\n'
        '     "  trans (SL-cong (λ i j → ((A i j) ⊕ (T₂ ⊗ (B i j)))) (λ i j → ((T₂ ⊗ (B i j)) ⊕ (A i j))) y z\\n"\n'
        '     "                 (λ i j → ⊕-comm (A i j) (T₂ ⊗ (B i j))))\\n"),\n')
old2 = ('    # toFun 的第一个参数是位数 d = suc j\n'
        '    ("trans (cong (λ z → toFun (3 ^ (suc j)) z i) h)\\n", "trans (cong (λ z → toFun (suc j) z i) h)\\n"),\n')
for old in (old1, old2):
    assert s.count(old) == 1, old[:60]
    s = s.replace(old, '')
open(p, 'w', encoding='utf-8').write(s)
print('ok')
