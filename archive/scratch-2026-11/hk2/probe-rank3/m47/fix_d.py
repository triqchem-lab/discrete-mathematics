p = '/tmp/hk2/probe-rank3/m47/TensorRankTreeGF3.agda'
L = open(p, encoding='utf-8').read().split('\n')
a, b = L[89], L[90]
a2 = a.replace('(ω i′ k)))) ≡ T₀) ×', '(ω i′ k))) ≡ T₀) ×')
b2 = b.replace('(suc (toℕ i′)))) →', '(suc (toℕ i′))))) →')
assert a != a2 and b != b2
assert a2.count('(') - a2.count(')') == 0 and b2.count('(') - b2.count(')') == -3, (a2.count('(') - a2.count(')'), b2.count('(') - b2.count(')'))
L[89], L[90] = a2, b2
open(p, 'w', encoding='utf-8').write('\n'.join(L))
print('ok')
