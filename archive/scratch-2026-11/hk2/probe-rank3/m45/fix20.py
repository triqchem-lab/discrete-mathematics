p = '/tmp/hk2/probe-rank3/m45/gen/m45_s1.agda'
s = open(p, encoding='utf-8').read()
pairs = [
    ("                (trans (sumFin-cong (λ i → trans (cong (λ q → q ⊗ (R i y z)) (inner i))\n"
     "                                          (trans (cong (λ q → q ⊗ (R i y z)) (h′ i)) (⊗-zeroˡ (R i y z)))))\n",
     "                (trans (sumFin-cong (λ i → trans (cong (fact i) (inner i))\n"
     "                                          (trans (cong (fact i) (h′ i)) (⊗-zeroˡ (R i y z)))))\n"),
    ("    -- 一项: 和差分配, 再求和\n",
     "    -- 与第二因子的乘积（类型写明, 免得 λ 的 binder 留下元变量）\n"
     "    fact : Fin r → Trit → Trit\n"
     "    fact i q = q ⊗ (R i y z)\n"
     "\n"
     "    -- 一项: 和差分配, 再求和\n"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:60]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
print('ok')
