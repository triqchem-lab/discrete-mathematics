p = 'gen_m48.py'
s = open(p, encoding='utf-8').read()
a = "    E('     ; %s _ → 1 , S%d , (λ { fzero → refl }) , leaf 9 (%s) hyp%d ≤-refl' % (fin(i), i, lt(1, 10), i))\n"
assert s.count(a) == 1
s = s.replace(a, "    E('     ; %s _ → 1 , S%s , (λ { fzero → refl }) , leaf 9 (%s) hyp%s ≤-refl' % (fin(i), sub(i), lt(1, 10), sub(i)))\n")
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
