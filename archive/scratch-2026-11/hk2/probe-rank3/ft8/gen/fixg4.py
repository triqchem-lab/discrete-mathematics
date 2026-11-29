p = 'gen_m51.py'
s = open(p, encoding='utf-8').read()
a = "                    cases.append('%%s h → ⊥-elim (idx-absurd %%d ≤-refl h)' %% (fin(i), max_idx + 1))\n"
assert s.count(a) == 1
s = s.replace(a, "                    cases.append('%s h → ⊥-elim (idx-absurd %d ≤-refl h)' % (fin(i), max_idx + 1))\n")
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok')
