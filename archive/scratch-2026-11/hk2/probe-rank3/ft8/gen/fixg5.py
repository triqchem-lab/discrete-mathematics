p = 'gen_m51.py'
s = open(p, encoding='utf-8').read()
a = "                    cases.append('%s h → ⊥-elim (idx-absurd %d %d ≤-refl h)' % (fin(i), max_idx + 1, i))\n"
assert s.count(a) == 1
s = s.replace(a, "                    cases.append('%s h → ⊥-elim (idx-absurd %d %d %s h)' % (fin(i), max_idx + 1, i, le(max_idx + 1)))\n")
a = "def lt(a, b):\n"
assert s.count(a) == 1
s = s.replace(a, "def le(a):\n    \"\"\"a ≤ i′（i′ ≥ a）的证明: a 层 s≤s 套在 z≤n 上\"\"\"\n    return '(s≤s ' * a + 'z≤n' + ')' * a\n\n\n" + a)
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok')
