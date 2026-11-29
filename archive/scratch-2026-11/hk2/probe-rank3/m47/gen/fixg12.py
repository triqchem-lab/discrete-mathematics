p = 'gen_m48.py'
s = open(p, encoding='utf-8').read()
i = s.index("E('-- 取第 0 个点与第 j′ 列: 三个值是 [j = j′], 和就是 κ j′')")
old = s[:i]
j = old.rindex("E('inj₇ : ∀ (κ : Fin 3 → Trit) → (∀ (x : Fin 1) (z : Out 3) →")
old2 = old[:j]
assert old2.rstrip().endswith("E('')"), repr(old2[-80:])
s = old2 + s[i:]
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
