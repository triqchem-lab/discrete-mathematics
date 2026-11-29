p = 'gen_m48.py'
s = open(p, encoding='utf-8').read()
a = "E('hyp₇ = rows-bound-y TL _ rows₇ inj₇')\n"
assert s.count(a) == 1
s = s.replace(a, "E('hyp₇ ρ = rows-bound-y TL ρ rows₇ inj₇')\n")
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
