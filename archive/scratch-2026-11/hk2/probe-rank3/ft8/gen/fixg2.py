p = 'gen_m51.py'
s = open(p, encoding='utf-8').read()
a = "        Em(text)\n        Em('')\n        Em('-- ★★ 轨道 %d 上的张量至少 %d 项' % (idx, L))\n"
assert s.count(a) == 1
s = s.replace(a, "        Em('tree%s = %s' % (nm, text))\n        Em('')\n        Em('-- ★★ 轨道 %d 上的张量至少 %d 项' % (idx, L))\n")
a = "        Em('tree%s =' % nm)\n"
assert s.count(a) == 1
s = s.replace(a, "")
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok')
