p = 'gen_m48.py'
s = open(p, encoding='utf-8').read()
i = s.index("E('-- 两点查表小引理（M45 的三点版本的二维版）')\n")
k = s.index("E('-- 覆盖表: 8 个非零向量各自与哪条候选成比例')\n")
helpers = s[i:k]
s = s[:i] + s[k:]
j = s.index("E('-- 候选限制到 V₁₁ 上的泛函（证书候选的次序）')\n")
s = s[:j] + helpers + s[j:]
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok')
