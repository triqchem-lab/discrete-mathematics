p = 'gen_m51.py'
s = open(p, encoding='utf-8').read()
pairs = [
 ("                Em('M%s %s = %s' % (lnm, fin(q), fin(posq)))\n",
  "                # 内核里 path-nth 从最新的一格数起（0 = 最新）, 证书的 mask 从最早的一格数起\n                Em('M%s %s = %s' % (lnm, fin(q), fin(len(p) - 1 - posq)))\n"),
 ("            Em('--   叶子 %d: 路径 %s, mask 选第 %s 格（popcount %d）, h = %s, rk(M) = %d → 界 %d; 证书: 轨道 %d（%s, %d）' % (\n",
  "            Em('--   叶子 %d: 路径 %s, mask 选第 %s 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 %s; popcount %d）, h = %s, rk(M) = %d → 界 %d; 证书: 轨道 %d（%s, %d）' % (\n"),
 ("                k, p, pos, len(pos), tuple(h), rk, hb, tgt, kind, hb))\n",
  "                k, p, pos, [len(p) - 1 - q for q in pos], len(pos), tuple(h), rk, hb, tgt, kind, hb))\n"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:60]
    s = s.replace(a, b)
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok')
