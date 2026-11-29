p = 'gen_m51.py'
s = open(p, encoding='utf-8').read()
pairs = [
 ("        leaves = E['leaves']\n        Em('')\n        Em('--------------------------------------------------------------------------------')\n",
  "        leaves = E['leaves']\n        leaf_terms = []\n        Em('')\n        Em('--------------------------------------------------------------------------------')\n"),
 ("            LEAF_TERMS.append('leaf 1 %d A%s M%s M%s-inj orth%s %d hyp%s ≤-refl' % (len(pos), lnm, lnm, lnm, lnm, hb, lnm))\n",
  "            leaf_terms.append('leaf 1 %d A%s M%s M%s-inj orth%s %d hyp%s ≤-refl' % (len(pos), lnm, lnm, lnm, lnm, hb, lnm))\n"),
 ("            text = text.replace('⟨leaf %d⟩' % k, LEAF_TERMS[k])\n", "            text = text.replace('⟨leaf %d⟩' % k, leaf_terms[k])\n"),
 ("LEAF_TERMS = []\n\n\n", ""),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:60]
    s = s.replace(a, b)
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok')
