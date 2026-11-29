p = 'TensorRankBacktrackGF3.agda'
s = open(p, encoding='utf-8').read()
pairs = [
 ("    pk′-inj fzero (fsuc q′) e = ⊥-elim (disj t* q′ e)\n", "    pk′-inj fzero (fsuc q′) e = ⊥-elim (disj q′ t* e)\n"),
 ("    pk′-inj (fsuc q) fzero e = ⊥-elim (disj t* q (sym e))\n", "    pk′-inj (fsuc q) fzero e = ⊥-elim (disj q t* (sym e))\n"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:60]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
