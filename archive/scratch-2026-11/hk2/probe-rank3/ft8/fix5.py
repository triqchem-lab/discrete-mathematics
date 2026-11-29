p = 'TensorRankBacktrackGF3.agda'
s = open(p, encoding='utf-8').read()
pairs = [
 ("inj-≤ (suc m) zero f inj = fin0-elim (f fzero)\n", "inj-≤ (suc m) zero f inj = ⊥-elim (fin0-elim (f fzero))\n"),
 ("drops T (suc k) {zero} ρ f inj h = fin0-elim (f fzero)\n", "drops T (suc k) {zero} ρ f inj h = ⊥-elim (fin0-elim (f fzero))\n"),
]
for a, b in pairs:
    assert s.count(a) == 1, a
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
