p = '/tmp/hk2/probe-rank3/m45/gen/m45_s1.agda'
s = open(p, encoding='utf-8').read()
pairs = [
    ("rank-ix : ∀ {d} {Y Z r} (B : Fin d → Mat₃) → RankLE (Fin d → Trit) Y Z (TB B) r → RankLE (Fin d) Y Z (ix B) r\n",
     "rank-ix : ∀ {d} {r} (B : Fin d → Mat₃) → RankLE (Fin d → Trit) (Pos 3) (Out 3) (TB B) r → RankLE (Fin d) (Pos 3) (Out 3) (ix B) r\n"),
    ("rank-ix {d} {Y} {Z} {r} B ρ = rank-cong h (rank-pull (Fin d) (TB B) (λ k → δc k) ρ)\n",
     "rank-ix {d} {r} B ρ = rank-cong h (rank-pull (Fin d) (TB B) (λ k → δc k) ρ)\n"),
    ("rank-coef : ∀ {d} {Y Z r} (B : Fin d → Mat₃) → RankLE (Fin d) Y Z (ix B) r → RankLE (Fin d → Trit) Y Z (TB B) r\n",
     "rank-coef : ∀ {d} {r} (B : Fin d → Mat₃) → RankLE (Fin d) (Pos 3) (Out 3) (ix B) r → RankLE (Fin d → Trit) (Pos 3) (Out 3) (TB B) r\n"),
    ("rank-coef {d} {Y} {Z} {r} B ρ = record", "rank-coef {d} {r} B ρ = record"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:70]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
print('ok')
