p = '/tmp/hk2/probe-rank3/m45/gen/m45_s1.agda'
s = open(p, encoding='utf-8').read()
pairs = [
    ("TB-ix B c (a , b) (k' , k) =\n", "TB-ix {d} B c (a , b) (k' , k) =\n"),
    ("kill A ω orth a μ prop j =\n", "kill {d} {e} A ω orth a μ prop j =\n"),
    ("kill-drop T A ρ i₀ h = rank-drop _ (rank-restrict T A ρ) i₀ h\n",
     "kill-drop {d} {e} {Y} {Z} {r} T A ρ i₀ h = rank-drop _ (rank-restrict T A ρ) i₀ h\n"),
    ("rows-bound-y T ρ rows inj = rows-bound (λ y x z → T x y z) (rank-swap T ρ) rows (λ κ h → inj κ (λ x z → h x z))\n",
     "rows-bound-y {X} {Y} {Z} {r} {b} T ρ rows inj =\n  rows-bound (λ y x z → T x y z) (rank-swap T ρ) rows (λ κ h → inj κ (λ x z → h x z))\n"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:60]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
p2 = '/tmp/hk2/probe-rank3/m45/gen/s5.py'
t = open(p2, encoding='utf-8').read()
pairs2 = [
    ("  step : ∀ {κ k₀ x k'} a b →\n", "  step : ∀ (κ : Fin 9 → Trit) (k₀ : Fin 3) (x : Fin e) (k' : Fin 3) a b →\n"),
    ("  step {κ} {k₀} {x} {k'} a b = @STEP@\n", "  step κ k₀ x k' a b = @STEP@\n"),
    ("  col-eq : ∀ κ k₀ x k' → (sumFin", "  col-eq : ∀ (κ : Fin 9 → Trit) (k₀ : Fin 3) (x : Fin e) (k' : Fin 3) → (sumFin"),
    ("  indep-k : ∀ κ k₀ → (∀ x k' →", "  indep-k : ∀ (κ : Fin 9 → Trit) (k₀ : Fin 3) → (∀ x k' →"),
    ("  indep : ∀ κ → (∀ x z →", "  indep : ∀ (κ : Fin 9 → Trit) → (∀ x z →"),
]
for a, b in pairs2:
    assert t.count(a) == 1, a[:60]
    t = t.replace(a, b)
compile(t, 'x', 'exec')
open(p2, 'w', encoding='utf-8').write(t)
print('ok')
