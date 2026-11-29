p = '/tmp/hk2/probe-rank3/m45/gen/m45_s1.agda'
p2 = '/tmp/hk2/probe-rank3/m45/gen/s5.py'
t = open(p2, encoding='utf-8').read()
pairs2 = [
    ("                  (read : ∀ x a b k' k → (TH x (a , b) (k' , k)) ≡ ((δc b k) ⊗ (Hm x k' a)))\n",
     "                  (read : ∀ (x : Fin e) (a b k' k : Fin 3) → (TH x (a , b) (k' , k)) ≡ ((δc b k) ⊗ (Hm x k' a)))\n"),
    ("(cert : ∀ k₀ q a' →", "(cert : ∀ (k₀ q a' : Fin 3) →"),
    ("  step : ∀ (κ : Fin 9 → Trit) (k₀ : Fin 3) (x : Fin e) (k' : Fin 3) a b →\n",
     "  step : ∀ (κ : Fin 9 → Trit) (k₀ x k' a b : Fin 3) →\n"),
    ("  col-eq : ∀ (κ : Fin 9 → Trit) (k₀ : Fin 3) (x : Fin e) (k' : Fin 3) → (sumFin",
     "  col-eq : ∀ (κ : Fin 9 → Trit) (k₀ k' : Fin 3) (x : Fin e) → (sumFin"),
    ("  indep-k : ∀ (κ : Fin 9 → Trit) (k₀ : Fin 3) → (∀ x k' → sumFin",
     "  indep-k : ∀ (κ : Fin 9 → Trit) (k₀ : Fin 3) → (∀ (x : Fin e) (k' : Fin 3) → sumFin"),
    ("    ∀ q → (κ (combine q k₀)) ≡ T₀\n", "    ∀ (q : Fin 3) → (κ (combine q k₀)) ≡ T₀\n"),
    ("  indep : ∀ (κ : Fin 9 → Trit) → (∀ x z → sumFin",
     "  indep : ∀ (κ : Fin 9 → Trit) → (∀ (x : Fin e) z → sumFin"),
]
for a, b in pairs2:
    if t.count(b) == 1 and t.count(a) == 0:
        continue
    assert t.count(a) == 1, a[:60]
    t = t.replace(a, b)
compile(t, 'x', 'exec')
open(p2, 'w', encoding='utf-8').write(t)
print('ok')
