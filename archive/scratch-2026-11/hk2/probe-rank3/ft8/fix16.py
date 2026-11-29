p = 'TensorRankBacktrackGF3.agda'
s = open(p, encoding='utf-8').read()
pairs = [
 ("    walk (suc j) (p ▷ i′) (suc (toℕ i′)) f hf (ch i′ hb) u′ pk′ unp′ hu pk′-inj unp′-inj disj′ pk′-cl unp′-bnd\n",
  "    walk (suc j) (p ▷ i′) (suc (toℕ i′)) f hf′ (ch i′ hb) u′ pk′ unp′ hu′ pk′-inj unp′-inj disj′ pk′-cl unp′-bnd\n"),
 ("    pick′ = argmax-ℕ (λ t → toℕ (cl (unp t)))\n    t* = proj₁ pick′\n",
  "    -- 燃料与枚举长度的等式: j + suc f ≡ suc (j + f) ≡ L, suc u′ + j ≡ suc (u′ + j) ≡ u′ + suc j ≡ L′\n    hf′ = trans (+-suc j f) hf\n    hu′ = trans (+-suc u′ j) hu\n\n    pick′ = argmax-ℕ (λ t → toℕ (cl (unp t)))\n    t* = proj₁ pick′\n"),
 ("m≤n⇒m≤1+n; +-monoʳ-≤; +-identityʳ;", "m≤n⇒m≤1+n; +-monoʳ-≤; +-identityʳ; +-suc;"),
 ("+-monoʳ-≤·+-identityʳ·", "+-monoʳ-≤·+-identityʳ·+-suc·"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:60]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
