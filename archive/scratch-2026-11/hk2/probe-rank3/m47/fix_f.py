p = '/tmp/hk2/probe-rank3/m47/TensorRankTreeGF3.agda'
s = open(p, encoding='utf-8').read()
pairs = [
 ("sound ω Y Z T n₁ j e A b (leaf hb hyp hcl) r ρ cl μ inv bnd hr = ", "sound {N} {L} {d} ω Y Z T n₁ j e A b (leaf hb hyp hcl) r ρ cl μ inv bnd hr = "),
 ("sound ω Y Z T n₁ j e A b (node hl ch) (suc r′) ρ cl μ inv bnd hr = go r′ ρ″ cl′ μ′ inv′ bnd′\n",
  "sound {N} {L} {d} ω Y Z T n₁ j e A b (node hl ch) (suc r′) ρ cl μ inv bnd hr = go r′ ρ″ cl′ μ′ inv′ bnd′\n"),
 ("  go zero ρ₀ cl₀ μ₀ inv₀ bnd₀ = ⊥-elim (zero-sound ω Y Z T i′ (suc j)", "  go zero ρ₀ cl₀ μ₀ inv₀ bnd₀ = ⊥-elim (zero-sound {N} {L} {d} ω Y Z T i′ (suc j)"),
 ("    hstep = sound ω Y Z T n₁ (suc j)", "    hstep = sound {N} {L} {d} ω Y Z T n₁ (suc j)"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:60]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
