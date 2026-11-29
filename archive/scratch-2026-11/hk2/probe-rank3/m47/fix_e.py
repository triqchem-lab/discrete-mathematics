p = '/tmp/hk2/probe-rank3/m47/TensorRankTreeGF3.agda'
s = open(p, encoding='utf-8').read()
pairs = [
 ("zero-sound ω Y Z T i₀ j e A b hn hj (leaf hb hyp hcl) ρ = <⇒≱ hj hL\n",
  "zero-sound {N} {L} {d} ω Y Z T i₀ j e A b hn hj (leaf hb hyp hcl) ρ = <⇒≱ hj hL\n"),
 ("zero-sound ω Y Z T i₀ j e A b hn hj (node hl ch) ρ =\n",
  "zero-sound {N} {L} {d} ω Y Z T i₀ j e A b hn hj (node hl ch) ρ =\n"),
 ("bt-sound {N} {zero} ω Y Z T n₁ cov tree r ρ = z≤n\n", "bt-sound {N} {zero} {d} ω Y Z T n₁ cov tree r ρ = z≤n\n"),
 ("bt-sound {N} {suc L′} ω Y Z T n₁ cov tree zero ρ =\n", "bt-sound {N} {suc L′} {d} ω Y Z T n₁ cov tree zero ρ =\n"),
 ("bt-sound {N} {suc L′} ω Y Z T n₁ cov tree (suc r′) ρ = ≤-trans hroot", "bt-sound {N} {suc L′} {d} ω Y Z T n₁ cov tree (suc r′) ρ = ≤-trans hroot"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:60]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
