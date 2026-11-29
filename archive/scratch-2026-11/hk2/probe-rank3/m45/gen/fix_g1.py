p = '/tmp/hk2/probe-rank3/m45/gen/gen_m46.py'
s = open(p, encoding='utf-8').read()
pairs = [
 ("    r, c = next((r, c) for r in range(3) for c in range(3) if B[0][3 * r + c])\n",
  "    # 非零点: T k₀ (a, b) (k′, k) = [b = k]·B[k₀](k′, a); 取 k₀ = 0, b = k = 0\n"
  "    r, c = next((r, c) for r in range(3) for c in range(3) if B[0][3 * r + c])\n"
  "    assert (1 if 0 == 0 else 0) * B[0][3 * r + c] % 3 != 0\n"),
 ("  bt₁ T%s ω%s A%s 9 orth%s hyp%s cov%s (%s , fzero) (%s , fzero) (λ ()) r (rank-ix B%s ρ)' % (\n",
  "  bt₁ T%s ω%s A%s 9 orth%s hyp%s cov%s fzero (%s , fzero) (%s , fzero) (λ ()) r (rank-ix B%s ρ)' % (\n"),
]
for a, b in pairs:
    assert s.count(a) == 1, a
    s = s.replace(a, b)
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
