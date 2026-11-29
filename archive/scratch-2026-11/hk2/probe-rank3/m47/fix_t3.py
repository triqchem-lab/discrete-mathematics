p = '/Users/zesheng/work/discrete-mathematics/engineering/tests/test_oracle_matrix_subspace_gf3.py'
s = open(p, encoding='utf-8').read()
pairs = [
 ('        self.assertIn("bt₁ T ω A b orth hyp cov k₀ y₀ z₀ nz (suc r) ρ = s≤s (hyp i ρ′)", code)\n',
  '        self.assertIn("T ω A b orth hyp cov k₀ y₀ z₀ nz (suc r) ρ = s≤s (hyp i ρ′)", code)\n'),
 ('        for name in ("argmax", "BT", "res-eq", "res", "zero-sound", "sound", "nz-or-zero", "bt-sound"):\n',
  '        for name in ("argmax", "res-eq", "res", "zero-sound", "sound", "nz-or-zero", "bt-sound"):      # data BT 另行逐字核对\n'),
 ('''            self.assertIn("  bt₁ T%s ω%s A%s 9 orth%s hyp%s cov%s fzero (fzero , fzero) ((fsuc fzero) , fzero) (λ ()) r (rank-ix B%s ρ)"
                          % (n, n, n, n, n, n, n), code)
''',
  '''        # 非零点各取自己基矩阵的第一个非零元: 轨道 28 是 (0; (0,0), (1,0)), 轨道 63 是 (0; (1,0), (0,0))
        self.assertIn("bt₁ T₂₈ ω₂₈ A₂₈ 9 orth₂₈ hyp₂₈ cov₂₈ fzero (fzero , fzero) ((fsuc fzero) , fzero) (λ ()) r (rank-ix B₂₈ ρ)", code)
        self.assertIn("bt₁ T₆₃ ω₆₃ A₆₃ 9 orth₆₃ hyp₆₃ cov₆₃ fzero ((fsuc fzero) , fzero) (fzero , fzero) (λ ()) r (rank-ix B₆₃ ρ)", code)
'''),
 ('            self.assertIn(", nd%s ; (fsuc i″) h → ⊥-elim (no-lt₁ i″ h) })" % "₁₂₃₄₅₆七"[q], code)\n',
  '            self.assertIn(", nd%s ; (fsuc i″) h → ⊥-elim (no-lt₁ i″ h) })" % "₁₂₃₄₅₆₇"[q], code)\n'),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:60]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
compile(s, 'x', 'exec')
