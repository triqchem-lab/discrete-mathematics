p = '/Users/zesheng/work/discrete-mathematics/engineering/tests/test_oracle_matrix_subspace_gf3.py'
s = open(p, encoding='utf-8').read()
a = '''        for n in ("₂₈", "₆₃"):
            self.assertIn("V%s-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B%s) r → 10 ≤ r" % (n, n), code)
'''
b = '''        for n in ("₂₈", "₆₃"):
            self.assertIn("V%s-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B%s) r → 10 ≤ r" % (n, n), code)
            self.assertIn("hyp%s i = FR%s.bound i" % (n, n), code)
'''
assert s.count(a) == 1
s = s.replace(a, b)
a = '''        self.assertIn("bt₁ T₆₃ ω₆₃ A₆₃ 9 orth₆₃ hyp₆₃ cov₆₃ fzero ((fsuc fzero) , fzero) (fzero , fzero) (λ ()) r (rank-ix B₆₃ ρ)", code)
            self.assertIn("hyp%s i = FR%s.bound i" % (n, n), code)
'''
b = '''        self.assertIn("bt₁ T₆₃ ω₆₃ A₆₃ 9 orth₆₃ hyp₆₃ cov₆₃ fzero ((fsuc fzero) , fzero) (fzero , fzero) (λ ()) r (rank-ix B₆₃ ρ)", code)
'''
assert s.count(a) == 1
s = s.replace(a, b)
compile(s, 'x', 'exec')
open(p, 'w', encoding='utf-8').write(s)
print('ok')
