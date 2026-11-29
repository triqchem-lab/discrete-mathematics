p = 'TensorRankBacktrackGF3.agda'
s = open(p, encoding='utf-8').read()
pairs = [
 ("open import Data.Fin using (Fin; toℕ; inject+; raise) renaming (zero to fzero; suc to fsuc)\n",
  "open import Data.Fin using (Fin; toℕ; _↑ˡ_; _↑ʳ_) renaming (zero to fzero; suc to fsuc)\n"),
 ("inject+ n i)", "i ↑ˡ n)"),
 ("inject+ D i)", "i ↑ˡ D)"),
 ("raise m j)", "j ↑ʳ m)"),
 ("raise r j)", "j ↑ʳ r)"),
 ("--   inject+·raise·toℕ(Data.Fin)", "--   _↑ˡ_·_↑ʳ_·toℕ(Data.Fin)"),
 ("-- ★ Fin (m + n) 上的和 = 前 m 项之和 ⊕ 后 n 项之和\n", "-- ★ Fin (m + n) 上的和 = 前 m 项之和 ⊕ 后 n 项之和（i ↑ˡ n 是前段的嵌入, j ↑ʳ m 是后段的）\n"),
]
for a, b in pairs:
    assert s.count(a) >= 1, a[:50]
    s = s.replace(a, b)
rest = s.replace('pad-inject+', '').replace('pad-raise', '')
assert 'inject+' not in rest and 'raise' not in rest, [l for l in rest.split('\n') if 'inject+' in l or 'raise' in l][:3]
open(p, 'w', encoding='utf-8').write(s)
print('ok')
