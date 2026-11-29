p = 'TensorRankBacktrackGF3.agda'
s = open(p, encoding='utf-8').read()
pairs = [
 ("open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (rank-drop; skip)\n",
  "open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (rank-drop; skip; _≡ₜ?_)\n"),
 ("open import Sovereign.Algebra.LinearAlgebra.TensorRankTreeGF3 using (nz-or-zero)\n", ""),
 ("-- 反设的主体: 恰好 L′ 项的分解（不足的补零项）+ 树 ⟹ 矛盾。z 是候选集里的一个固定元素（给恒零的项当类）。\n",
  "-- 一个向量要么有非零分量, 要么恒零\nnz-or-zero : ∀ {d} (a : Fin d → Trit) → (Σ (Fin d) (λ k → (a k) ≢ T₀)) ⊎ (∀ k → (a k) ≡ T₀)\nnz-or-zero {zero} a = inj₂ (λ ())\nnz-or-zero {suc d} a with a fzero ≡ₜ? T₀\n... | no h = inj₁ (fzero , h)\n... | yes h with nz-or-zero {d} (λ k → a (fsuc k))\n...   | inj₁ (k , hk) = inj₁ (fsuc k , hk)\n...   | inj₂ z = inj₂ (λ { fzero → h ; (fsuc k) → z k })\n\n-- 反设的主体: 恰好 L′ 项的分解（不足的补零项）+ 树 ⟹ 矛盾。z 是候选集里的一个固定元素（给恒零的项当类）。\n"),
 ("--   · §6 ★★ bt-sound: 树上的张量至少 L 项。\n",
  "--   · §6 nz-or-zero、bt-refute（补成 L−1 项后推出矛盾）、★★ bt-sound: 树上的张量至少 L 项。\n"),
 ("--   kill(TensorRankLeafGF3, M45) / nz-or-zero(TensorRankTreeGF3, M47) /\n", "--   kill(TensorRankLeafGF3, M45) /\n"),
 ("rank-drop·skip(TensorRankAlgebraGF3, M23)", "rank-drop·skip·_≡ₜ?_(TensorRankAlgebraGF3, M23)"),
 ("--   与 M47 相比, 节点不再带每条边的限制矩阵与各层的基: 叶子直接带自己子空间在根坐标下的基 A 与正交性, 实例更短。\n",
  "--   与上一轮只做「mask = 整条路径」的版本（PROVEN §三十三 的 M47, 已被本件取代）相比, 节点不再带每条边的限制矩阵与各层的基:\n--   叶子直接带自己子空间在根坐标下的基 A 与正交性, 实例更短。\n"),
 ("--   M47 的 ★★ bt-sound 只覆盖 mask = 整条路径的树。验证端的树（README §5.3）允许叶子只选路径的一部分（必含最新一项）,\n",
  "--   验证端的树（README §5.3）允许叶子只选路径的一部分（必含最新一项）,\n"),
]
for a, b in pairs:
    assert s.count(a) == 1, a[:60]
    s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
print('ok')
