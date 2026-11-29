p = 'TensorRankTransportGF3.agda'
s = open(p, encoding='utf-8').read()
n0 = len(s)
def rep(a, b):
    global s
    assert s.count(a) == 1, (s.count(a), a[:70])
    s = s.replace(a, b)

rep("""--   读法（M36 的 mm-δ）: SL M (a, b) (k′, k) = [b = k]·M(k′, a) = tr(M·E_ab·E_kk′)。
--   第二因子的点 (a, b) 读作 E_ab, 第三因子的点 (k′, k) 读作 E_kk′（行 = 第二个分量）。记 L = q_lᵀ、R = s_r⁻ᵀ:
--   · 无转置 C = L·N·R:  tr(C·E_u·Ê_v) = tr(N·(R·E_u)·(Ê_v·L)),
--     所以 SL(B′) y z = Σ_i α y i ⊗ Σ_j β z j ⊗ SL(C) (unpos i) (unpos j), α = 右乘 R⁻¹ 的矩阵, β = Ê ↦ Ê·L⁻¹ 的矩阵;
--   · 有转置 C = (L·N·R)ᵀ: tr(C·E_u·Ê_v) = tr(N·(R·Ê_vᵀ)·(E_uᵀ·L)), 两个变元是交叉的:
--     所以 SL(B′) y z = Σ_i α y i ⊗ Σ_j β z j ⊗ SL(C) (unpos j) (unpos i), α = 右乘 R⁻¹ 的矩阵, β = E ↦ Eᵀ·L⁻¹ 的矩阵。
""", """--   读法（M36 的 mm-δ）: SL M (a, b) (k′, k) = [b = k]·M(k′, a) = tr(M·E_ab·E_kk′)。
--   第二因子的点 (a, b) 读作 E_ab, 第三因子的点 (k′, k) 读作 E_kk′（行 = 第二个分量）。于是有三条与坐标无关的恒等式:
--   · 右复合落在第二变元: SL (M·R) y z = Σ_i αR R y i ⊗ SL M (unpos i) z（αR R 是 y ↦ R·y 的矩阵）;
--   · 左复合落在第三变元: SL (X·M) y z = Σ_j βT X z j ⊗ SL M y (unpos j)（βT X 是 v ↦ Ê_v·X 的矩阵）;
--   · 转置对换两个变元: SL (Mᵀ) y z = SL M z y。
--   由此得到两条搬运定理, 实例只需给出闭项矩阵等式 B′_k = Li·C_k·Ri（逐项, 内核归约核对, 这同时核对了 Li、Ri 确是逆）:
--   · transport-mat（无转置, C_k = L·B′_k·R）; · transport-matᵀ（有转置, C_k = (L·B′_k·R)ᵀ, 源张量的两个变元对换着用）。
""")
rep("""--   · §1 pos₉ / unpos（Pos 3 ↔ Fin 9）、αR / βT / γL（右乘、Ê ↦ Ê·M、E ↦ Eᵀ·M 的矩阵）、rank-coef-gen（任意张量: 基指标形式 → 系数形式）;
--   · §2 pull₂ / pull₃（沿一个函数换指标）、★ push₂ / push₃（沿线性变换把分解推出去; 不需要逆）、swap-yz;
--   · §3 ★★ transport: S 的分解 + 逐点等式 ⟹ TB B′ 的分解; to-basis（系数形式 → 基指标形式）;
--     有转置的形状把 S 的两个变元对换着写（S k y z = SL (C k) z y）, 源分解先用 swap-yz 对换; Pos 3 与 Out 3 定义相等;""",
    """--   · §1 pos₉ / unpos（Pos 3 ↔ Fin 9）及与 combine 的互逆、αR / βT（右乘、Ê ↦ Ê·M 的矩阵）、rank-coef-gen（任意张量: 基指标形式 → 系数形式）;
--   · §2 pull₂ / pull₃（沿一个函数换指标）、★ push₂ / push₃（沿线性变换把分解推出去; 不需要逆）、swap-yz;
--   · §3 ★★ transport: S 的分解 + 逐点等式 ⟹ TB B′ 的分解; to-basis（系数形式 → 基指标形式）;
--   · §4 矩阵乘 ·₃ 与转置 tr₃; ★ SL-·ʳ / SL-·ˡ / SL-ᵀ（三条恒等式）、·-ᵀ（乘积转置的换位）;
--     ★★ transport-mat / transport-matᵀ: 闭项矩阵等式 B′_k = Li·C_k·Ri ⟹ C 上的分解给出 TB B′ 的分解;""")
rep("""--   · 群元素 (L, R, 转置) 怎么找不在本件: 证书的见证给出, 实例里只做闭项核对。
--   · 不改进任何数字。
""", """--   · 群元素 (L, R, 转置) 怎么找不在本件: 证书的见证给出, 实例里只做闭项核对。
--   · 不改进任何数字。
--   · 历史教训（2026-11-29）: 第一版把第三因子的点按 E_k′k 读, β 用了「左乘」的矩阵; 数值上只在两个矩阵对角的块上成立
--     （全量 14,806 片平面叶子里 8,185 片）, 试点轨道 27 的见证恰好全是 q_l = I, 没有区分力; 全量核对后才改对。
""")
rep("""--   combine·remQuot(Data.Fin) / Pos·Out(TensorRankGF3)。""",
    """--   combine·remQuot·remQuot-combine(Data.Fin / Data.Fin.Properties) / sumFin-combine(TensorRankPowGF3, M16) /
--   δc-sym(TensorRankFlattenGF3) / ⊗-comm(Base.Trit) / Pos·Out(TensorRankGF3)。""")
rep("""open import Data.Fin using (Fin; combine; remQuot) renaming (zero to fzero; suc to fsuc)""",
    """open import Data.Fin using (Fin; combine; remQuot) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (remQuot-combine)""")
rep("""open import Sovereign.Base.Trit using (Trit; _⊗_)
""", """open import Sovereign.Base.Trit using (Trit; _⊗_; ⊗-comm)
""")
rep("""open import Sovereign.Algebra.LinearAlgebra.TensorRankPowGF3 using (sumFin-⊗ʳ)""",
    """open import Sovereign.Algebra.LinearAlgebra.TensorRankPowGF3 using (sumFin-⊗ʳ; sumFin-combine)
open import Sovereign.Algebra.LinearAlgebra.TensorRankFlattenGF3 using (δc-sym)""")

# γL 删掉（有转置用的是 αR + 交叉）
a = s.index("-- 转置后右乘: (a, b) ↦ E_ba·L = Σ_c L_ac·E_bc")
b = s.index("-- 任意张量: 基指标形式 → 系数形式")
s = s[:a] + s[b:]

rep("""-- 任意张量: 基指标形式 → 系数形式（M45 的 rank-coef 抽掉对张量形状的依赖）""",
    """-- unpos 是 pos₉ 的左逆、右逆（stdlib）
unpos-combine : ∀ p q → (unpos (combine p q)) ≡ (p , q)
unpos-combine p q = remQuot-combine p q

-- 任意张量: 基指标形式 → 系数形式（M45 的 rank-coef 抽掉对张量形状的依赖）""")

rep("""--------------------------------------------------------------------------------
-- §4 叶子的基读成规范平面的基
--------------------------------------------------------------------------------
""", """--------------------------------------------------------------------------------
-- §4 矩阵乘与三条恒等式
--------------------------------------------------------------------------------

-- 矩阵乘（3×3, GF(3)）
_·₃_ : Mat₃ → Mat₃ → Mat₃
(X ·₃ Y) i j = sumFin (λ k → (X i k) ⊗ (Y k j))

-- 转置
tr₃ : Mat₃ → Mat₃
(tr₃ M) i j = M j i

-- ★ 右复合落在第二变元: SL (M·R) y z = Σ_i αR R (pos₉ y) i ⊗ SL M (unpos i) z
SL-·ʳ : ∀ M R (y : Pos 3) (z : Out 3) → (SL (M ·₃ R) y z) ≡ sumFin (λ i → (αR R (pos₉ y) i) ⊗ (SL M (unpos i) z))
SL-·ʳ M R (a , b) (k' , k) =
  trans (sumFin-⊗ʳ (λ p → (M k' p) ⊗ (R p a)) (δc b k))
        (trans (sumFin-cong (λ p → sym (TritSolver.solve 4 (λ m r d1 d2 → ((m :* r) :* d2) := (r :* d1) :* (m :* d2)) refl (M k' p) (R p a) (δc q b) (δc b k))))
              (trans (sym (sumFin-cong (λ p → sumFin-δ (λ q → (R p a) ⊗ ((M k' p) ⊗ (δc q k))) b))))
                    (trans (sym (sumFin-cong (λ p → sumFin-cong (λ q → TritSolver.solve 4 (λ r d1 m d2 → (r :* d1) :* (m :* d2) := (d1 :* r) :* (m :* d2)) refl (R p a) (δc q b) (M k' p) (δc q k)))))
                          (trans (sym (sumFin-combine 3 3 (λ i → (αR R (pos₉ (a , b)) i) ⊗ (SL M (unpos i) (k' , k)))))
                                (sym (sumFin-cong (λ p → sumFin-cong (λ q → cong₂ (λ u v → u ⊗ v)
                                   (cong₂ (λ u v → (R u a) ⊗ (δc v b)) (cong proj₁ (unpos-combine p q)) (cong proj₂ (unpos-combine p q)))
                                   (trans (SL-eval M (proj₁ (unpos (combine p q))) (proj₂ (unpos (combine p q))) k' k)
                                          (cong₂ (λ u v → (M k' u) ⊗ (δc v k)) (cong proj₁ (unpos-combine p q)) (cong proj₂ (unpos-combine p q))))))))))))
  where
  q = ?

-- ★ 左复合落在第三变元: SL (X·M) y z = Σ_j βT X (pos₉ z) j ⊗ SL M y (unpos j)
SL-·ˡ : ∀ X M (y : Pos 3) (z : Out 3) → (SL (X ·₃ M) y z) ≡ sumFin (λ j → (βT X (pos₉ z) j) ⊗ (SL M y (unpos j)))
SL-·ˡ = ?

-- ★ 转置对换两个变元
SL-ᵀ : ∀ M (y : Pos 3) (z : Out 3) → (SL (tr₃ M) y z) ≡ (SL M z y)
SL-ᵀ M (a , b) (k' , k) = trans (cong₂ (λ u v → u ⊗ v) refl (δc-sym b k)) (sym (SL-eval M k' k a b))

-- 乘积转置的换位: X·Yᵀ = (Y·Xᵀ)ᵀ
·-ᵀ : ∀ X Y (i j : Fin 3) → ((X ·₃ (tr₃ Y)) i j) ≡ (((Y ·₃ (tr₃ X)) ᵀ) i j)
·-ᵀ = ?

--------------------------------------------------------------------------------
-- §5 搬运定理
--------------------------------------------------------------------------------

PLACEHOLDER

--------------------------------------------------------------------------------
-- §6 叶子的基读成规范平面的基
--------------------------------------------------------------------------------
""")
open(p, 'w', encoding='utf-8').write(s)
print('M54 源: %d → %d 字符' % (n0, len(s)))
