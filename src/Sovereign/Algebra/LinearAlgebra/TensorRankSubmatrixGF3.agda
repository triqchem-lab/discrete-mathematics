{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankSubmatrixGF3
-- M52: 沿第二变元展平, 一个 b×b 子矩阵可逆 ⟹ 至少 b 项（2026-11-29 登记; 立项书 F-T8a）。
--
-- 数学背景
--   把张量 TH : X × Y × Z 写在基上（X = Fin e, Y = Pos 3, Z = Out 3）, 读法是 TH x (a, b) (k′, k) = [b = k]·Hm x k′ a。
--   沿 Y 展平得到 9 × (e·9) 的矩阵 F[y][(x, k′, k)]。M45 的 ★ rows-bound-y 说: Y 里有 b 个点, 作为 F 的行线性无关, 张量就至少 b 项。
--   M45 的 ★ module FlattenRows 是「9 行全取、每列 3 行拼成 9 行独立」的一种证书格式。本件给出更一般的一种:
--   任取 b 行 row j = (a_j, b_j) 与 b 列 col q = (x_q, k′_q, k_q), 令 G j q = [b_j = k_q]·Hm x_q k′_q a_j（F 的 b×b 子矩阵）;
--   只要给出 G 的右逆 C（Σ_q G j q ⊗ C q j′ = [j = j′], 闭项由内核归约核对）, 这 b 行就线性无关。
--   论证: 若 Σ_j κ j ⊗ TH x (row j) z ≡ 0 对所有 x、z 成立, 在选中的 b 列上取值得 κ·G ≡ 0;
--   于是 κ ≡ κ·(G·C) ≡ (κ·G)·C ≡ 0。
--   FlattenRows 是本件在「行 = Y 的全部 9 个点、列按块选取」时的特例; 这里不取代它（它的证书格式更短）。
--   用途: 证书里 flatten 类的叶子与条目（界 = 循环展平秩）; 当沿 Y 的展平秩达到界时, 直接给出子矩阵与右逆即可。
--
-- 本件给出的（内核定理）
--   · ★ module SubMatrix: bound —— y-展平的 b×b 子矩阵有右逆 ⟹ 至少 b 项。
--
-- 诚实边界
--   · 只管沿 Y 的展平; 沿 X、Z 的展平要先把分解轮换或对换（M22 的 rank-swap / rank-rot）。
--   · 不改进任何数字。
--
-- 复用（先查后写）: rows-bound-y(TensorRankLeafGF3, M45) / RankLE(TensorRankIndexGF3, M22) /
--   sumFin·sumFin-cong·sumFin-zero(GF3LaplacianN) / sumFin-δ(GF3Dim) / sumFin-⊗ʳ(TensorRankPowGF3) /
--   sumFin-swap-lin(TensorRankAlgebraGF3, M23) / δc(GF3Dim) / ⊗-comm·⊗-zeroʳ(Base.Trit) / Pos·Out(TensorRankGF3)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankSubmatrixGF3 where

open import Data.Nat using (ℕ; _≤_)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong)

open import Sovereign.Base.Trit using (Trit; T₀; _⊗_; ⊗-comm; ⊗-zeroʳ)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin; sumFin-cong; sumFin-zero)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc; sumFin-δ)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (sumFin-swap-lin)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPowGF3 using (sumFin-⊗ʳ)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3 using (rows-bound-y)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)

--------------------------------------------------------------------------------
-- §1 子矩阵可逆 ⟹ 独立行数
--------------------------------------------------------------------------------

-- TH 写在 e 个基向量上, 读法是 TH x (a, b) (k′, k) = [b = k]·Hm x k′ a。
-- 选 b 行 row j = (a_j, b_j)、b 列 col q = (x_q, k′_q, k_q); 证书是子矩阵 G j q = [b_j = k_q]·Hm x_q k′_q a_j 的右逆 C。
module SubMatrix (e b : ℕ) (TH : Fin e → Pos 3 → Out 3 → Trit) (Hm : Fin e → Fin 3 → Fin 3 → Trit)
                 (read : ∀ (x : Fin e) (a b k' k : Fin 3) → (TH x (a , b) (k' , k)) ≡ ((δc b k) ⊗ (Hm x k' a)))
                 (row : Fin b → Fin 3 × Fin 3)
                 (col : Fin b → Fin e × Fin 3 × Fin 3)
                 (C : Fin b → Fin b → Trit)
                 (cert : ∀ j j' → sumFin (λ q → ((δc (proj₂ (row j)) (proj₂ (proj₂ (col q)))) ⊗
                                                 (Hm (proj₁ (col q)) (proj₁ (proj₂ (col q))) (proj₁ (row j)))) ⊗ (C q j')) ≡ (δc j' j)) where

  -- y-展平的 b×b 子矩阵
  G : Fin b → Fin b → Trit
  G j q = (δc (proj₂ (row j)) (proj₂ (proj₂ (col q)))) ⊗ (Hm (proj₁ (col q)) (proj₁ (proj₂ (col q))) (proj₁ (row j)))

  -- b 行的一个线性关系在选中的列上取值: κ·G ≡ 0
  col-eq : ∀ (κ : Fin b → Trit) → (∀ x z → sumFin (λ j → (κ j) ⊗ (TH x (row j) z)) ≡ T₀) → ∀ q →
    sumFin (λ j → (κ j) ⊗ (G j q)) ≡ T₀
  col-eq κ h q =
    trans (sumFin-cong (λ j → cong (λ v → (κ j) ⊗ v)
                        (sym (read (proj₁ (col q)) (proj₁ (row j)) (proj₂ (row j)) (proj₁ (proj₂ (col q))) (proj₂ (proj₂ (col q)))))))
          (h (proj₁ (col q)) ((proj₁ (proj₂ (col q))) , (proj₂ (proj₂ (col q)))))

  -- κ·G ≡ 0 且 G·C = I ⟹ κ ≡ 0:
  --   T₀ ≡ Σ_q C ⊗ T₀ ≡ Σ_q C ⊗ (κ·G) ≡ Σ_q C ⊗ Σ_j (G ⊗ κ) ≡ Σ_j (Σ_q C ⊗ G) ⊗ κ ≡ Σ_j (Σ_q G ⊗ C) ⊗ κ ≡ Σ_j [j = j′] ⊗ κ j ≡ κ j′
  inj : ∀ (κ : Fin b → Trit) → (∀ x z → sumFin (λ j → (κ j) ⊗ (TH x (row j) z)) ≡ T₀) → ∀ j' → (κ j') ≡ T₀
  inj κ h j' = sym chain
    where
    chain : T₀ ≡ (κ j')
    chain =
      (trans (sym (trans (sumFin-⊗ʳ (λ q → C q j') T₀) (⊗-zeroʳ (sumFin (λ q → C q j')))))
            (trans (sumFin-cong (λ q → cong (λ v → (C q j') ⊗ v) (sym (col-eq κ h q))))
                  (trans (sumFin-cong (λ q → cong (λ v → (C q j') ⊗ v) (sumFin-cong (λ j → (⊗-comm (κ j) (G j q))))))
                        (trans (sumFin-swap-lin b b (λ q → C q j') (λ j q → G j q) κ)
                              (trans (sumFin-cong (λ j → trans (cong (λ v → v ⊗ (κ j)) (sumFin-cong (λ q → (⊗-comm (C q j') (G j q)))))
                                                      (cong (λ v → v ⊗ (κ j)) (cert j j'))))
                                    (sumFin-δ (λ j → κ j) j'))))))

  -- ★ 沿 Y 展平: 选中的 b 行线性无关, 张量至少 b 项
  bound : ∀ {r} → RankLE (Fin e) (Pos 3) (Out 3) TH r → b ≤ r
  bound ρ = rows-bound-y TH ρ row inj
