{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3
-- M53: 证书里 d = 1 的 3 条直线与 d = 2 的 7 个展平平面进内核（2026-11-29 登记; 立项书 F-T8a 收口）。
--
-- 数学背景
--   证书的条目里 flatten 类共 15 条: d = 0 一条（零空间, 界 0）、d = 1 三条（直线, 界 3 / 6 / 9）、d = 2 七条（平面, 界 6 / 9）、
--   d = 3 四条（界 9）。本件做 d = 1、2 的十条。
--   · 直线: 张量是 x ↦ SL (M x), 至少 3·rk(M) 项（M50 的 ★ line-bound≡）; 基矩阵的秩是 轨道 1: 1, 轨道 2: 2, 轨道 3: 3。
--   · 平面: 证书的界就是循环展平秩, 而且沿第二变元 Y 的展平秩已经等于界（三个循环展平秩见各条的注释）,
--     所以用 M52 的 ★ module SubMatrix: 选 b 行 (a, b) 与 b 列 (x, k′, k), 给出 b×b 子矩阵的右逆 C。
--     界 9 的五条取 Y 的全部 9 行; 界 6 的两条（轨道 4、6, 基矩阵都是秩 1）取 6 行。
--   加上 M41（forced 平面, 轨道 5）与 M51（6 条回溯平面）, 证书里 1 ≤ d ≤ 2 的 17 条全部有了内核下界。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   · §1 三条直线: ★★ V₁-bound / V₂-bound / V₃-bound（至少 3 / 6 / 9 项）;
--   · §2 七个平面: 每条的 B、Hm、read、row、col、C、cert（内核归约核对）、module SM、★★ V-bound。
--
-- 诚实边界
--   · 都是下界, 不是真实秩; 不改进全空间的内核下界（仍是 11, M37）。
--   · 行、列、右逆由生成器从约束行算出（/tmp 下的 gen_m53.py）, 闭项的正确性由内核归约核对。
--
-- 复用（先查后写）: line-bound≡(TensorRankLineGF3, M50) / ★ module SubMatrix(TensorRankSubmatrixGF3, M52) /
--   ix·rank-ix(TensorRankLeafGF3, M45) / rank-cong(TensorRankAlgebraGF3, M23) / ⊗-comm(Base.Trit) /
--   SL-eval(Matrix3HyperplaneGF3, M36) / TB·par(Matrix3SubspaceGF3, M38) / Mat₃(Matrix3DetGF3) /
--   RankLE(TensorRankIndexGF3, M22) / δc·sumFin-δ(GF3Dim) / sumFin(GF3LaplacianN) /
--   Pos·Out(TensorRankGF3) / ≤-refl(stdlib)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 where

open import Data.Nat using (ℕ; _≤_)
open import Data.Nat.Properties using (≤-refl)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; ⊗-comm)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc; sumFin-δ)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (rank-cong)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (SL-eval)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (par; TB)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLineGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankSubmatrixGF3


--------------------------------------------------------------------------------
-- §1 三条直线
--------------------------------------------------------------------------------

-- 轨道 1: V = span{000000001}（8 条约束的零空间）, 基矩阵的秩 1, 界 3 = 3·秩
B₁ : Fin 1 → Mat₃
B₁ fzero i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero)))))

-- ★★ 直线上的张量至少 3 项
V₁-bound : ∀ r → RankLE (Fin 1 → Trit) (Pos 3) (Out 3) (TB B₁) r → 3 ≤ r
V₁-bound r ρ =
  line-bound≡ B₁ (λ c k → δc c k) 3 refl (rank-cong (λ c y z → sym (sumFin-δ (λ k → ix B₁ k y z) c)) (rank-ix B₁ ρ))

-- 轨道 2: V = span{000002010}（8 条约束的零空间）, 基矩阵的秩 2, 界 6 = 3·秩
B₂ : Fin 1 → Mat₃
B₂ fzero i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))

-- ★★ 直线上的张量至少 6 项
V₂-bound : ∀ r → RankLE (Fin 1 → Trit) (Pos 3) (Out 3) (TB B₂) r → 6 ≤ r
V₂-bound r ρ =
  line-bound≡ B₂ (λ c k → δc c k) 6 refl (rank-cong (λ c y z → sym (sumFin-δ (λ k → ix B₂ k y z) c)) (rank-ix B₂ ρ))

-- 轨道 3: V = span{002010100}（8 条约束的零空间）, 基矩阵的秩 3, 界 9 = 3·秩
B₃ : Fin 1 → Mat₃
B₃ fzero i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))

-- ★★ 直线上的张量至少 9 项
V₃-bound : ∀ r → RankLE (Fin 1 → Trit) (Pos 3) (Out 3) (TB B₃) r → 9 ≤ r
V₃-bound r ρ =
  line-bound≡ B₃ (λ c k → δc c k) 9 refl (rank-cong (λ c y z → sym (sumFin-δ (λ k → ix B₃ k y z) c)) (rank-ix B₃ ρ))

--------------------------------------------------------------------------------
-- §2 七个展平平面
--------------------------------------------------------------------------------
-- 轨道 4: V = span{000000010, 000000001}（7 条约束的零空间）, 基矩阵的秩 [1, 1], 界 6
--   三个循环展平秩 (x|yz, y|xz, z|xy) = [2, 6, 3]: 沿 y 的展平秩 6 = 界
B₄ : Fin 2 → Mat₃
B₄ fzero i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))
B₄ (fsuc fzero) i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero)))))

Hm₄ : Fin 2 → Fin 3 → Fin 3 → Trit
Hm₄ x k′ a = B₄ x k′ a

read₄ : ∀ (x : Fin 2) (a b k′ k : Fin 3) → (ix B₄ x (a , b) (k′ , k)) ≡ ((δc b k) ⊗ (Hm₄ x k′ a))
read₄ x a b k′ k = trans (SL-eval (B₄ x) a b k′ k) (⊗-comm (Hm₄ x k′ a) (δc b k))

-- 选中的 6 行 (a, b): (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)
row₄ : Fin 6 → Fin 3 × Fin 3
row₄ fzero = ((fsuc fzero) , fzero)
row₄ (fsuc fzero) = ((fsuc fzero) , (fsuc fzero))
row₄ (fsuc (fsuc fzero)) = ((fsuc fzero) , (fsuc (fsuc fzero)))
row₄ (fsuc (fsuc (fsuc fzero))) = ((fsuc (fsuc fzero)) , fzero)
row₄ (fsuc (fsuc (fsuc (fsuc fzero)))) = ((fsuc (fsuc fzero)) , (fsuc fzero))
row₄ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = ((fsuc (fsuc fzero)) , (fsuc (fsuc fzero)))

-- 选中的 6 列 (x, k′, k): (0, 2, 0), (0, 2, 1), (0, 2, 2), (1, 2, 0), (1, 2, 1), (1, 2, 2)
col₄ : Fin 6 → Fin 2 × Fin 3 × Fin 3
col₄ fzero = (fzero , (fsuc (fsuc fzero)) , fzero)
col₄ (fsuc fzero) = (fzero , (fsuc (fsuc fzero)) , (fsuc fzero))
col₄ (fsuc (fsuc fzero)) = (fzero , (fsuc (fsuc fzero)) , (fsuc (fsuc fzero)))
col₄ (fsuc (fsuc (fsuc fzero))) = ((fsuc fzero) , (fsuc (fsuc fzero)) , fzero)
col₄ (fsuc (fsuc (fsuc (fsuc fzero)))) = ((fsuc fzero) , (fsuc (fsuc fzero)) , (fsuc fzero))
col₄ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = ((fsuc fzero) , (fsuc (fsuc fzero)) , (fsuc (fsuc fzero)))

-- 子矩阵 G j q = [b_j = k_q]·B[x_q](k′_q, a_j) 的右逆: G·C = I（闭项, 由内核归约核对）
C₄ : Fin 6 → Fin 6 → Trit
C₄ fzero fzero = T₁
C₄ fzero (fsuc fzero) = T₀
C₄ fzero (fsuc (fsuc fzero)) = T₀
C₄ fzero (fsuc (fsuc (fsuc fzero))) = T₀
C₄ fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₄ fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₄ (fsuc fzero) fzero = T₀
C₄ (fsuc fzero) (fsuc fzero) = T₁
C₄ (fsuc fzero) (fsuc (fsuc fzero)) = T₀
C₄ (fsuc fzero) (fsuc (fsuc (fsuc fzero))) = T₀
C₄ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₄ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₄ (fsuc (fsuc fzero)) fzero = T₀
C₄ (fsuc (fsuc fzero)) (fsuc fzero) = T₀
C₄ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = T₁
C₄ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) = T₀
C₄ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₄ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₄ (fsuc (fsuc (fsuc fzero))) fzero = T₀
C₄ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = T₀
C₄ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = T₀
C₄ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) = T₁
C₄ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₄ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₄ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = T₀
C₄ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = T₀
C₄ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) = T₀
C₄ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) = T₀
C₄ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₁
C₄ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₄ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = T₀
C₄ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = T₀
C₄ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) = T₀
C₄ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₄ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₄ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₁

cert₄ : ∀ (j j′ : Fin 6) →
  sumFin (λ q → ((δc (proj₂ (row₄ j)) (proj₂ (proj₂ (col₄ q)))) ⊗ (Hm₄ (proj₁ (col₄ q)) (proj₁ (proj₂ (col₄ q))) (proj₁ (row₄ j)))) ⊗ (C₄ q j′)) ≡ (δc j′ j)
cert₄ fzero fzero = refl
cert₄ fzero (fsuc fzero) = refl
cert₄ fzero (fsuc (fsuc fzero)) = refl
cert₄ fzero (fsuc (fsuc (fsuc fzero))) = refl
cert₄ fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₄ fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₄ (fsuc fzero) fzero = refl
cert₄ (fsuc fzero) (fsuc fzero) = refl
cert₄ (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₄ (fsuc fzero) (fsuc (fsuc (fsuc fzero))) = refl
cert₄ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₄ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₄ (fsuc (fsuc fzero)) fzero = refl
cert₄ (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₄ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₄ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) = refl
cert₄ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₄ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₄ (fsuc (fsuc (fsuc fzero))) fzero = refl
cert₄ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = refl
cert₄ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = refl
cert₄ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) = refl
cert₄ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₄ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₄ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = refl
cert₄ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = refl
cert₄ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) = refl
cert₄ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) = refl
cert₄ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₄ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₄ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = refl
cert₄ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = refl
cert₄ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) = refl
cert₄ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₄ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₄ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl

module SM₄ = SubMatrix 2 6 (ix B₄) Hm₄ read₄ row₄ col₄ C₄ cert₄

-- ★★ 平面上的张量至少 6 项
V₄-bound : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₄) r → 6 ≤ r
V₄-bound r ρ = SM₄.bound (rank-ix B₄ ρ)

-- 轨道 6: V = span{000001000, 000000010}（7 条约束的零空间）, 基矩阵的秩 [1, 1], 界 6
--   三个循环展平秩 (x|yz, y|xz, z|xy) = [2, 6, 6]: 沿 y 的展平秩 6 = 界
B₆ : Fin 2 → Mat₃
B₆ fzero i j = (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))
B₆ (fsuc fzero) i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))

Hm₆ : Fin 2 → Fin 3 → Fin 3 → Trit
Hm₆ x k′ a = B₆ x k′ a

read₆ : ∀ (x : Fin 2) (a b k′ k : Fin 3) → (ix B₆ x (a , b) (k′ , k)) ≡ ((δc b k) ⊗ (Hm₆ x k′ a))
read₆ x a b k′ k = trans (SL-eval (B₆ x) a b k′ k) (⊗-comm (Hm₆ x k′ a) (δc b k))

-- 选中的 6 行 (a, b): (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)
row₆ : Fin 6 → Fin 3 × Fin 3
row₆ fzero = ((fsuc fzero) , fzero)
row₆ (fsuc fzero) = ((fsuc fzero) , (fsuc fzero))
row₆ (fsuc (fsuc fzero)) = ((fsuc fzero) , (fsuc (fsuc fzero)))
row₆ (fsuc (fsuc (fsuc fzero))) = ((fsuc (fsuc fzero)) , fzero)
row₆ (fsuc (fsuc (fsuc (fsuc fzero)))) = ((fsuc (fsuc fzero)) , (fsuc fzero))
row₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = ((fsuc (fsuc fzero)) , (fsuc (fsuc fzero)))

-- 选中的 6 列 (x, k′, k): (0, 1, 0), (0, 1, 1), (0, 1, 2), (1, 2, 0), (1, 2, 1), (1, 2, 2)
col₆ : Fin 6 → Fin 2 × Fin 3 × Fin 3
col₆ fzero = (fzero , (fsuc fzero) , fzero)
col₆ (fsuc fzero) = (fzero , (fsuc fzero) , (fsuc fzero))
col₆ (fsuc (fsuc fzero)) = (fzero , (fsuc fzero) , (fsuc (fsuc fzero)))
col₆ (fsuc (fsuc (fsuc fzero))) = ((fsuc fzero) , (fsuc (fsuc fzero)) , fzero)
col₆ (fsuc (fsuc (fsuc (fsuc fzero)))) = ((fsuc fzero) , (fsuc (fsuc fzero)) , (fsuc fzero))
col₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = ((fsuc fzero) , (fsuc (fsuc fzero)) , (fsuc (fsuc fzero)))

-- 子矩阵 G j q = [b_j = k_q]·B[x_q](k′_q, a_j) 的右逆: G·C = I（闭项, 由内核归约核对）
C₆ : Fin 6 → Fin 6 → Trit
C₆ fzero fzero = T₀
C₆ fzero (fsuc fzero) = T₀
C₆ fzero (fsuc (fsuc fzero)) = T₀
C₆ fzero (fsuc (fsuc (fsuc fzero))) = T₁
C₆ fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₆ fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₆ (fsuc fzero) fzero = T₀
C₆ (fsuc fzero) (fsuc fzero) = T₀
C₆ (fsuc fzero) (fsuc (fsuc fzero)) = T₀
C₆ (fsuc fzero) (fsuc (fsuc (fsuc fzero))) = T₀
C₆ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₁
C₆ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₆ (fsuc (fsuc fzero)) fzero = T₀
C₆ (fsuc (fsuc fzero)) (fsuc fzero) = T₀
C₆ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = T₀
C₆ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) = T₀
C₆ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₆ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₁
C₆ (fsuc (fsuc (fsuc fzero))) fzero = T₁
C₆ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = T₀
C₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = T₀
C₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) = T₀
C₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₆ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = T₀
C₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = T₁
C₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) = T₀
C₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) = T₀
C₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = T₀
C₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = T₀
C₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) = T₁
C₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀

cert₆ : ∀ (j j′ : Fin 6) →
  sumFin (λ q → ((δc (proj₂ (row₆ j)) (proj₂ (proj₂ (col₆ q)))) ⊗ (Hm₆ (proj₁ (col₆ q)) (proj₁ (proj₂ (col₆ q))) (proj₁ (row₆ j)))) ⊗ (C₆ q j′)) ≡ (δc j′ j)
cert₆ fzero fzero = refl
cert₆ fzero (fsuc fzero) = refl
cert₆ fzero (fsuc (fsuc fzero)) = refl
cert₆ fzero (fsuc (fsuc (fsuc fzero))) = refl
cert₆ fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₆ fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₆ (fsuc fzero) fzero = refl
cert₆ (fsuc fzero) (fsuc fzero) = refl
cert₆ (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₆ (fsuc fzero) (fsuc (fsuc (fsuc fzero))) = refl
cert₆ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₆ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₆ (fsuc (fsuc fzero)) fzero = refl
cert₆ (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₆ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₆ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) = refl
cert₆ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₆ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₆ (fsuc (fsuc (fsuc fzero))) fzero = refl
cert₆ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = refl
cert₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = refl
cert₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) = refl
cert₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₆ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = refl
cert₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = refl
cert₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) = refl
cert₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) = refl
cert₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = refl
cert₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = refl
cert₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) = refl
cert₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl

module SM₆ = SubMatrix 2 6 (ix B₆) Hm₆ read₆ row₆ col₆ C₆ cert₆

-- ★★ 平面上的张量至少 6 项
V₆-bound : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₆) r → 6 ≤ r
V₆-bound r ρ = SM₆.bound (rank-ix B₆ ρ)

-- 轨道 7: V = span{000002100, 000000010}（7 条约束的零空间）, 基矩阵的秩 [2, 1], 界 9
--   三个循环展平秩 (x|yz, y|xz, z|xy) = [2, 9, 6]: 沿 y 的展平秩 9 = 界
B₇ : Fin 2 → Mat₃
B₇ fzero i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₇ (fsuc fzero) i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))

Hm₇ : Fin 2 → Fin 3 → Fin 3 → Trit
Hm₇ x k′ a = B₇ x k′ a

read₇ : ∀ (x : Fin 2) (a b k′ k : Fin 3) → (ix B₇ x (a , b) (k′ , k)) ≡ ((δc b k) ⊗ (Hm₇ x k′ a))
read₇ x a b k′ k = trans (SL-eval (B₇ x) a b k′ k) (⊗-comm (Hm₇ x k′ a) (δc b k))

-- 选中的 9 行 (a, b): (0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)
row₇ : Fin 9 → Fin 3 × Fin 3
row₇ fzero = (fzero , fzero)
row₇ (fsuc fzero) = (fzero , (fsuc fzero))
row₇ (fsuc (fsuc fzero)) = (fzero , (fsuc (fsuc fzero)))
row₇ (fsuc (fsuc (fsuc fzero))) = ((fsuc fzero) , fzero)
row₇ (fsuc (fsuc (fsuc (fsuc fzero)))) = ((fsuc fzero) , (fsuc fzero))
row₇ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = ((fsuc fzero) , (fsuc (fsuc fzero)))
row₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = ((fsuc (fsuc fzero)) , fzero)
row₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = ((fsuc (fsuc fzero)) , (fsuc fzero))
row₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = ((fsuc (fsuc fzero)) , (fsuc (fsuc fzero)))

-- 选中的 9 列 (x, k′, k): (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 2, 0), (0, 2, 1), (0, 2, 2), (1, 2, 0), (1, 2, 1), (1, 2, 2)
col₇ : Fin 9 → Fin 2 × Fin 3 × Fin 3
col₇ fzero = (fzero , (fsuc fzero) , fzero)
col₇ (fsuc fzero) = (fzero , (fsuc fzero) , (fsuc fzero))
col₇ (fsuc (fsuc fzero)) = (fzero , (fsuc fzero) , (fsuc (fsuc fzero)))
col₇ (fsuc (fsuc (fsuc fzero))) = (fzero , (fsuc (fsuc fzero)) , fzero)
col₇ (fsuc (fsuc (fsuc (fsuc fzero)))) = (fzero , (fsuc (fsuc fzero)) , (fsuc fzero))
col₇ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = (fzero , (fsuc (fsuc fzero)) , (fsuc (fsuc fzero)))
col₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = ((fsuc fzero) , (fsuc (fsuc fzero)) , fzero)
col₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = ((fsuc fzero) , (fsuc (fsuc fzero)) , (fsuc fzero))
col₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = ((fsuc fzero) , (fsuc (fsuc fzero)) , (fsuc (fsuc fzero)))

-- 子矩阵 G j q = [b_j = k_q]·B[x_q](k′_q, a_j) 的右逆: G·C = I（闭项, 由内核归约核对）
C₇ : Fin 9 → Fin 9 → Trit
C₇ fzero fzero = T₀
C₇ fzero (fsuc fzero) = T₀
C₇ fzero (fsuc (fsuc fzero)) = T₀
C₇ fzero (fsuc (fsuc (fsuc fzero))) = T₀
C₇ fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₇ fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₇ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₂
C₇ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₇ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₇ (fsuc fzero) fzero = T₀
C₇ (fsuc fzero) (fsuc fzero) = T₀
C₇ (fsuc fzero) (fsuc (fsuc fzero)) = T₀
C₇ (fsuc fzero) (fsuc (fsuc (fsuc fzero))) = T₀
C₇ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₇ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₇ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₇ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₂
C₇ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₇ (fsuc (fsuc fzero)) fzero = T₀
C₇ (fsuc (fsuc fzero)) (fsuc fzero) = T₀
C₇ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = T₀
C₇ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) = T₀
C₇ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₇ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₇ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₇ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₇ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₂
C₇ (fsuc (fsuc (fsuc fzero))) fzero = T₁
C₇ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = T₀
C₇ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = T₀
C₇ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) = T₀
C₇ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₇ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₇ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₇ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₇ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = T₀
C₇ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = T₁
C₇ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = T₀
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) = T₁
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero = T₀
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) = T₁
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero = T₀
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₁
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero = T₀
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₁
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀

cert₇ : ∀ (j j′ : Fin 9) →
  sumFin (λ q → ((δc (proj₂ (row₇ j)) (proj₂ (proj₂ (col₇ q)))) ⊗ (Hm₇ (proj₁ (col₇ q)) (proj₁ (proj₂ (col₇ q))) (proj₁ (row₇ j)))) ⊗ (C₇ q j′)) ≡ (δc j′ j)
cert₇ fzero fzero = refl
cert₇ fzero (fsuc fzero) = refl
cert₇ fzero (fsuc (fsuc fzero)) = refl
cert₇ fzero (fsuc (fsuc (fsuc fzero))) = refl
cert₇ fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₇ fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₇ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₇ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₇ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₇ (fsuc fzero) fzero = refl
cert₇ (fsuc fzero) (fsuc fzero) = refl
cert₇ (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₇ (fsuc fzero) (fsuc (fsuc (fsuc fzero))) = refl
cert₇ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₇ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₇ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₇ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₇ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₇ (fsuc (fsuc fzero)) fzero = refl
cert₇ (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₇ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₇ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) = refl
cert₇ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₇ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₇ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₇ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₇ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₇ (fsuc (fsuc (fsuc fzero))) fzero = refl
cert₇ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = refl
cert₇ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = refl
cert₇ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) = refl
cert₇ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₇ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₇ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₇ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₇ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = refl
cert₇ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₇ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl

module SM₇ = SubMatrix 2 9 (ix B₇) Hm₇ read₇ row₇ col₇ C₇ cert₇

-- ★★ 平面上的张量至少 9 项
V₇-bound : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₇) r → 9 ≤ r
V₇-bound r ρ = SM₇.bound (rank-ix B₇ ρ)

-- 轨道 9: V = span{000020100, 000002010}（7 条约束的零空间）, 基矩阵的秩 [2, 2], 界 9
--   三个循环展平秩 (x|yz, y|xz, z|xy) = [2, 9, 6]: 沿 y 的展平秩 9 = 界
B₉ : Fin 2 → Mat₃
B₉ fzero i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₉ (fsuc fzero) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))

Hm₉ : Fin 2 → Fin 3 → Fin 3 → Trit
Hm₉ x k′ a = B₉ x k′ a

read₉ : ∀ (x : Fin 2) (a b k′ k : Fin 3) → (ix B₉ x (a , b) (k′ , k)) ≡ ((δc b k) ⊗ (Hm₉ x k′ a))
read₉ x a b k′ k = trans (SL-eval (B₉ x) a b k′ k) (⊗-comm (Hm₉ x k′ a) (δc b k))

-- 选中的 9 行 (a, b): (0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)
row₉ : Fin 9 → Fin 3 × Fin 3
row₉ fzero = (fzero , fzero)
row₉ (fsuc fzero) = (fzero , (fsuc fzero))
row₉ (fsuc (fsuc fzero)) = (fzero , (fsuc (fsuc fzero)))
row₉ (fsuc (fsuc (fsuc fzero))) = ((fsuc fzero) , fzero)
row₉ (fsuc (fsuc (fsuc (fsuc fzero)))) = ((fsuc fzero) , (fsuc fzero))
row₉ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = ((fsuc fzero) , (fsuc (fsuc fzero)))
row₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = ((fsuc (fsuc fzero)) , fzero)
row₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = ((fsuc (fsuc fzero)) , (fsuc fzero))
row₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = ((fsuc (fsuc fzero)) , (fsuc (fsuc fzero)))

-- 选中的 9 列 (x, k′, k): (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 2, 0), (0, 2, 1), (0, 2, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2)
col₉ : Fin 9 → Fin 2 × Fin 3 × Fin 3
col₉ fzero = (fzero , (fsuc fzero) , fzero)
col₉ (fsuc fzero) = (fzero , (fsuc fzero) , (fsuc fzero))
col₉ (fsuc (fsuc fzero)) = (fzero , (fsuc fzero) , (fsuc (fsuc fzero)))
col₉ (fsuc (fsuc (fsuc fzero))) = (fzero , (fsuc (fsuc fzero)) , fzero)
col₉ (fsuc (fsuc (fsuc (fsuc fzero)))) = (fzero , (fsuc (fsuc fzero)) , (fsuc fzero))
col₉ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = (fzero , (fsuc (fsuc fzero)) , (fsuc (fsuc fzero)))
col₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = ((fsuc fzero) , (fsuc fzero) , fzero)
col₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = ((fsuc fzero) , (fsuc fzero) , (fsuc fzero))
col₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc fzero)))

-- 子矩阵 G j q = [b_j = k_q]·B[x_q](k′_q, a_j) 的右逆: G·C = I（闭项, 由内核归约核对）
C₉ : Fin 9 → Fin 9 → Trit
C₉ fzero fzero = T₀
C₉ fzero (fsuc fzero) = T₀
C₉ fzero (fsuc (fsuc fzero)) = T₀
C₉ fzero (fsuc (fsuc (fsuc fzero))) = T₂
C₉ fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₉ fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₉ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₉ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₉ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₉ (fsuc fzero) fzero = T₀
C₉ (fsuc fzero) (fsuc fzero) = T₀
C₉ (fsuc fzero) (fsuc (fsuc fzero)) = T₀
C₉ (fsuc fzero) (fsuc (fsuc (fsuc fzero))) = T₀
C₉ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₂
C₉ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₉ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₉ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₉ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₉ (fsuc (fsuc fzero)) fzero = T₀
C₉ (fsuc (fsuc fzero)) (fsuc fzero) = T₀
C₉ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = T₀
C₉ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) = T₀
C₉ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₉ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₂
C₉ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₉ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₉ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₉ (fsuc (fsuc (fsuc fzero))) fzero = T₁
C₉ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = T₀
C₉ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = T₀
C₉ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) = T₀
C₉ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₉ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₉ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₉ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₉ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = T₀
C₉ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = T₁
C₉ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = T₀
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) = T₁
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero = T₀
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₂
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero = T₀
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₂
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero = T₀
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₂

cert₉ : ∀ (j j′ : Fin 9) →
  sumFin (λ q → ((δc (proj₂ (row₉ j)) (proj₂ (proj₂ (col₉ q)))) ⊗ (Hm₉ (proj₁ (col₉ q)) (proj₁ (proj₂ (col₉ q))) (proj₁ (row₉ j)))) ⊗ (C₉ q j′)) ≡ (δc j′ j)
cert₉ fzero fzero = refl
cert₉ fzero (fsuc fzero) = refl
cert₉ fzero (fsuc (fsuc fzero)) = refl
cert₉ fzero (fsuc (fsuc (fsuc fzero))) = refl
cert₉ fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₉ fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₉ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₉ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₉ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₉ (fsuc fzero) fzero = refl
cert₉ (fsuc fzero) (fsuc fzero) = refl
cert₉ (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₉ (fsuc fzero) (fsuc (fsuc (fsuc fzero))) = refl
cert₉ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₉ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₉ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₉ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₉ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₉ (fsuc (fsuc fzero)) fzero = refl
cert₉ (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₉ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₉ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) = refl
cert₉ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₉ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₉ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₉ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₉ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₉ (fsuc (fsuc (fsuc fzero))) fzero = refl
cert₉ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = refl
cert₉ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = refl
cert₉ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) = refl
cert₉ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₉ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₉ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₉ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₉ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = refl
cert₉ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₉ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl

module SM₉ = SubMatrix 2 9 (ix B₉) Hm₉ read₉ row₉ col₉ C₉ cert₉

-- ★★ 平面上的张量至少 9 项
V₉-bound : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₉) r → 9 ≤ r
V₉-bound r ρ = SM₉.bound (rank-ix B₉ ρ)

-- 轨道 10: V = span{002000100, 000002010}（7 条约束的零空间）, 基矩阵的秩 [2, 2], 界 9
--   三个循环展平秩 (x|yz, y|xz, z|xy) = [2, 9, 9]: 沿 y 的展平秩 9 = 界
B₁₀ : Fin 2 → Mat₃
B₁₀ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₁₀ (fsuc fzero) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))

Hm₁₀ : Fin 2 → Fin 3 → Fin 3 → Trit
Hm₁₀ x k′ a = B₁₀ x k′ a

read₁₀ : ∀ (x : Fin 2) (a b k′ k : Fin 3) → (ix B₁₀ x (a , b) (k′ , k)) ≡ ((δc b k) ⊗ (Hm₁₀ x k′ a))
read₁₀ x a b k′ k = trans (SL-eval (B₁₀ x) a b k′ k) (⊗-comm (Hm₁₀ x k′ a) (δc b k))

-- 选中的 9 行 (a, b): (0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)
row₁₀ : Fin 9 → Fin 3 × Fin 3
row₁₀ fzero = (fzero , fzero)
row₁₀ (fsuc fzero) = (fzero , (fsuc fzero))
row₁₀ (fsuc (fsuc fzero)) = (fzero , (fsuc (fsuc fzero)))
row₁₀ (fsuc (fsuc (fsuc fzero))) = ((fsuc fzero) , fzero)
row₁₀ (fsuc (fsuc (fsuc (fsuc fzero)))) = ((fsuc fzero) , (fsuc fzero))
row₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = ((fsuc fzero) , (fsuc (fsuc fzero)))
row₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = ((fsuc (fsuc fzero)) , fzero)
row₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = ((fsuc (fsuc fzero)) , (fsuc fzero))
row₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = ((fsuc (fsuc fzero)) , (fsuc (fsuc fzero)))

-- 选中的 9 列 (x, k′, k): (0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 2, 0), (0, 2, 1), (0, 2, 2), (1, 2, 0), (1, 2, 1), (1, 2, 2)
col₁₀ : Fin 9 → Fin 2 × Fin 3 × Fin 3
col₁₀ fzero = (fzero , fzero , fzero)
col₁₀ (fsuc fzero) = (fzero , fzero , (fsuc fzero))
col₁₀ (fsuc (fsuc fzero)) = (fzero , fzero , (fsuc (fsuc fzero)))
col₁₀ (fsuc (fsuc (fsuc fzero))) = (fzero , (fsuc (fsuc fzero)) , fzero)
col₁₀ (fsuc (fsuc (fsuc (fsuc fzero)))) = (fzero , (fsuc (fsuc fzero)) , (fsuc fzero))
col₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = (fzero , (fsuc (fsuc fzero)) , (fsuc (fsuc fzero)))
col₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = ((fsuc fzero) , (fsuc (fsuc fzero)) , fzero)
col₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = ((fsuc fzero) , (fsuc (fsuc fzero)) , (fsuc fzero))
col₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = ((fsuc fzero) , (fsuc (fsuc fzero)) , (fsuc (fsuc fzero)))

-- 子矩阵 G j q = [b_j = k_q]·B[x_q](k′_q, a_j) 的右逆: G·C = I（闭项, 由内核归约核对）
C₁₀ : Fin 9 → Fin 9 → Trit
C₁₀ fzero fzero = T₀
C₁₀ fzero (fsuc fzero) = T₀
C₁₀ fzero (fsuc (fsuc fzero)) = T₀
C₁₀ fzero (fsuc (fsuc (fsuc fzero))) = T₀
C₁₀ fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₁₀ fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₁₀ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₂
C₁₀ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₁₀ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₁₀ (fsuc fzero) fzero = T₀
C₁₀ (fsuc fzero) (fsuc fzero) = T₀
C₁₀ (fsuc fzero) (fsuc (fsuc fzero)) = T₀
C₁₀ (fsuc fzero) (fsuc (fsuc (fsuc fzero))) = T₀
C₁₀ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₁₀ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₁₀ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₁₀ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₂
C₁₀ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₁₀ (fsuc (fsuc fzero)) fzero = T₀
C₁₀ (fsuc (fsuc fzero)) (fsuc fzero) = T₀
C₁₀ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = T₀
C₁₀ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) = T₀
C₁₀ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₁₀ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₁₀ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₁₀ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₁₀ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₂
C₁₀ (fsuc (fsuc (fsuc fzero))) fzero = T₁
C₁₀ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = T₀
C₁₀ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = T₀
C₁₀ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) = T₀
C₁₀ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₁₀ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₁₀ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₁₀ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₁₀ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = T₁
C₁₀ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) = T₁
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) = T₁
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₁
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₁
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀

cert₁₀ : ∀ (j j′ : Fin 9) →
  sumFin (λ q → ((δc (proj₂ (row₁₀ j)) (proj₂ (proj₂ (col₁₀ q)))) ⊗ (Hm₁₀ (proj₁ (col₁₀ q)) (proj₁ (proj₂ (col₁₀ q))) (proj₁ (row₁₀ j)))) ⊗ (C₁₀ q j′)) ≡ (δc j′ j)
cert₁₀ fzero fzero = refl
cert₁₀ fzero (fsuc fzero) = refl
cert₁₀ fzero (fsuc (fsuc fzero)) = refl
cert₁₀ fzero (fsuc (fsuc (fsuc fzero))) = refl
cert₁₀ fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₀ fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₀ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₀ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₀ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₁₀ (fsuc fzero) fzero = refl
cert₁₀ (fsuc fzero) (fsuc fzero) = refl
cert₁₀ (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₁₀ (fsuc fzero) (fsuc (fsuc (fsuc fzero))) = refl
cert₁₀ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₀ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₀ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₀ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₀ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₁₀ (fsuc (fsuc fzero)) fzero = refl
cert₁₀ (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₁₀ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₁₀ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) = refl
cert₁₀ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₀ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₀ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₀ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₀ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₁₀ (fsuc (fsuc (fsuc fzero))) fzero = refl
cert₁₀ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = refl
cert₁₀ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = refl
cert₁₀ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) = refl
cert₁₀ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₀ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₀ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₀ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₀ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₀ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl

module SM₁₀ = SubMatrix 2 9 (ix B₁₀) Hm₁₀ read₁₀ row₁₀ col₁₀ C₁₀ cert₁₀

-- ★★ 平面上的张量至少 9 项
V₁₀-bound : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₀) r → 9 ≤ r
V₁₀-bound r ρ = SM₁₀.bound (rank-ix B₁₀ ρ)

-- 轨道 12: V = span{002010000, 000000100}（7 条约束的零空间）, 基矩阵的秩 [2, 1], 界 9
--   三个循环展平秩 (x|yz, y|xz, z|xy) = [2, 9, 9]: 沿 y 的展平秩 9 = 界
B₁₂ : Fin 2 → Mat₃
B₁₂ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))))
B₁₂ (fsuc fzero) i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))

Hm₁₂ : Fin 2 → Fin 3 → Fin 3 → Trit
Hm₁₂ x k′ a = B₁₂ x k′ a

read₁₂ : ∀ (x : Fin 2) (a b k′ k : Fin 3) → (ix B₁₂ x (a , b) (k′ , k)) ≡ ((δc b k) ⊗ (Hm₁₂ x k′ a))
read₁₂ x a b k′ k = trans (SL-eval (B₁₂ x) a b k′ k) (⊗-comm (Hm₁₂ x k′ a) (δc b k))

-- 选中的 9 行 (a, b): (0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)
row₁₂ : Fin 9 → Fin 3 × Fin 3
row₁₂ fzero = (fzero , fzero)
row₁₂ (fsuc fzero) = (fzero , (fsuc fzero))
row₁₂ (fsuc (fsuc fzero)) = (fzero , (fsuc (fsuc fzero)))
row₁₂ (fsuc (fsuc (fsuc fzero))) = ((fsuc fzero) , fzero)
row₁₂ (fsuc (fsuc (fsuc (fsuc fzero)))) = ((fsuc fzero) , (fsuc fzero))
row₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = ((fsuc fzero) , (fsuc (fsuc fzero)))
row₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = ((fsuc (fsuc fzero)) , fzero)
row₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = ((fsuc (fsuc fzero)) , (fsuc fzero))
row₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = ((fsuc (fsuc fzero)) , (fsuc (fsuc fzero)))

-- 选中的 9 列 (x, k′, k): (0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 1, 1), (0, 1, 2), (1, 2, 0), (1, 2, 1), (1, 2, 2)
col₁₂ : Fin 9 → Fin 2 × Fin 3 × Fin 3
col₁₂ fzero = (fzero , fzero , fzero)
col₁₂ (fsuc fzero) = (fzero , fzero , (fsuc fzero))
col₁₂ (fsuc (fsuc fzero)) = (fzero , fzero , (fsuc (fsuc fzero)))
col₁₂ (fsuc (fsuc (fsuc fzero))) = (fzero , (fsuc fzero) , fzero)
col₁₂ (fsuc (fsuc (fsuc (fsuc fzero)))) = (fzero , (fsuc fzero) , (fsuc fzero))
col₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = (fzero , (fsuc fzero) , (fsuc (fsuc fzero)))
col₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = ((fsuc fzero) , (fsuc (fsuc fzero)) , fzero)
col₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = ((fsuc fzero) , (fsuc (fsuc fzero)) , (fsuc fzero))
col₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = ((fsuc fzero) , (fsuc (fsuc fzero)) , (fsuc (fsuc fzero)))

-- 子矩阵 G j q = [b_j = k_q]·B[x_q](k′_q, a_j) 的右逆: G·C = I（闭项, 由内核归约核对）
C₁₂ : Fin 9 → Fin 9 → Trit
C₁₂ fzero fzero = T₀
C₁₂ fzero (fsuc fzero) = T₀
C₁₂ fzero (fsuc (fsuc fzero)) = T₀
C₁₂ fzero (fsuc (fsuc (fsuc fzero))) = T₀
C₁₂ fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₁₂ fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₁₂ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₂
C₁₂ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₁₂ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₁₂ (fsuc fzero) fzero = T₀
C₁₂ (fsuc fzero) (fsuc fzero) = T₀
C₁₂ (fsuc fzero) (fsuc (fsuc fzero)) = T₀
C₁₂ (fsuc fzero) (fsuc (fsuc (fsuc fzero))) = T₀
C₁₂ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₁₂ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₁₂ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₁₂ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₂
C₁₂ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₁₂ (fsuc (fsuc fzero)) fzero = T₀
C₁₂ (fsuc (fsuc fzero)) (fsuc fzero) = T₀
C₁₂ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = T₀
C₁₂ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) = T₀
C₁₂ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₁₂ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₁₂ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₁₂ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₁₂ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₂
C₁₂ (fsuc (fsuc (fsuc fzero))) fzero = T₀
C₁₂ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = T₀
C₁₂ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = T₀
C₁₂ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) = T₁
C₁₂ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₁₂ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₁₂ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₁₂ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₁₂ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₁
C₁₂ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₁
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero = T₁
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) = T₁
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) = T₁
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀

cert₁₂ : ∀ (j j′ : Fin 9) →
  sumFin (λ q → ((δc (proj₂ (row₁₂ j)) (proj₂ (proj₂ (col₁₂ q)))) ⊗ (Hm₁₂ (proj₁ (col₁₂ q)) (proj₁ (proj₂ (col₁₂ q))) (proj₁ (row₁₂ j)))) ⊗ (C₁₂ q j′)) ≡ (δc j′ j)
cert₁₂ fzero fzero = refl
cert₁₂ fzero (fsuc fzero) = refl
cert₁₂ fzero (fsuc (fsuc fzero)) = refl
cert₁₂ fzero (fsuc (fsuc (fsuc fzero))) = refl
cert₁₂ fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₂ fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₂ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₂ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₂ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₁₂ (fsuc fzero) fzero = refl
cert₁₂ (fsuc fzero) (fsuc fzero) = refl
cert₁₂ (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₁₂ (fsuc fzero) (fsuc (fsuc (fsuc fzero))) = refl
cert₁₂ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₂ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₂ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₂ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₂ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₁₂ (fsuc (fsuc fzero)) fzero = refl
cert₁₂ (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₁₂ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₁₂ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) = refl
cert₁₂ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₂ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₂ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₂ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₂ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₁₂ (fsuc (fsuc (fsuc fzero))) fzero = refl
cert₁₂ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = refl
cert₁₂ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = refl
cert₁₂ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) = refl
cert₁₂ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₂ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₂ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₂ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₂ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl

module SM₁₂ = SubMatrix 2 9 (ix B₁₂) Hm₁₂ read₁₂ row₁₂ col₁₂ C₁₂ cert₁₂

-- ★★ 平面上的张量至少 9 项
V₁₂-bound : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₂) r → 9 ≤ r
V₁₂-bound r ρ = SM₁₂.bound (rank-ix B₁₂ ρ)

-- 轨道 15: V = span{002010000, 002000100}（7 条约束的零空间）, 基矩阵的秩 [2, 2], 界 9
--   三个循环展平秩 (x|yz, y|xz, z|xy) = [2, 9, 9]: 沿 y 的展平秩 9 = 界
B₁₅ : Fin 2 → Mat₃
B₁₅ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))))
B₁₅ (fsuc fzero) i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))

Hm₁₅ : Fin 2 → Fin 3 → Fin 3 → Trit
Hm₁₅ x k′ a = B₁₅ x k′ a

read₁₅ : ∀ (x : Fin 2) (a b k′ k : Fin 3) → (ix B₁₅ x (a , b) (k′ , k)) ≡ ((δc b k) ⊗ (Hm₁₅ x k′ a))
read₁₅ x a b k′ k = trans (SL-eval (B₁₅ x) a b k′ k) (⊗-comm (Hm₁₅ x k′ a) (δc b k))

-- 选中的 9 行 (a, b): (0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)
row₁₅ : Fin 9 → Fin 3 × Fin 3
row₁₅ fzero = (fzero , fzero)
row₁₅ (fsuc fzero) = (fzero , (fsuc fzero))
row₁₅ (fsuc (fsuc fzero)) = (fzero , (fsuc (fsuc fzero)))
row₁₅ (fsuc (fsuc (fsuc fzero))) = ((fsuc fzero) , fzero)
row₁₅ (fsuc (fsuc (fsuc (fsuc fzero)))) = ((fsuc fzero) , (fsuc fzero))
row₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = ((fsuc fzero) , (fsuc (fsuc fzero)))
row₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = ((fsuc (fsuc fzero)) , fzero)
row₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = ((fsuc (fsuc fzero)) , (fsuc fzero))
row₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = ((fsuc (fsuc fzero)) , (fsuc (fsuc fzero)))

-- 选中的 9 列 (x, k′, k): (0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 1, 1), (0, 1, 2), (1, 2, 0), (1, 2, 1), (1, 2, 2)
col₁₅ : Fin 9 → Fin 2 × Fin 3 × Fin 3
col₁₅ fzero = (fzero , fzero , fzero)
col₁₅ (fsuc fzero) = (fzero , fzero , (fsuc fzero))
col₁₅ (fsuc (fsuc fzero)) = (fzero , fzero , (fsuc (fsuc fzero)))
col₁₅ (fsuc (fsuc (fsuc fzero))) = (fzero , (fsuc fzero) , fzero)
col₁₅ (fsuc (fsuc (fsuc (fsuc fzero)))) = (fzero , (fsuc fzero) , (fsuc fzero))
col₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = (fzero , (fsuc fzero) , (fsuc (fsuc fzero)))
col₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = ((fsuc fzero) , (fsuc (fsuc fzero)) , fzero)
col₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = ((fsuc fzero) , (fsuc (fsuc fzero)) , (fsuc fzero))
col₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = ((fsuc fzero) , (fsuc (fsuc fzero)) , (fsuc (fsuc fzero)))

-- 子矩阵 G j q = [b_j = k_q]·B[x_q](k′_q, a_j) 的右逆: G·C = I（闭项, 由内核归约核对）
C₁₅ : Fin 9 → Fin 9 → Trit
C₁₅ fzero fzero = T₀
C₁₅ fzero (fsuc fzero) = T₀
C₁₅ fzero (fsuc (fsuc fzero)) = T₀
C₁₅ fzero (fsuc (fsuc (fsuc fzero))) = T₀
C₁₅ fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₁₅ fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₁₅ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₂
C₁₅ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₁₅ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₁₅ (fsuc fzero) fzero = T₀
C₁₅ (fsuc fzero) (fsuc fzero) = T₀
C₁₅ (fsuc fzero) (fsuc (fsuc fzero)) = T₀
C₁₅ (fsuc fzero) (fsuc (fsuc (fsuc fzero))) = T₀
C₁₅ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₁₅ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₁₅ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₁₅ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₂
C₁₅ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₁₅ (fsuc (fsuc fzero)) fzero = T₀
C₁₅ (fsuc (fsuc fzero)) (fsuc fzero) = T₀
C₁₅ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = T₀
C₁₅ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) = T₀
C₁₅ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₁₅ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₁₅ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₁₅ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₁₅ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₂
C₁₅ (fsuc (fsuc (fsuc fzero))) fzero = T₀
C₁₅ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = T₀
C₁₅ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = T₀
C₁₅ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) = T₁
C₁₅ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₁₅ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₁₅ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₁₅ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₁₅ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₁
C₁₅ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₁
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero = T₁
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) = T₁
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) = T₁
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀

cert₁₅ : ∀ (j j′ : Fin 9) →
  sumFin (λ q → ((δc (proj₂ (row₁₅ j)) (proj₂ (proj₂ (col₁₅ q)))) ⊗ (Hm₁₅ (proj₁ (col₁₅ q)) (proj₁ (proj₂ (col₁₅ q))) (proj₁ (row₁₅ j)))) ⊗ (C₁₅ q j′)) ≡ (δc j′ j)
cert₁₅ fzero fzero = refl
cert₁₅ fzero (fsuc fzero) = refl
cert₁₅ fzero (fsuc (fsuc fzero)) = refl
cert₁₅ fzero (fsuc (fsuc (fsuc fzero))) = refl
cert₁₅ fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₅ fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₅ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₅ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₅ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₁₅ (fsuc fzero) fzero = refl
cert₁₅ (fsuc fzero) (fsuc fzero) = refl
cert₁₅ (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₁₅ (fsuc fzero) (fsuc (fsuc (fsuc fzero))) = refl
cert₁₅ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₅ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₅ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₅ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₅ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₁₅ (fsuc (fsuc fzero)) fzero = refl
cert₁₅ (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₁₅ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₁₅ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) = refl
cert₁₅ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₅ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₅ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₅ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₅ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₁₅ (fsuc (fsuc (fsuc fzero))) fzero = refl
cert₁₅ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = refl
cert₁₅ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = refl
cert₁₅ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) = refl
cert₁₅ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₅ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₅ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₅ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₅ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl

module SM₁₅ = SubMatrix 2 9 (ix B₁₅) Hm₁₅ read₁₅ row₁₅ col₁₅ C₁₅ cert₁₅

-- ★★ 平面上的张量至少 9 项
V₁₅-bound : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₅) r → 9 ≤ r
V₁₅-bound r ρ = SM₁₅.bound (rank-ix B₁₅ ρ)

