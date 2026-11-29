{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3FlatGF3
-- M57: 证书里 d = 3 的 4 条 flatten 条目进内核（2026-11-29 登记; 立项书 F-T8b 第二步）。
--
-- 数学背景
--   证书的 flatten 类里 d = 3 的有四条: 轨道 18 / 21 / 26 / 42, 界都是 9。V 是 6 条约束的零空间（3 维）, 三个基矩阵都是秩 1。
--   证书的界就是循环展平秩, 而且沿第二变元 Y 的展平秩已经等于 9（三个循环展平秩见各条的注释; 其余两个循环位都低于 9）,
--   所以与 M53 的平面一样用 M52 的 ★ module SubMatrix, 只是 e = 3: 取 Y 的全部 9 行 (a, b) 与 9 列 (x, k′, k)（x 是基向量的编号）,
--   给出 9×9 子矩阵的右逆 C（闭项, 由内核归约核对）。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   四条各自: B、Hm、read、row、col、C、cert、module SM、★★ V-bound（至少 9 项）。
--
-- 诚实边界
--   · 都是下界, 不是真实秩; 不改进全空间的内核下界（仍是 11, M37）。
--   · 行、列、右逆由生成器从约束行算出（/tmp 下的 gen_m57.py, 选法同 gen_m53）, 闭项的正确性由内核归约核对。
--
-- 复用（先查后写）: ★ module SubMatrix(TensorRankSubmatrixGF3, M52) / ix·rank-ix(TensorRankLeafGF3, M45) /
--   ⊗-comm(Base.Trit) / SL-eval(Matrix3HyperplaneGF3, M36) / TB·par(Matrix3SubspaceGF3, M38) / Mat₃(Matrix3DetGF3) /
--   RankLE(TensorRankIndexGF3, M22) / δc·sumFin-δ(GF3Dim) / sumFin(GF3LaplacianN) / Pos·Out(TensorRankGF3) / ≤-refl(stdlib)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3FlatGF3 where

open import Data.Nat using (ℕ; _≤_)
open import Data.Nat.Properties using (≤-refl)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; ⊗-comm)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc; sumFin-δ)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (SL-eval)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (TB)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankSubmatrixGF3


--------------------------------------------------------------------------------
-- §1 轨道 18
--------------------------------------------------------------------------------
-- 轨道 18: V = span{000000100, 000000010, 000000001}（6 条约束的零空间）, 基矩阵的秩 [1, 1, 1], 界 9
--   三个循环展平秩 (x|yz, y|xz, z|xy) = [3, 9, 3]: 沿 y 的展平秩 9 = 界
B₁₈ : Fin 3 → Mat₃
B₁₈ fzero i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))
B₁₈ (fsuc fzero) i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))
B₁₈ (fsuc (fsuc fzero)) i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero)))))

Hm₁₈ : Fin 3 → Fin 3 → Fin 3 → Trit
Hm₁₈ x k′ a = B₁₈ x k′ a

read₁₈ : ∀ (x : Fin 3) (a b k′ k : Fin 3) → (ix B₁₈ x (a , b) (k′ , k)) ≡ ((δc b k) ⊗ (Hm₁₈ x k′ a))
read₁₈ x a b k′ k = trans (SL-eval (B₁₈ x) a b k′ k) (⊗-comm (Hm₁₈ x k′ a) (δc b k))

-- 选中的 9 行 (a, b): (0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)
row₁₈ : Fin 9 → Fin 3 × Fin 3
row₁₈ fzero = (fzero , fzero)
row₁₈ (fsuc fzero) = (fzero , (fsuc fzero))
row₁₈ (fsuc (fsuc fzero)) = (fzero , (fsuc (fsuc fzero)))
row₁₈ (fsuc (fsuc (fsuc fzero))) = ((fsuc fzero) , fzero)
row₁₈ (fsuc (fsuc (fsuc (fsuc fzero)))) = ((fsuc fzero) , (fsuc fzero))
row₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = ((fsuc fzero) , (fsuc (fsuc fzero)))
row₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = ((fsuc (fsuc fzero)) , fzero)
row₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = ((fsuc (fsuc fzero)) , (fsuc fzero))
row₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = ((fsuc (fsuc fzero)) , (fsuc (fsuc fzero)))

-- 选中的 9 列 (x, k′, k): (0, 2, 0), (0, 2, 1), (0, 2, 2), (1, 2, 0), (1, 2, 1), (1, 2, 2), (2, 2, 0), (2, 2, 1), (2, 2, 2)
col₁₈ : Fin 9 → Fin 3 × Fin 3 × Fin 3
col₁₈ fzero = (fzero , (fsuc (fsuc fzero)) , fzero)
col₁₈ (fsuc fzero) = (fzero , (fsuc (fsuc fzero)) , (fsuc fzero))
col₁₈ (fsuc (fsuc fzero)) = (fzero , (fsuc (fsuc fzero)) , (fsuc (fsuc fzero)))
col₁₈ (fsuc (fsuc (fsuc fzero))) = ((fsuc fzero) , (fsuc (fsuc fzero)) , fzero)
col₁₈ (fsuc (fsuc (fsuc (fsuc fzero)))) = ((fsuc fzero) , (fsuc (fsuc fzero)) , (fsuc fzero))
col₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = ((fsuc fzero) , (fsuc (fsuc fzero)) , (fsuc (fsuc fzero)))
col₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = ((fsuc (fsuc fzero)) , (fsuc (fsuc fzero)) , fzero)
col₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = ((fsuc (fsuc fzero)) , (fsuc (fsuc fzero)) , (fsuc fzero))
col₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = ((fsuc (fsuc fzero)) , (fsuc (fsuc fzero)) , (fsuc (fsuc fzero)))

-- 子矩阵 G j q = [b_j = k_q]·B[x_q](k′_q, a_j) 的右逆: G·C = I（闭项, 由内核归约核对）
C₁₈ : Fin 9 → Fin 9 → Trit
C₁₈ fzero fzero = T₁
C₁₈ fzero (fsuc fzero) = T₀
C₁₈ fzero (fsuc (fsuc fzero)) = T₀
C₁₈ fzero (fsuc (fsuc (fsuc fzero))) = T₀
C₁₈ fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₁₈ fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₁₈ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₁₈ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₁₈ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₁₈ (fsuc fzero) fzero = T₀
C₁₈ (fsuc fzero) (fsuc fzero) = T₁
C₁₈ (fsuc fzero) (fsuc (fsuc fzero)) = T₀
C₁₈ (fsuc fzero) (fsuc (fsuc (fsuc fzero))) = T₀
C₁₈ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₁₈ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₁₈ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₁₈ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₁₈ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₁₈ (fsuc (fsuc fzero)) fzero = T₀
C₁₈ (fsuc (fsuc fzero)) (fsuc fzero) = T₀
C₁₈ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = T₁
C₁₈ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) = T₀
C₁₈ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₁₈ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₁₈ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₁₈ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₁₈ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₁₈ (fsuc (fsuc (fsuc fzero))) fzero = T₀
C₁₈ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = T₀
C₁₈ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = T₀
C₁₈ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) = T₁
C₁₈ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₁₈ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₁₈ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₁₈ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₁₈ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₁
C₁₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₁
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₁
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₁
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₁

cert₁₈ : ∀ (j j′ : Fin 9) →
  sumFin (λ q → ((δc (proj₂ (row₁₈ j)) (proj₂ (proj₂ (col₁₈ q)))) ⊗ (Hm₁₈ (proj₁ (col₁₈ q)) (proj₁ (proj₂ (col₁₈ q))) (proj₁ (row₁₈ j)))) ⊗ (C₁₈ q j′)) ≡ (δc j′ j)
cert₁₈ fzero fzero = refl
cert₁₈ fzero (fsuc fzero) = refl
cert₁₈ fzero (fsuc (fsuc fzero)) = refl
cert₁₈ fzero (fsuc (fsuc (fsuc fzero))) = refl
cert₁₈ fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₈ fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₈ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₈ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₈ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₁₈ (fsuc fzero) fzero = refl
cert₁₈ (fsuc fzero) (fsuc fzero) = refl
cert₁₈ (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₁₈ (fsuc fzero) (fsuc (fsuc (fsuc fzero))) = refl
cert₁₈ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₈ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₈ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₈ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₈ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₁₈ (fsuc (fsuc fzero)) fzero = refl
cert₁₈ (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₁₈ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₁₈ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) = refl
cert₁₈ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₈ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₈ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₈ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₈ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₁₈ (fsuc (fsuc (fsuc fzero))) fzero = refl
cert₁₈ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = refl
cert₁₈ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = refl
cert₁₈ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) = refl
cert₁₈ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₈ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₈ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₈ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₈ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₁₈ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl

module SM₁₈ = SubMatrix 3 9 (ix B₁₈) Hm₁₈ read₁₈ row₁₈ col₁₈ C₁₈ cert₁₈

-- ★★ 轨道 18 上的张量至少 9 项
V₁₈-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₁₈) r → 9 ≤ r
V₁₈-bound r ρ = SM₁₈.bound (rank-ix B₁₈ ρ)

--------------------------------------------------------------------------------
-- §2 轨道 21
--------------------------------------------------------------------------------
-- 轨道 21: V = span{000001000, 000000100, 000000010}（6 条约束的零空间）, 基矩阵的秩 [1, 1, 1], 界 9
--   三个循环展平秩 (x|yz, y|xz, z|xy) = [3, 9, 6]: 沿 y 的展平秩 9 = 界
B₂₁ : Fin 3 → Mat₃
B₂₁ fzero i j = (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))
B₂₁ (fsuc fzero) i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))
B₂₁ (fsuc (fsuc fzero)) i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))

Hm₂₁ : Fin 3 → Fin 3 → Fin 3 → Trit
Hm₂₁ x k′ a = B₂₁ x k′ a

read₂₁ : ∀ (x : Fin 3) (a b k′ k : Fin 3) → (ix B₂₁ x (a , b) (k′ , k)) ≡ ((δc b k) ⊗ (Hm₂₁ x k′ a))
read₂₁ x a b k′ k = trans (SL-eval (B₂₁ x) a b k′ k) (⊗-comm (Hm₂₁ x k′ a) (δc b k))

-- 选中的 9 行 (a, b): (0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)
row₂₁ : Fin 9 → Fin 3 × Fin 3
row₂₁ fzero = (fzero , fzero)
row₂₁ (fsuc fzero) = (fzero , (fsuc fzero))
row₂₁ (fsuc (fsuc fzero)) = (fzero , (fsuc (fsuc fzero)))
row₂₁ (fsuc (fsuc (fsuc fzero))) = ((fsuc fzero) , fzero)
row₂₁ (fsuc (fsuc (fsuc (fsuc fzero)))) = ((fsuc fzero) , (fsuc fzero))
row₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = ((fsuc fzero) , (fsuc (fsuc fzero)))
row₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = ((fsuc (fsuc fzero)) , fzero)
row₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = ((fsuc (fsuc fzero)) , (fsuc fzero))
row₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = ((fsuc (fsuc fzero)) , (fsuc (fsuc fzero)))

-- 选中的 9 列 (x, k′, k): (0, 1, 0), (0, 1, 1), (0, 1, 2), (1, 2, 0), (1, 2, 1), (1, 2, 2), (2, 2, 0), (2, 2, 1), (2, 2, 2)
col₂₁ : Fin 9 → Fin 3 × Fin 3 × Fin 3
col₂₁ fzero = (fzero , (fsuc fzero) , fzero)
col₂₁ (fsuc fzero) = (fzero , (fsuc fzero) , (fsuc fzero))
col₂₁ (fsuc (fsuc fzero)) = (fzero , (fsuc fzero) , (fsuc (fsuc fzero)))
col₂₁ (fsuc (fsuc (fsuc fzero))) = ((fsuc fzero) , (fsuc (fsuc fzero)) , fzero)
col₂₁ (fsuc (fsuc (fsuc (fsuc fzero)))) = ((fsuc fzero) , (fsuc (fsuc fzero)) , (fsuc fzero))
col₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = ((fsuc fzero) , (fsuc (fsuc fzero)) , (fsuc (fsuc fzero)))
col₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = ((fsuc (fsuc fzero)) , (fsuc (fsuc fzero)) , fzero)
col₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = ((fsuc (fsuc fzero)) , (fsuc (fsuc fzero)) , (fsuc fzero))
col₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = ((fsuc (fsuc fzero)) , (fsuc (fsuc fzero)) , (fsuc (fsuc fzero)))

-- 子矩阵 G j q = [b_j = k_q]·B[x_q](k′_q, a_j) 的右逆: G·C = I（闭项, 由内核归约核对）
C₂₁ : Fin 9 → Fin 9 → Trit
C₂₁ fzero fzero = T₀
C₂₁ fzero (fsuc fzero) = T₀
C₂₁ fzero (fsuc (fsuc fzero)) = T₀
C₂₁ fzero (fsuc (fsuc (fsuc fzero))) = T₀
C₂₁ fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₂₁ fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₂₁ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₁
C₂₁ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₂₁ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₂₁ (fsuc fzero) fzero = T₀
C₂₁ (fsuc fzero) (fsuc fzero) = T₀
C₂₁ (fsuc fzero) (fsuc (fsuc fzero)) = T₀
C₂₁ (fsuc fzero) (fsuc (fsuc (fsuc fzero))) = T₀
C₂₁ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₂₁ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₂₁ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₂₁ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₁
C₂₁ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₂₁ (fsuc (fsuc fzero)) fzero = T₀
C₂₁ (fsuc (fsuc fzero)) (fsuc fzero) = T₀
C₂₁ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = T₀
C₂₁ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) = T₀
C₂₁ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₂₁ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₂₁ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₂₁ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₂₁ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₁
C₂₁ (fsuc (fsuc (fsuc fzero))) fzero = T₁
C₂₁ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = T₀
C₂₁ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = T₀
C₂₁ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) = T₀
C₂₁ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₂₁ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₂₁ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₂₁ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₂₁ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = T₁
C₂₁ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) = T₁
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) = T₁
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₁
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₁
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀

cert₂₁ : ∀ (j j′ : Fin 9) →
  sumFin (λ q → ((δc (proj₂ (row₂₁ j)) (proj₂ (proj₂ (col₂₁ q)))) ⊗ (Hm₂₁ (proj₁ (col₂₁ q)) (proj₁ (proj₂ (col₂₁ q))) (proj₁ (row₂₁ j)))) ⊗ (C₂₁ q j′)) ≡ (δc j′ j)
cert₂₁ fzero fzero = refl
cert₂₁ fzero (fsuc fzero) = refl
cert₂₁ fzero (fsuc (fsuc fzero)) = refl
cert₂₁ fzero (fsuc (fsuc (fsuc fzero))) = refl
cert₂₁ fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₂₁ fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₂₁ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₂₁ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₂₁ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₂₁ (fsuc fzero) fzero = refl
cert₂₁ (fsuc fzero) (fsuc fzero) = refl
cert₂₁ (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₁ (fsuc fzero) (fsuc (fsuc (fsuc fzero))) = refl
cert₂₁ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₂₁ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₂₁ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₂₁ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₂₁ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₂₁ (fsuc (fsuc fzero)) fzero = refl
cert₂₁ (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₁ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₁ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) = refl
cert₂₁ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₂₁ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₂₁ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₂₁ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₂₁ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₂₁ (fsuc (fsuc (fsuc fzero))) fzero = refl
cert₂₁ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = refl
cert₂₁ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = refl
cert₂₁ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) = refl
cert₂₁ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₂₁ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₂₁ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₂₁ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₂₁ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₂₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl

module SM₂₁ = SubMatrix 3 9 (ix B₂₁) Hm₂₁ read₂₁ row₂₁ col₂₁ C₂₁ cert₂₁

-- ★★ 轨道 21 上的张量至少 9 项
V₂₁-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₂₁) r → 9 ≤ r
V₂₁-bound r ρ = SM₂₁.bound (rank-ix B₂₁ ρ)

--------------------------------------------------------------------------------
-- §3 轨道 26
--------------------------------------------------------------------------------
-- 轨道 26: V = span{000010000, 000000100, 000002001}（6 条约束的零空间）, 基矩阵的秩 [1, 1, 1], 界 9
--   三个循环展平秩 (x|yz, y|xz, z|xy) = [3, 9, 6]: 沿 y 的展平秩 9 = 界
B₂₆ : Fin 3 → Mat₃
B₂₆ fzero i j = (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))
B₂₆ (fsuc fzero) i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))
B₂₆ (fsuc (fsuc fzero)) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

Hm₂₆ : Fin 3 → Fin 3 → Fin 3 → Trit
Hm₂₆ x k′ a = B₂₆ x k′ a

read₂₆ : ∀ (x : Fin 3) (a b k′ k : Fin 3) → (ix B₂₆ x (a , b) (k′ , k)) ≡ ((δc b k) ⊗ (Hm₂₆ x k′ a))
read₂₆ x a b k′ k = trans (SL-eval (B₂₆ x) a b k′ k) (⊗-comm (Hm₂₆ x k′ a) (δc b k))

-- 选中的 9 行 (a, b): (0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)
row₂₆ : Fin 9 → Fin 3 × Fin 3
row₂₆ fzero = (fzero , fzero)
row₂₆ (fsuc fzero) = (fzero , (fsuc fzero))
row₂₆ (fsuc (fsuc fzero)) = (fzero , (fsuc (fsuc fzero)))
row₂₆ (fsuc (fsuc (fsuc fzero))) = ((fsuc fzero) , fzero)
row₂₆ (fsuc (fsuc (fsuc (fsuc fzero)))) = ((fsuc fzero) , (fsuc fzero))
row₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = ((fsuc fzero) , (fsuc (fsuc fzero)))
row₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = ((fsuc (fsuc fzero)) , fzero)
row₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = ((fsuc (fsuc fzero)) , (fsuc fzero))
row₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = ((fsuc (fsuc fzero)) , (fsuc (fsuc fzero)))

-- 选中的 9 列 (x, k′, k): (0, 1, 0), (0, 1, 1), (0, 1, 2), (1, 2, 0), (1, 2, 1), (1, 2, 2), (2, 1, 0), (2, 1, 1), (2, 1, 2)
col₂₆ : Fin 9 → Fin 3 × Fin 3 × Fin 3
col₂₆ fzero = (fzero , (fsuc fzero) , fzero)
col₂₆ (fsuc fzero) = (fzero , (fsuc fzero) , (fsuc fzero))
col₂₆ (fsuc (fsuc fzero)) = (fzero , (fsuc fzero) , (fsuc (fsuc fzero)))
col₂₆ (fsuc (fsuc (fsuc fzero))) = ((fsuc fzero) , (fsuc (fsuc fzero)) , fzero)
col₂₆ (fsuc (fsuc (fsuc (fsuc fzero)))) = ((fsuc fzero) , (fsuc (fsuc fzero)) , (fsuc fzero))
col₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = ((fsuc fzero) , (fsuc (fsuc fzero)) , (fsuc (fsuc fzero)))
col₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = ((fsuc (fsuc fzero)) , (fsuc fzero) , fzero)
col₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc fzero))
col₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc fzero)))

-- 子矩阵 G j q = [b_j = k_q]·B[x_q](k′_q, a_j) 的右逆: G·C = I（闭项, 由内核归约核对）
C₂₆ : Fin 9 → Fin 9 → Trit
C₂₆ fzero fzero = T₀
C₂₆ fzero (fsuc fzero) = T₀
C₂₆ fzero (fsuc (fsuc fzero)) = T₀
C₂₆ fzero (fsuc (fsuc (fsuc fzero))) = T₁
C₂₆ fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₂₆ fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₂₆ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₂₆ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₂₆ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₂₆ (fsuc fzero) fzero = T₀
C₂₆ (fsuc fzero) (fsuc fzero) = T₀
C₂₆ (fsuc fzero) (fsuc (fsuc fzero)) = T₀
C₂₆ (fsuc fzero) (fsuc (fsuc (fsuc fzero))) = T₀
C₂₆ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₁
C₂₆ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₂₆ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₂₆ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₂₆ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₂₆ (fsuc (fsuc fzero)) fzero = T₀
C₂₆ (fsuc (fsuc fzero)) (fsuc fzero) = T₀
C₂₆ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = T₀
C₂₆ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) = T₀
C₂₆ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₂₆ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₁
C₂₆ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₂₆ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₂₆ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₂₆ (fsuc (fsuc (fsuc fzero))) fzero = T₁
C₂₆ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = T₀
C₂₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = T₀
C₂₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) = T₀
C₂₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₂₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₂₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₂₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₂₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = T₁
C₂₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) = T₁
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₂
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₂
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₂

cert₂₆ : ∀ (j j′ : Fin 9) →
  sumFin (λ q → ((δc (proj₂ (row₂₆ j)) (proj₂ (proj₂ (col₂₆ q)))) ⊗ (Hm₂₆ (proj₁ (col₂₆ q)) (proj₁ (proj₂ (col₂₆ q))) (proj₁ (row₂₆ j)))) ⊗ (C₂₆ q j′)) ≡ (δc j′ j)
cert₂₆ fzero fzero = refl
cert₂₆ fzero (fsuc fzero) = refl
cert₂₆ fzero (fsuc (fsuc fzero)) = refl
cert₂₆ fzero (fsuc (fsuc (fsuc fzero))) = refl
cert₂₆ fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₂₆ fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₂₆ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₂₆ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₂₆ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₂₆ (fsuc fzero) fzero = refl
cert₂₆ (fsuc fzero) (fsuc fzero) = refl
cert₂₆ (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₂₆ (fsuc fzero) (fsuc (fsuc (fsuc fzero))) = refl
cert₂₆ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₂₆ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₂₆ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₂₆ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₂₆ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₂₆ (fsuc (fsuc fzero)) fzero = refl
cert₂₆ (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₂₆ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₂₆ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) = refl
cert₂₆ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₂₆ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₂₆ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₂₆ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₂₆ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₂₆ (fsuc (fsuc (fsuc fzero))) fzero = refl
cert₂₆ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = refl
cert₂₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = refl
cert₂₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) = refl
cert₂₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₂₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₂₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₂₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₂₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₂₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl

module SM₂₆ = SubMatrix 3 9 (ix B₂₆) Hm₂₆ read₂₆ row₂₆ col₂₆ C₂₆ cert₂₆

-- ★★ 轨道 26 上的张量至少 9 项
V₂₆-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₂₆) r → 9 ≤ r
V₂₆-bound r ρ = SM₂₆.bound (rank-ix B₂₆ ρ)

--------------------------------------------------------------------------------
-- §4 轨道 42
--------------------------------------------------------------------------------
-- 轨道 42: V = span{001000000, 000010000, 000000100}（6 条约束的零空间）, 基矩阵的秩 [1, 1, 1], 界 9
--   三个循环展平秩 (x|yz, y|xz, z|xy) = [3, 9, 9]: 沿 y 的展平秩 9 = 界
B₄₂ : Fin 3 → Mat₃
B₄₂ fzero i j = (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))
B₄₂ (fsuc fzero) i j = (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))
B₄₂ (fsuc (fsuc fzero)) i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))

Hm₄₂ : Fin 3 → Fin 3 → Fin 3 → Trit
Hm₄₂ x k′ a = B₄₂ x k′ a

read₄₂ : ∀ (x : Fin 3) (a b k′ k : Fin 3) → (ix B₄₂ x (a , b) (k′ , k)) ≡ ((δc b k) ⊗ (Hm₄₂ x k′ a))
read₄₂ x a b k′ k = trans (SL-eval (B₄₂ x) a b k′ k) (⊗-comm (Hm₄₂ x k′ a) (δc b k))

-- 选中的 9 行 (a, b): (0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)
row₄₂ : Fin 9 → Fin 3 × Fin 3
row₄₂ fzero = (fzero , fzero)
row₄₂ (fsuc fzero) = (fzero , (fsuc fzero))
row₄₂ (fsuc (fsuc fzero)) = (fzero , (fsuc (fsuc fzero)))
row₄₂ (fsuc (fsuc (fsuc fzero))) = ((fsuc fzero) , fzero)
row₄₂ (fsuc (fsuc (fsuc (fsuc fzero)))) = ((fsuc fzero) , (fsuc fzero))
row₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = ((fsuc fzero) , (fsuc (fsuc fzero)))
row₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = ((fsuc (fsuc fzero)) , fzero)
row₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = ((fsuc (fsuc fzero)) , (fsuc fzero))
row₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = ((fsuc (fsuc fzero)) , (fsuc (fsuc fzero)))

-- 选中的 9 列 (x, k′, k): (0, 0, 0), (0, 0, 1), (0, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (2, 2, 0), (2, 2, 1), (2, 2, 2)
col₄₂ : Fin 9 → Fin 3 × Fin 3 × Fin 3
col₄₂ fzero = (fzero , fzero , fzero)
col₄₂ (fsuc fzero) = (fzero , fzero , (fsuc fzero))
col₄₂ (fsuc (fsuc fzero)) = (fzero , fzero , (fsuc (fsuc fzero)))
col₄₂ (fsuc (fsuc (fsuc fzero))) = ((fsuc fzero) , (fsuc fzero) , fzero)
col₄₂ (fsuc (fsuc (fsuc (fsuc fzero)))) = ((fsuc fzero) , (fsuc fzero) , (fsuc fzero))
col₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc fzero)))
col₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = ((fsuc (fsuc fzero)) , (fsuc (fsuc fzero)) , fzero)
col₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = ((fsuc (fsuc fzero)) , (fsuc (fsuc fzero)) , (fsuc fzero))
col₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = ((fsuc (fsuc fzero)) , (fsuc (fsuc fzero)) , (fsuc (fsuc fzero)))

-- 子矩阵 G j q = [b_j = k_q]·B[x_q](k′_q, a_j) 的右逆: G·C = I（闭项, 由内核归约核对）
C₄₂ : Fin 9 → Fin 9 → Trit
C₄₂ fzero fzero = T₀
C₄₂ fzero (fsuc fzero) = T₀
C₄₂ fzero (fsuc (fsuc fzero)) = T₀
C₄₂ fzero (fsuc (fsuc (fsuc fzero))) = T₀
C₄₂ fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₄₂ fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₄₂ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₁
C₄₂ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₄₂ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₄₂ (fsuc fzero) fzero = T₀
C₄₂ (fsuc fzero) (fsuc fzero) = T₀
C₄₂ (fsuc fzero) (fsuc (fsuc fzero)) = T₀
C₄₂ (fsuc fzero) (fsuc (fsuc (fsuc fzero))) = T₀
C₄₂ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₄₂ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₄₂ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₄₂ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₁
C₄₂ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₄₂ (fsuc (fsuc fzero)) fzero = T₀
C₄₂ (fsuc (fsuc fzero)) (fsuc fzero) = T₀
C₄₂ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = T₀
C₄₂ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) = T₀
C₄₂ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₄₂ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₄₂ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₄₂ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₄₂ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₁
C₄₂ (fsuc (fsuc (fsuc fzero))) fzero = T₀
C₄₂ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = T₀
C₄₂ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = T₀
C₄₂ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) = T₁
C₄₂ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₄₂ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₄₂ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₄₂ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₄₂ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₁
C₄₂ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₁
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero = T₁
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) = T₁
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) = T₁
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc fzero))) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = T₀
C₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = T₀

cert₄₂ : ∀ (j j′ : Fin 9) →
  sumFin (λ q → ((δc (proj₂ (row₄₂ j)) (proj₂ (proj₂ (col₄₂ q)))) ⊗ (Hm₄₂ (proj₁ (col₄₂ q)) (proj₁ (proj₂ (col₄₂ q))) (proj₁ (row₄₂ j)))) ⊗ (C₄₂ q j′)) ≡ (δc j′ j)
cert₄₂ fzero fzero = refl
cert₄₂ fzero (fsuc fzero) = refl
cert₄₂ fzero (fsuc (fsuc fzero)) = refl
cert₄₂ fzero (fsuc (fsuc (fsuc fzero))) = refl
cert₄₂ fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₄₂ fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₄₂ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₄₂ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₄₂ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₄₂ (fsuc fzero) fzero = refl
cert₄₂ (fsuc fzero) (fsuc fzero) = refl
cert₄₂ (fsuc fzero) (fsuc (fsuc fzero)) = refl
cert₄₂ (fsuc fzero) (fsuc (fsuc (fsuc fzero))) = refl
cert₄₂ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₄₂ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₄₂ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₄₂ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₄₂ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₄₂ (fsuc (fsuc fzero)) fzero = refl
cert₄₂ (fsuc (fsuc fzero)) (fsuc fzero) = refl
cert₄₂ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
cert₄₂ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) = refl
cert₄₂ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₄₂ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₄₂ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₄₂ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₄₂ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₄₂ (fsuc (fsuc (fsuc fzero))) fzero = refl
cert₄₂ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = refl
cert₄₂ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = refl
cert₄₂ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) = refl
cert₄₂ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₄₂ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₄₂ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₄₂ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₄₂ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc fzero))) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
cert₄₂ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl

module SM₄₂ = SubMatrix 3 9 (ix B₄₂) Hm₄₂ read₄₂ row₄₂ col₄₂ C₄₂ cert₄₂

-- ★★ 轨道 42 上的张量至少 9 项
V₄₂-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₄₂) r → 9 ≤ r
V₄₂-bound r ρ = SM₄₂.bound (rank-ix B₄₂ ρ)
