{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | MatN — 任意尺寸的 GF(3) 矩阵乘（库外检查件, 2026-12-17; 校准计划 R2 用）。
-- 校准件要证明「[R; B] 堆成的 9×9 矩阵可逆」: mmN 9 9 9 M Minv ≡ δc。库里的 mm₃（TensorRankTransportGF3）只管 3×3,
-- TensorRankGF3 的 mm 是张量 ⟨n,n,n⟩ 的矩阵乘法, 形状不同, 都不是这个; 所以单独写一个, 名字带 N 以免与它们相混。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module MatN where

open import Data.Nat using (ℕ)
open import Data.Fin using (Fin)
open import Sovereign.Base.Trit using (Trit; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)

-- (a×b)·(b×c): 第 p 行第 q 列 = Σ_k X p k ⊗ Y k q
mmN : (a b c : ℕ) → (Fin a → Fin b → Trit) → (Fin b → Fin c → Trit) → Fin a → Fin c → Trit
mmN a b c X Y p q = sumFin (λ k → X p k ⊗ Y k q)
