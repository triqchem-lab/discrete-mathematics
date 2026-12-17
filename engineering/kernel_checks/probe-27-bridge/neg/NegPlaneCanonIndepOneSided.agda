{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegPlaneCanonIndepOneSided where

open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊗_; _⊕_)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Logic.OrbitCount27 using (mk)
open import Sovereign.Logic.PlaneCanon27 using (lin₂; InPl; InPl-U)

-- 错误的断言：只知道 U′、V′ 都落在 span{U, V} 里（单侧包含），就当 U′、V′ 线性无关用，
--            于是以为「a·U′ + b·V′ = 0 只有零解」。
-- 反例：U = E₁₁、V = E₂₂ 线性无关；U′ = E₁₁、V′ = 2·E₁₁ 都在 span{U, V} 里（下面显式给出参数），
--       但 1·U′ + 2·V′ = E₁₁ + 4·E₁₁ = 2·E₁₁，(1 , 1) 位是 T₂，不是零。
--       内核把 lin₂ T₁ T₂ U′ V′ 的 (1 , 1) 位归约成 T₂，必须报否——恰好一个 [UnequalTerms]。
--       这正是本件换基引理 LinIndep₂-rep 要「U、V 也由 U′、V′ 表出」那四个方向的原因：
--       单侧包含不够（2026-12-16 第一版证明在这里出错，被求解器的 refl 拦下）。
E₁₁ : Mat₃
E₁₁ = mk T₁ T₀ T₀ T₀ T₀ T₀ T₀ T₀ T₀

E₂₂ : Mat₃
E₂₂ = mk T₀ T₀ T₀ T₀ T₁ T₀ T₀ T₀ T₀

U′ : Mat₃
U′ = E₁₁

V′ : Mat₃
V′ = lin₂ T₂ T₀ E₁₁ E₂₂

-- 单侧包含是真的：U′、V′ ∈ span{E₁₁, E₂₂}
U′-in : InPl E₁₁ E₂₂ U′
U′-in = InPl-U E₁₁ E₂₂

V′-in : InPl E₁₁ E₂₂ V′
V′-in = (T₂ , T₀) , (λ p q → refl)

-- 「只有零解」是假的
wrong-one-sided : lin₂ T₁ T₂ U′ V′ fzero fzero ≡ T₀
wrong-one-sided = refl
