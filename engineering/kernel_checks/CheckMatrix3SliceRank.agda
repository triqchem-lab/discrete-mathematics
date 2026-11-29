{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckMatrix3SliceRank —— M39 独立检查件（Matrix3SliceRankGF3）, exit=0 即通过。
--   ① 主签名逐字重述;
--   ② 非空转: 基矩阵 E₀₀（秩 1）的切片有显式的 3 项分解, SL-sum-rank 给 3·1 ≤ 3 —— 界是紧的;
--   ③ 严格性: 假设 E₀₀ 的切片有 2 项分解, 新定理直接导出矛盾;
--   ④ 可逆矩阵: 假设 I₃ 的切片有 8 项分解, SL-det≥9 导出矛盾。
module CheckMatrix3SliceRank where

open import Data.Nat using (ℕ; zero; suc; _≤_; _*_)
open import Data.Nat.Properties using (≤-refl; ≤-step; <⇒≱)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (proj₁; proj₂; _,_)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym; cong)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver)
open TritSolver using (_:=_; _:+_; _:*_; :-_)
open import Sovereign.Algebra.NumberTheory.DiscreteFibonacci using (T₀≢T₁)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin; sumFin-cong)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc; sumFin-δ)
open import Sovereign.Algebra.LinearAlgebra.TensorRankFlattenGF3 using (δc-sym; sumFin-scale₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; I₃; det₃; det₃-I₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3RankGF3 using (RankF; rankF)
open RankF using (rk)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (SL; SL-eval; basis-mat)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (SliceSum; sb; sc; slice-eq)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SliceRankGF3

--------------------------------------------------------------------------------
-- ① 主签名逐字重述
--------------------------------------------------------------------------------

chk-rows-le : ∀ {A m k} (s : SliceSum A m) (y : Fin k → Pos 3) → RowsIndep A k y → k ≤ m
chk-rows-le = rows-le

chk-SL-sum-rank : ∀ {A m} (s : SliceSum A m) → (3 * (rk (rankF A))) ≤ m
chk-SL-sum-rank = SL-sum-rank

chk-SL-det≥9 : ∀ {A m} (s : SliceSum A m) → (det₃ A ≢ T₀) → 9 ≤ m
chk-SL-det≥9 = SL-det≥9

--------------------------------------------------------------------------------
-- ② 基矩阵 E₀₀ 的切片: 三项分解（一块一项）, 界是紧的
--   SL E₀₀ (a,b) (k′,k) = δ(a,0)·δ(k′,0)·δ(b,k) = Σ_t (δ(a,0)·δ(b,t)) ⊗ (δ(k′,0)·δ(t,k))
--------------------------------------------------------------------------------

E₀₀ : Mat₃
E₀₀ = basis-mat fzero fzero

sE : SliceSum E₀₀ 3
sE = record
  { sb = λ t y → ((δc fzero (proj₁ y)) ⊗ (δc t (proj₂ y)))
  ; sc = λ t z → ((δc fzero (proj₁ z)) ⊗ (δc t (proj₂ z)))
  ; slice-eq = eq }
  where
  eq : ∀ y z → (SL E₀₀ y z) ≡ sumFin (λ t → (((δc fzero (proj₁ y)) ⊗ (δc t (proj₂ y))) ⊗
                                              ((δc fzero (proj₁ z)) ⊗ (δc t (proj₂ z)))))
  eq (a , b) (k' , k) = trans (SL-eval E₀₀ a b k' k) (trans step₂ (trans step₂′ step₃))
    where
    -- 块对角上的公共因子 δ(k′, 0)·δ(a, 0)
    K : Trit
    K = (δc fzero k') ⊗ (δc fzero a)
    -- δ(b, k) 写成对 t 求和: δ 挑出 t = b
    step₂ : (K ⊗ (δc b k)) ≡ (K ⊗ sumFin (λ t → ((δc b t) ⊗ (δc t k))))
    step₂ = cong (λ v → (K ⊗ v)) (sym (sumFin-δ (λ t → (δc t k)) b))
    -- 提进求和号
    step₂′ : (K ⊗ sumFin (λ t → ((δc b t) ⊗ (δc t k)))) ≡ sumFin (λ t → (K ⊗ ((δc b t) ⊗ (δc t k))))
    step₂′ = sym (sumFin-scale₃ K (λ t → (δc b t)) (λ t → (δc t k)))
    -- 一项: δ(b, t) 换成 δ(t, b), 再按 (a, b) × (k′, k) 重排
    term : ∀ t → (K ⊗ ((δc b t) ⊗ (δc t k))) ≡ (((δc fzero a) ⊗ (δc t b)) ⊗ ((δc fzero k') ⊗ (δc t k)))
    term t =
      trans (sym (cong (λ v → (K ⊗ (v ⊗ (δc t k)))) (δc-sym t b)))
            (TritSolver.solve 4 (λ p q r s → ((p :* q) :* (r :* s)) := ((q :* r) :* (p :* s)))
                               refl (δc fzero k') (δc fzero a) (δc t b) (δc t k))
    step₃ : sumFin (λ t → (K ⊗ ((δc b t) ⊗ (δc t k)))) ≡
            sumFin (λ t → (((δc fzero a) ⊗ (δc t b)) ⊗ ((δc fzero k') ⊗ (δc t k))))
    step₃ = sumFin-cong term

-- 3·rk (rankF E₀₀) = 3·1 = 3: 界取到
chk-E-3 : 3 ≤ 3
chk-E-3 = SL-sum-rank sE

--------------------------------------------------------------------------------
-- ③ 2 项分解不存在（3 ≤ 2 导出矛盾）
--------------------------------------------------------------------------------

chk-E-no-2 : SliceSum E₀₀ 2 → ⊥
chk-E-no-2 s = <⇒≱ {x = 2} {y = 3} ≤-refl (SL-sum-rank s)

--------------------------------------------------------------------------------
-- ④ 可逆矩阵: I₃ 的切片没有 8 项分解
--------------------------------------------------------------------------------

I₃≢0 : det₃ I₃ ≢ T₀
I₃≢0 e = T₀≢T₁ (trans (sym e) det₃-I₃)

chk-I-no-8 : SliceSum I₃ 8 → ⊥
chk-I-no-8 s = <⇒≱ {x = 8} {y = 9} ≤-refl (SL-det≥9 s I₃≢0)
