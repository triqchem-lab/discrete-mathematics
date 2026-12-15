{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.Relation27
-- 一般 27×27 Bool 关系载体与逐对可判定判定：
--   Rel27 = Vec (Vec Bool 27) 27
-- 任意表项可通过 rel27-lookup 查询；Rel27-holds 把 true 解释为关系成立。
-- 27×27 转移表 transTable27 是 Rel27 的一个具体实例；
-- 它对应的精确是 5 条确定性转移生成的 Trans27，而不是任意关系。
-- 复用 Decidable27.lookupAt27、TransTable27.transTable27 / transTable27-lookup-eq-chk /
-- isYes-true-rel、Transition27.Trans27 / decTrans27。
-- 0 postulate / 0 hole / 0 REWRITE 规则。
module Sovereign.Logic.Relation27 where

open import Data.Bool using (Bool; true; false; not; _∨_; _∧_)
open import Data.Nat using (ℕ; _*_)
open import Data.Vec using (Vec; tabulate; lookup)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Data.Empty using (⊥)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Decidable.Core using (isYes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; sym; subst)
open import Sovereign.Synthesis.NumberTheory.HammingMetric using (bool→ℕ)
open import Sovereign.Algebra.LinearAlgebra.TensorRankCircuitGF3 using (sumℕ)

open import Sovereign.Logic.State27 using (State27; st27-code; st27-decode; st27-decode-code)
open import Sovereign.Logic.Decidable27 using (lookupAt27)
open import Sovereign.Logic.Transition27 using (Trans27; decTrans27)
open import Sovereign.Logic.TransTable27
  using (transTable27; transTable27-lookup-eq-chk; isYes-true-rel)

--------------------------------------------------------------------------------
-- 1. 一般关系载体
--------------------------------------------------------------------------------

Rel27 : Set
Rel27 = Vec (Vec Bool 27) 27

rel27-lookup : Rel27 → State27 → State27 → Bool
rel27-lookup R s t = lookupAt27 R s t

Rel27-holds : Rel27 → State27 → State27 → Set
Rel27-holds R s t = rel27-lookup R s t ≡ true

rel27-false≢true : false ≡ true → ⊥
rel27-false≢true ()

decRel27 : ∀ R s t → Dec (Rel27-holds R s t)
decRel27 R s t with rel27-lookup R s t
... | true  = yes refl
... | false = no rel27-false≢true

-- 由任意 Bool 谓词构造一般关系表（复用 tabulate）。
rel27-from-pred : (State27 → State27 → Bool) → Rel27
rel27-from-pred f =
  tabulate (λ i → tabulate (λ j → f (st27-decode i) (st27-decode j)))

rel27-from-pred-lookup : ∀ f s t →
  rel27-lookup (rel27-from-pred f) s t ≡ f s t
rel27-from-pred-lookup f s t =
  trans (cong (λ row → lookup row (st27-code t))
          (lookup∘tabulate (λ i → tabulate (λ j → f (st27-decode i) (st27-decode j)))
                           (st27-code s)))
    (trans (lookup∘tabulate (λ j → f (st27-decode (st27-code s)) (st27-decode j))
                            (st27-code t))
      (trans (cong (λ z → f z (st27-decode (st27-code t))) (st27-decode-code s))
             (cong (f s) (st27-decode-code t))))

--------------------------------------------------------------------------------
-- 2. 关系运算（逐点，经 rel27-from-pred）
--------------------------------------------------------------------------------

rel27-complement : Rel27 → Rel27
rel27-complement R = rel27-from-pred (λ s t → not (rel27-lookup R s t))

rel27-union : Rel27 → Rel27 → Rel27
rel27-union R S = rel27-from-pred (λ s t → rel27-lookup R s t ∨ rel27-lookup S s t)

rel27-intersect : Rel27 → Rel27 → Rel27
rel27-intersect R S = rel27-from-pred (λ s t → rel27-lookup R s t ∧ rel27-lookup S s t)

rel27-zero : Rel27
rel27-zero = rel27-from-pred (λ _ _ → false)

rel27-full : Rel27
rel27-full = rel27-from-pred (λ _ _ → true)

rel27-zero-not : ∀ s t → Rel27-holds rel27-zero s t → ⊥
rel27-zero-not s t h =
  rel27-false≢true (trans (sym (rel27-from-pred-lookup (λ _ _ → false) s t)) h)

rel27-full-holds : ∀ s t → Rel27-holds rel27-full s t
rel27-full-holds s t =
  trans (rel27-from-pred-lookup (λ _ _ → true) s t) refl

rel27-complement-true : ∀ R s t →
  Rel27-holds (rel27-complement R) s t → Rel27-holds R s t → ⊥
rel27-complement-true R s t h h' = rel27-false≢true (trans (sym (cong not h')) p)
  where
    eq : rel27-lookup (rel27-complement R) s t ≡ not (rel27-lookup R s t)
    eq = rel27-from-pred-lookup (λ s' t' → not (rel27-lookup R s' t')) s t
    p : not (rel27-lookup R s t) ≡ true
    p = trans (sym eq) h

--------------------------------------------------------------------------------
-- 3. 一般关系的真项计数（按 Fin 27 下标求和）
--------------------------------------------------------------------------------

rel27-true-count : Rel27 → ℕ
rel27-true-count R =
  sumℕ {27} (λ i → sumℕ {27} (λ j →
    bool→ℕ (lookup (lookup R i) j)))

rel27-cell-count : 27 * 27 ≡ 729
rel27-cell-count = refl

rel27-zero-count : rel27-true-count rel27-zero ≡ 0
rel27-zero-count = refl

rel27-full-count : rel27-true-count rel27-full ≡ 729
rel27-full-count = refl

--------------------------------------------------------------------------------
-- 4. transTable27 作为一般关系的一个实例
--------------------------------------------------------------------------------

transTable27-Rel : Rel27
transTable27-Rel = transTable27

-- 表查与关系判定在 transTable27 上一致（按 Fin 27 的编码下标读）。
transTable27-at-code : ∀ s t →
  rel27-lookup transTable27 s t ≡
  isYes (decTrans27 (st27-decode (st27-code s)) (st27-decode (st27-code t)))
transTable27-at-code s t = transTable27-lookup-eq-chk (st27-code s) (st27-code t)

-- 改写到原状态 s,t。
transTable27-lookup-isYes : ∀ s t →
  rel27-lookup transTable27 s t ≡ isYes (decTrans27 s t)
transTable27-lookup-isYes s t =
  trans (transTable27-at-code s t)
    (trans (cong (λ z → isYes (decTrans27 z (st27-decode (st27-code t))))
                 (st27-decode-code s))
           (cong (λ z → isYes (decTrans27 s z)) (st27-decode-code t)))

-- 主桥：一般关系表 transTable27 的 true 项恰好是 Trans27。
transTable27-holds→Trans27 : ∀ s t → Rel27-holds transTable27 s t → Trans27 s t
transTable27-holds→Trans27 s t h =
  isYes-true-rel (trans (sym (transTable27-lookup-isYes s t)) h)
