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
open import Data.Vec.Properties using (lookup∘tabulate; tabulate∘lookup; tabulate-cong)
open import Data.Product using (∃; _,_; proj₁; proj₂; _×_)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; sym; subst)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (any?; all?)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable.Core using (isYes; _×?_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; sym; subst)
open import Sovereign.Synthesis.NumberTheory.HammingMetric using (bool→ℕ)
open import Sovereign.Algebra.LinearAlgebra.TensorRankCircuitGF3 using (sumℕ)

open import Sovereign.Logic.State27
  using (State27; st27-code; st27-decode; st27-decode-code; st27-code-decode; decEqState27)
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
-- 1b. Rel27 与 (State27 → State27 → Bool) 的双射
--------------------------------------------------------------------------------

rel27-to-pred : Rel27 → State27 → State27 → Bool
rel27-to-pred R s t = rel27-lookup R s t

rel27-from-to : ∀ (R : Rel27) →
  rel27-from-pred (λ s t → rel27-lookup R s t) ≡ R
rel27-from-to R =
  trans (tabulate-cong step1) (tabulate∘lookup R)
  where
    step1 : ∀ i →
      tabulate (λ j → lookup (lookup R (st27-code (st27-decode i)))
                             (st27-code (st27-decode j))) ≡ lookup R i
    step1 i =
      trans (tabulate-cong (λ j →
              trans (cong (λ z → lookup (lookup R z) (st27-code (st27-decode j)))
                          (st27-code-decode i))
                    (cong (lookup (lookup R i)) (st27-code-decode j))))
            (tabulate∘lookup (lookup R i))

rel27-to-from : ∀ (f : State27 → State27 → Bool) s t →
  rel27-to-pred (rel27-from-pred f) s t ≡ f s t
rel27-to-from f s t = rel27-from-pred-lookup f s t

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
-- 2b. 量词判定与恒等 / 复合关系
--------------------------------------------------------------------------------

decBoolEq : ∀ (b c : Bool) → Dec (b ≡ c)
decBoolEq true true = yes refl
decBoolEq true false = no (λ ())
decBoolEq false true = no (λ ())
decBoolEq false false = yes refl

decAll27 : ∀ (P : State27 → Set) → (∀ s → Dec (P s)) → Dec (∀ s → P s)
decAll27 P P? with all? {P = λ k → P (st27-decode k)} (λ k → P? (st27-decode k))
... | yes p = yes (λ s → subst P (st27-decode-code s) (p (st27-code s)))
... | no ¬p = no (λ q → ¬p (λ k → q (st27-decode k)))

decAny27 : ∀ (P : State27 → Set) → (∀ s → Dec (P s)) → Dec (∃ P)
decAny27 P P? with any? {P = λ k → P (st27-decode k)} (λ k → P? (st27-decode k))
... | yes (k , pk) = yes (st27-decode k , pk)
... | no ¬p = no (λ { (s , ps) → ¬p (st27-code s , subst P (sym (st27-decode-code s)) ps) })

-- 通用 Dec / isYes 助手（不分裂抽象关系上的计算 Dec）。
isYes-holds : ∀ {A : Set} (d : Dec A) → isYes d ≡ true → A
isYes-holds (yes a) _ = a
isYes-holds (no ¬a) h = ⊥-elim (rel27-false≢true h)

isYes-any-holds : ∀ {n} {P : Fin n → Set} (P? : ∀ k → Dec (P k)) →
  ∃ P → isYes (any? {P = P} P?) ≡ true
isYes-any-holds {n} {P} P? e with any? {P = P} P?
... | yes _ = refl
... | no ¬p = ⊥-elim (¬p e)

-- 恒等关系：lookup s t = true iff s ≡ t。
rel27-id : Rel27
rel27-id = rel27-from-pred (λ s t → isYes (decEqState27 s t))

isYes-decEq-true : ∀ s t → s ≡ t → isYes (decEqState27 s t) ≡ true
isYes-decEq-true s t e with decEqState27 s t
... | yes _ = refl
... | no ¬e = ⊥-elim (¬e e)

rel27-id-holds← : ∀ s t → s ≡ t → Rel27-holds rel27-id s t
rel27-id-holds← s t e =
  trans (rel27-from-pred-lookup (λ a b → isYes (decEqState27 a b)) s t)
        (isYes-decEq-true s t e)

rel27-id-holds→ : ∀ s t → Rel27-holds rel27-id s t → s ≡ t
rel27-id-holds→ s t h = go (decEqState27 s t)
  (trans (sym (rel27-from-pred-lookup (λ a b → isYes (decEqState27 a b)) s t)) h)
  where
    go : (d : Dec (s ≡ t)) → isYes d ≡ true → s ≡ t
    go (yes e) _ = e
    go (no ¬e) hh = ⊥-elim (rel27-false≢true hh)

compose-step : (R S : Rel27) (s t : State27) →
  Dec (∃ (λ k → Rel27-holds R s (st27-decode k) × Rel27-holds S (st27-decode k) t))
compose-step R S s t =
  any? {P = λ k → Rel27-holds R s (st27-decode k) × Rel27-holds S (st27-decode k) t}
       (λ k → decRel27 R s (st27-decode k) ×? decRel27 S (st27-decode k) t)

-- 关系复合：存在中介状态 u 使 R s u 且 S u t。
rel27-compose : Rel27 → Rel27 → Rel27
rel27-compose R S = rel27-from-pred (λ s t → isYes (compose-step R S s t))

rel27-compose-holds→ : ∀ R S s t → Rel27-holds (rel27-compose R S) s t →
  ∃ (λ u → Rel27-holds R s u × Rel27-holds S u t)
rel27-compose-holds→ R S s t h =
  rewrap (isYes-holds (compose-step R S s t)
    (trans (sym (rel27-from-pred-lookup (λ a b → isYes (compose-step R S a b)) s t)) h))
  where
    rewrap : ∃ (λ k → Rel27-holds R s (st27-decode k) × Rel27-holds S (st27-decode k) t) →
             ∃ (λ u → Rel27-holds R s u × Rel27-holds S u t)
    rewrap (k , pk) = st27-decode k , pk

rel27-compose-holds← : ∀ R S s t → ∃ (λ u → Rel27-holds R s u × Rel27-holds S u t) →
  Rel27-holds (rel27-compose R S) s t
rel27-compose-holds← R S s t (u , pR , pS) =
  trans (rel27-from-pred-lookup (λ a b → isYes (compose-step R S a b)) s t)
        (isYes-any-holds (λ k → decRel27 R s (st27-decode k) ×? decRel27 S (st27-decode k) t)
                         (st27-code u , subst (λ z → Rel27-holds R s z × Rel27-holds S z t)
                                              (sym (st27-decode-code u)) (pR , pS)))

--------------------------------------------------------------------------------
-- 2b'. 恒等关系是复合的单位元
--------------------------------------------------------------------------------

rel27-compose-idˡ→ : ∀ R s t → Rel27-holds (rel27-compose rel27-id R) s t →
  Rel27-holds R s t
rel27-compose-idˡ→ R s t h = go (rel27-compose-holds→ rel27-id R s t h)
  where
    go : ∃ (λ u → Rel27-holds rel27-id s u × Rel27-holds R u t) → Rel27-holds R s t
    go (u , pid , pR) = subst (λ z → Rel27-holds R z t) (sym (rel27-id-holds→ s u pid)) pR

rel27-compose-idˡ← : ∀ R s t → Rel27-holds R s t →
  Rel27-holds (rel27-compose rel27-id R) s t
rel27-compose-idˡ← R s t pR =
  rel27-compose-holds← rel27-id R s t (s , rel27-id-holds← s s refl , pR)

rel27-compose-idʳ→ : ∀ R s t → Rel27-holds (rel27-compose R rel27-id) s t →
  Rel27-holds R s t
rel27-compose-idʳ→ R s t h = go (rel27-compose-holds→ R rel27-id s t h)
  where
    go : ∃ (λ u → Rel27-holds R s u × Rel27-holds rel27-id u t) → Rel27-holds R s t
    go (u , pR , pid) = subst (λ z → Rel27-holds R s z) (rel27-id-holds→ u t pid) pR

rel27-compose-idʳ← : ∀ R s t → Rel27-holds R s t →
  Rel27-holds (rel27-compose R rel27-id) s t
rel27-compose-idʳ← R s t pR =
  rel27-compose-holds← R rel27-id s t (t , pR , rel27-id-holds← t t refl)

rel27-compose-id :
  ∀ R s t →
  ((Rel27-holds (rel27-compose rel27-id R) s t → Rel27-holds R s t) ×
   (Rel27-holds R s t → Rel27-holds (rel27-compose rel27-id R) s t)) ×
  ((Rel27-holds (rel27-compose R rel27-id) s t → Rel27-holds R s t) ×
   (Rel27-holds R s t → Rel27-holds (rel27-compose R rel27-id) s t))
rel27-compose-id R s t =
  (rel27-compose-idˡ→ R s t , rel27-compose-idˡ← R s t) ,
  (rel27-compose-idʳ→ R s t , rel27-compose-idʳ← R s t)

--------------------------------------------------------------------------------
-- 2c. 关系性质的可判定判定
--------------------------------------------------------------------------------

rel27-all : ∀ R → Dec (∀ s t → Rel27-holds R s t)
rel27-all R = decAll27 (λ s → ∀ t → Rel27-holds R s t)
  (λ s → decAll27 (λ t → Rel27-holds R s t) (λ t → decRel27 R s t))

rel27-exists : ∀ R → Dec (∃ (λ s → ∃ (λ t → Rel27-holds R s t)))
rel27-exists R =
  decAny27 (λ s → ∃ (λ t → Rel27-holds R s t))
    (λ s → decAny27 (λ t → Rel27-holds R s t) (λ t → decRel27 R s t))

rel27-reflexive : ∀ R → Dec (∀ s → Rel27-holds R s s)
rel27-reflexive R = decAll27 (λ s → Rel27-holds R s s) (λ s → decRel27 R s s)

rel27-symmetric : ∀ R → Dec (∀ s t → rel27-lookup R s t ≡ rel27-lookup R t s)
rel27-symmetric R = decAll27 (λ s → ∀ t → rel27-lookup R s t ≡ rel27-lookup R t s)
  (λ s → decAll27 (λ t → rel27-lookup R s t ≡ rel27-lookup R t s)
           (λ t → decBoolEq (rel27-lookup R s t) (rel27-lookup R t s)))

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
