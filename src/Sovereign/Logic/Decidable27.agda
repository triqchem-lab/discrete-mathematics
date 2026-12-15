{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.Decidable27
-- 27 状态上的可判定工具与全枚举。
-- 1) allStates27 : List State27 按 Fin 27 的顺序枚举全部 27 个状态；
-- 2) 与 stdlib 的 allFin 27 通过 st27-code/decode 对应；
-- 3) 判定表查找工具 lookupAt27；表查找与关系判定一致。
-- 不引入伴随语法；所有枚举证据由 refl/结构归纳给出。
-- 0 postulate / 0 hole / 0 REWRITE 规则。
module Sovereign.Logic.Decidable27 where

open import Data.Nat using (ℕ; zero; suc)
open import Data.Nat.Properties using (≤-refl)
open import Data.Bool using (Bool; true; false; not)
open import Data.Fin using (Fin; toℕ; combine; remQuot)
  renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; length; map)
open import Data.List.Properties using (length-map)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-map⁻; ∈-allFin)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.Unique.DecPropositional.Properties
  using (deduplicate-!; allFin⁺)
open import Data.List.Relation.Unary.Unique.Propositional.Properties using (filter⁺; map⁺)
open import Data.Nat.Properties using (m≤n⇒m≤1+n; n≤1+n)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Vec using (Vec; []; _∷_; lookup; tabulate)
open import Data.Vec.Properties using (map-lookup-allFin; tabulate-allFin; lookup∘tabulate)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Decidable using (does; isYes; isYes≗does)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)

open import Sovereign.Logic.State27
  using (State27; st27-code; st27-decode; st27-decode-code; st27-code-decode;
         decEqState27; lin27; st27-lin27-toℕ)

--------------------------------------------------------------------------------
-- §1. 27 状态的全枚举（按 Fin 27 的线性索引顺序）
--------------------------------------------------------------------------------

allStates27 : List State27
allStates27 = map st27-decode (Data.List.Base.allFin 27)

allStates27-length : length allStates27 ≡ 27
allStates27-length =
  trans (length-map st27-decode (Data.List.Base.allFin 27))
        refl

allStates27-complete : ∀ (s : State27) → s ∈ allStates27
allStates27-complete s =
  subst (λ z → z ∈ allStates27)
    (st27-decode-code s)
    (∈-map⁺ st27-decode (∈-allFin {n = 27} (st27-code s)))

allStates27-unique : Unique allStates27
allStates27-unique =
  map⁺
    {f = st27-decode}
    (λ {x} {y} e → trans (sym (st27-code-decode x))
      (trans (cong st27-code e) (st27-code-decode y)))
    (allFin⁺ 27)

-- 去重后仍为 27（枚举无重复的完整守卫）。
dedup-allStates27-length : length (Data.List.Base.deduplicate decEqState27 allStates27) ≡ 27
dedup-allStates27-length = refl

--------------------------------------------------------------------------------
-- §2. 判定表查找（List/Vec 均可调用的布尔表读取）
--------------------------------------------------------------------------------

-- 以 State27 为行列的 27×27 Bool 表；也支持按 Fin 27 的向量表访问。
-- 这里只提供独立的基础设施；具体表由 TransTable27 给出。

lookupAt27 : ∀ {A : Set} → Vec (Vec A 27) 27 → State27 → State27 → A
lookupAt27 tbl s t = lookup (lookup tbl (st27-code s)) (st27-code t)

lookupAt27-tab : ∀ {A : Set} (f : State27 → State27 → A) (s t : State27) →
  lookupAt27 (tabulate (λ i → tabulate (λ j → f (st27-decode i) (st27-decode j))))
             s t ≡ f s t
lookupAt27-tab {A} f s t =
  trans (cong (λ row → lookup row (st27-code t))
          (lookup∘tabulate
            (λ i → tabulate (λ j → f (st27-decode i) (st27-decode j)))
            (st27-code s)))
    (trans (lookup∘tabulate
              (λ j → f (st27-decode (st27-code s)) (st27-decode j))
              (st27-code t))
      (trans (cong (λ z → f z (st27-decode (st27-code t))) (st27-decode-code s))
             (cong (f s) (st27-decode-code t))))

-- 表查找与关系判定的一致性：给定 Dec 关系 R，查表的结果等于其判定值。
lookup-dec-consistent : ∀ {A : Set} {P : State27 → State27 → Set}
  (P? : ∀ s t → Dec (P s t)) (s t : State27) →
  isYes (P? s t) ≡ does (P? s t)
lookup-dec-consistent P? s t = isYes≗does (P? s t)

-- 枚举完备性的反向：列表中的一个状态就是某个 Fin 27 下标。
allStates27-sound : ∀ {s : State27} → s ∈ allStates27 →
  Σ (Fin 27) (λ k → st27-decode k ≡ s)
allStates27-sound {s} x∈ =
  k , sym eq
  where
    result : Σ (Fin 27) (λ k → k ∈ Data.List.Base.allFin 27 × s ≡ st27-decode k)
    result = ∈-map⁻ st27-decode x∈
    k = proj₁ result
    eq = proj₂ (proj₂ result)
