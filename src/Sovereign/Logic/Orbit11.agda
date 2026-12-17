{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.Orbit11
-- frob27 在 State27 上的 11 条轨道：3 个不动点 + 8 个 3-循环，它们划分 State27。
--
-- 数学背景
--   State27 = GF(3)^3。frob27 是 Frobenius x ↦ x³（GF27.frobenius 经 st27-toGF 搬运），
--   frob27³ ≡ id（Transition27.frob27³），所以每条轨道要么是一个不动点，要么是一个 3-循环。
--   Transition27 里已有 3 个不动点的 refl 与 8 个 Cycle27 记录（first / second / third
--   及三条 frob27 等式、三条两两不等式），但只有计数（frob27-fixed-count ≡ 3、
--   frob27-nonfixed-count ≡ 24），没有「这 27 个状态两两不同、且穷尽 State27」的定理。
--   本件不改任何数据，只把既有数据排成一张表并证明它是划分：
--     · Orbit11 = Fin 11：下标 0–2 是不动点、3–10 是循环；members o 是 o 号轨道的成员表，
--       取自 Transition27 的 frob27-cycle1…8（不动点是 (f0,f0,f0)、(f1,f0,f0)、(f2,f0,f0)，
--       与那里的 frob27-fixed-0/1/2 是同一批状态）；
--     · classify27 s：含 s 的轨道（查表，先到先得）；
--     · ★ classify27-correct : ∀ s → s ∈ members (classify27 s)         （穷尽）
--     · ★ classify27-unique  : 含 s 的轨道只有 classify27 s 这一条      （唯一）
--     · ★ orbit11-disjoint   : 两条轨道有公共成员 ⇒ 它们是同一条         （两两不交）
--     · ★ members-closed     : frob27 把每条轨道映到自身
--     · ★ state27-once       : 27 个列出的成员里每个状态恰出现一次（穷尽 + 无重复）
--     · ★ orbit11-length     : 不动点的轨道各 1 个成员，循环的轨道各 3 个
--     · all-members-length / orbit11-count : 成员共 27 个、轨道共 11 条（内核归约）
--     · ★ classify27-rep     : 每条轨道非空，取其代表元分类回到自己
--     · ★ members-generated : 每个成员都是代表元的 frob27 迭代（0、1 或 2 次）
--   证明方式：State27 是 27 元有限型、Orbit11 是 Fin 11。带 ★ 的全是「对全部状态（× 全部
--   下标）逐个判定」的全称命题，交给内核计算：decAllState27 / decAllFin11 + 一次 refl
--   （同 PlaneEig27.allInv-IN≡noEig 的做法）。除由唯一性直接得到的两两不交外没有推导，
--   没有手工归纳。
--
-- 诚实边界
--   · 没有给出「轨道」的抽象定义（等价关系 / 商类型）；这里是对 11 个具体集合逐一验证
--     划分性质。「frob27 的轨道恰是这 11 个」的概念性陈述不在本件。
--   · 2^11 这个数不在本件（那是 frob 不变的 Bool 函数的个数，属后续的分类层）。
--
-- 复用（先查后写）：Transition27 的 Cycle27 与 8 个循环记录、State27 的编解码与可判定相等、
--   Relation27 的 decBoolEq / isYes-holds、stdlib 的 all? / any? / allFin / filter。
-- 0 postulate / 0 hole / 0 REWRITE 规则。
module Sovereign.Logic.Orbit11 where

open import Data.Nat using (ℕ)
import Data.Nat.Properties as ℕP
open import Data.Bool using (Bool; true; if_then_else_)
open import Data.List using (List; []; _∷_; length; foldr; concatMap; filter; allFin)
open import Data.Vec using (Vec; lookup) renaming ([] to v[]; _∷_ to _v∷_)
open import Data.Fin using (Fin; zero)
open import Data.Fin.Properties using (all?; _≟_)
open import Data.Product using (_,_)
open import Function.Base using (const)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Nullary.Decidable.Core using (isYes; _→?_; _⊎?_)
open import Data.List.Relation.Unary.Any using (Any; any?; here; there)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; subst)

open import Sovereign.Logic.State27
  using (State27; st27-code; st27-decode; st27-decode-code; decEqState27)
open import Sovereign.Logic.Transition27
  using (frob27; Cycle27; f0; f1; f2;
         frob27-cycle1; frob27-cycle2; frob27-cycle3; frob27-cycle4;
         frob27-cycle5; frob27-cycle6; frob27-cycle7; frob27-cycle8)
open import Sovereign.Logic.Relation27 using (decBoolEq; isYes-holds)

--------------------------------------------------------------------------------
-- 1. 11 条轨道的成员表（数据全部取自 Transition27）
--------------------------------------------------------------------------------

Orbit11 : Set
Orbit11 = Fin 11

-- 一个循环的三个成员，按 first / second / third 排。
cycle-members : Cycle27 → List State27
cycle-members c =
  Cycle27.first c ∷ Cycle27.second c ∷ Cycle27.third c ∷ []

-- 下标 0–2：不动点；3–10：8 个循环。
cells : Vec (List State27) 11
cells =
  ((f0 , f0 , f0) ∷ []) v∷
  ((f1 , f0 , f0) ∷ []) v∷
  ((f2 , f0 , f0) ∷ []) v∷
  cycle-members frob27-cycle1 v∷
  cycle-members frob27-cycle2 v∷
  cycle-members frob27-cycle3 v∷
  cycle-members frob27-cycle4 v∷
  cycle-members frob27-cycle5 v∷
  cycle-members frob27-cycle6 v∷
  cycle-members frob27-cycle7 v∷
  cycle-members frob27-cycle8 v∷
  v[]

members : Orbit11 → List State27
members o = lookup cells o

-- 11 条轨道的全部成员，共 27 个。
all-members : List State27
all-members = concatMap members (allFin 11)

sizes : Vec ℕ 11
sizes = 1 v∷ 1 v∷ 1 v∷ 3 v∷ 3 v∷ 3 v∷ 3 v∷ 3 v∷ 3 v∷ 3 v∷ 3 v∷ v[]

orbit11-size : Orbit11 → ℕ
orbit11-size o = lookup sizes o

--------------------------------------------------------------------------------
-- 2. 成员判定与分类（都是查表）
--------------------------------------------------------------------------------

inMembers? : (s : State27) (o : Orbit11) → Dec (Any (s ≡_) (members o))
inMembers? s o = any? (decEqState27 s) (members o)

inMembers : State27 → Orbit11 → Bool
inMembers s o = isYes (inMembers? s o)

-- 先到先得：列表里第一个满足 p 的元素；都不满足时取默认值 d。
firstOr : (Orbit11 → Bool) → Orbit11 → List Orbit11 → Orbit11
firstOr p d []       = d
firstOr p d (o ∷ os) = if p o then o else firstOr p d os

-- 含 s 的轨道。默认值 zero 只在「s 不属于任何轨道」时才会被用到，
-- 而下面的 classify27-correct 证明这种情况不发生。
classify27 : State27 → Orbit11
classify27 s = firstOr (inMembers s) zero (allFin 11)

--------------------------------------------------------------------------------
-- 3. 有限型上的全称判定
--------------------------------------------------------------------------------

-- fin3ToTrit ∘ tritToFin3 的同理：st27-decode ∘ st27-code ≡ id。
coverState27 : (P : State27 → Set) → (∀ k → P (st27-decode k)) → ∀ s → P s
coverState27 P p s = subst P (st27-decode-code s) (p (st27-code s))

decAllState27 : ∀ (P : State27 → Set) → (∀ s → Dec (P s)) → Dec (∀ s → P s)
decAllState27 P P? with all? {P = λ k → P (st27-decode k)} (λ k → P? (st27-decode k))
... | yes p = yes (coverState27 P p)
... | no ¬p = no (λ q → ¬p (λ k → q (st27-decode k)))

decAllFin11 : (P : Orbit11 → Set) → (∀ o → Dec (P o)) → Dec (∀ o → P o)
decAllFin11 P P? = all? {P = P} P?

-- ℕ 上可判定相等的短名（Data.Nat.Properties 的 _≟_ 与 Fin 的 _≟_ 同名）。
≡ℕ? : (m n : ℕ) → Dec (m ≡ n)
≡ℕ? = ℕP._≟_

--------------------------------------------------------------------------------
-- 4. 划分性质（全部由内核对 27 个状态 / 11 个下标逐个计算）
--------------------------------------------------------------------------------

-- ★ 穷尽：每个状态落在它被归到的那条轨道里。
classify27-correct : ∀ s → inMembers s (classify27 s) ≡ true
classify27-correct =
  isYes-holds
    (decAllState27
      (λ s → inMembers s (classify27 s) ≡ true)
      (λ s → decBoolEq (inMembers s (classify27 s)) true))
    refl

-- ★ 唯一：含 s 的轨道只有 classify27 s 这一条。
classify27-unique : ∀ s o → inMembers s o ≡ true → o ≡ classify27 s
classify27-unique =
  isYes-holds
    (decAllState27
      (λ s → ∀ o → inMembers s o ≡ true → o ≡ classify27 s)
      (λ s →
        decAllFin11
          (λ o → inMembers s o ≡ true → o ≡ classify27 s)
          (λ o → decBoolEq (inMembers s o) true →? o ≟ classify27 s)))
    refl

-- ★ 两两不交：两条轨道有公共成员 ⇒ 是同一条。
orbit11-disjoint : ∀ o o′ s →
  inMembers s o ≡ true → inMembers s o′ ≡ true → o ≡ o′
orbit11-disjoint o o′ s h h′ =
  trans (classify27-unique s o h) (sym (classify27-unique s o′ h′))

-- ★ frob27 保持每条轨道。
members-closed : ∀ o s → inMembers s o ≡ true → inMembers (frob27 s) o ≡ true
members-closed =
  isYes-holds
    (decAllFin11
      (λ o → ∀ s → inMembers s o ≡ true → inMembers (frob27 s) o ≡ true)
      (λ o →
        decAllState27
          (λ s → inMembers s o ≡ true → inMembers (frob27 s) o ≡ true)
          (λ s → decBoolEq (inMembers s o) true →? decBoolEq (inMembers (frob27 s) o) true)))
    refl

-- ★ 27 个列出的成员里，每个状态恰出现一次（穷尽 + 无重复）。
state27-once : ∀ s → length (filter (decEqState27 s) all-members) ≡ 1
state27-once =
  isYes-holds
    (decAllState27
      (λ s → length (filter (decEqState27 s) all-members) ≡ 1)
      (λ s → ≡ℕ? (length (filter (decEqState27 s) all-members)) 1))
    refl

-- ★ 不动点的轨道各 1 个成员，循环的轨道各 3 个。
orbit11-length : ∀ o → length (members o) ≡ orbit11-size o
orbit11-length =
  isYes-holds
    (decAllFin11
      (λ o → length (members o) ≡ orbit11-size o)
      (λ o → ≡ℕ? (length (members o)) (orbit11-size o)))
    refl

-- 成员共 27 个、轨道共 11 条（内核归约）。
all-members-length : length all-members ≡ 27
all-members-length = refl

orbit11-count : length (allFin 11) ≡ 11
orbit11-count = refl

--------------------------------------------------------------------------------
-- 5. 每条轨道的代表元
--------------------------------------------------------------------------------

-- 成员表的第一个；表空时取原点（下面证明不会用到默认值）。
orbit-rep : Orbit11 → State27
orbit-rep o = foldr const (f0 , f0 , f0) (members o)

-- ★ 每条轨道非空：代表元分类回到自己所在的轨道。
classify27-rep : ∀ o → classify27 (orbit-rep o) ≡ o
classify27-rep =
  isYes-holds
    (decAllFin11
      (λ o → classify27 (orbit-rep o) ≡ o)
      (λ o → classify27 (orbit-rep o) ≟ o))
    refl

--------------------------------------------------------------------------------
-- 6. 成员都是代表元的 frob27 迭代
--------------------------------------------------------------------------------

-- s 是 o 号轨道的 0、1 或 2 次 frob27 迭代。
FrobIter27 : State27 → Orbit11 → Set
FrobIter27 s o =
  (s ≡ orbit-rep o) ⊎ (s ≡ frob27 (orbit-rep o)) ⊎ (s ≡ frob27 (frob27 (orbit-rep o)))

frobIter27? : ∀ s o → Dec (FrobIter27 s o)
frobIter27? s o =
  decEqState27 s (orbit-rep o) ⊎?
  (decEqState27 s (frob27 (orbit-rep o)) ⊎?
   decEqState27 s (frob27 (frob27 (orbit-rep o))))

-- ★ 每个成员都是代表元的 frob27 迭代（内核对 11 个下标 × 27 个状态逐个判定）。
members-generated : ∀ o s → inMembers s o ≡ true → FrobIter27 s o
members-generated =
  isYes-holds
    (decAllFin11
      (λ o → ∀ s → inMembers s o ≡ true → FrobIter27 s o)
      (λ o →
        decAllState27
          (λ s → inMembers s o ≡ true → FrobIter27 s o)
          (λ s → decBoolEq (inMembers s o) true →? frobIter27? s o)))
    refl
