{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.Reflection27
-- State27 上的反射 neg27（逐分量取负）：对合、唯一不动点、13 对反态，以及它与状态机两条转移的关系。
--
-- 数学背景
--   State27 = GF(3)³，neg27 s = −s。按宪法（docs/cross-level/constitution-amendment-v2.5-1.md §一），
--   本项目的底层是标准三进制 {0,1,2} = GF(3)；反射 neg27 就是底层自带的取负，不需要也不允许
--   另立「平衡三进制」作载体。
--
-- 本件
--   1. ★ neg27²：对合。
--   2. ★ neg27-fixed-unique：neg27 s ≡ s ⇒ s ≡ 原点（唯一不动点）。
--   3. 计数（内核对 27 个状态逐个归约）：不动点 1 个、非不动点 26 个、
--      ★ neg27-trich：非不动点的 s 与 neg27 s 恰有一个编码较小、
--      ★ neg27-lower-swap：较小的一半被 neg27 映到另一半、较小的一半 13 个（即 13 对反态）、
--      轨道（不动点 + 每对取较小者）14 个。
--   4. ★ neg27-frob：反射与 Frobenius 交换。
--   5. ★ neg27-step：反射把「第 j 坐标 +1」变成「第 j 坐标 −1」（= 连步两次）。
--
-- 诚实边界
--   · 没有做反射与「转移关系 Trans27 / 可达 Reach27」之间的一般命题（例如「反射把可达映到可达」）。
--   · 第 5 条只是坐标步进的反射关系；恒等转移显然与反射交换，没有单列。
--
-- 复用（先查后写）：TransInv27 的 origin27 / neg27 / st27-toGF-inj / st27-toGF-neg27；
--   GF27 的 negate27 / cong-triple 与等式推理组合子；Base.Trit 的 negate²；
--   Transition27 的 frob27 / stepAt27；FrobInv27 的 frob27-neg；
--   Decidable27 的 allStates27（长度 27、完备、无重复）；Orbit11 的 decAllState27；
--   Relation27 的 decBoolEq / isYes-holds。
-- 0 postulate / 0 hole / 0 REWRITE 规则。
module Sovereign.Logic.Reflection27 where

open import Data.Nat using (ℕ; _<_)
open import Data.Nat.Properties using (_<?_)
open import Data.Product using (_,_)
open import Data.Fin using (Fin; toℕ)
open import Data.Fin.Properties using (all?)
open import Data.List using (List; length; filter)
open import Data.Sum using (_⊎_)
open import Relation.Nullary.Decidable.Core using (_⊎?_)
open import Relation.Nullary using (Dec; no; ¬_)
open import Relation.Nullary.Decidable.Core using (_→?_; _⊎?_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; subst)
open import Data.Empty using (⊥)

open import Sovereign.Base.Trit using (negate²)
open import Sovereign.Algebra.FieldTower.GF27
  using (GF27; negate27; cong-triple; begin_; _≡⟨_⟩_; _∎)
open import Sovereign.Logic.State27 using (State27; st27-code; decEqState27; st27-toGF)
open import Sovereign.Logic.Decidable27 using (allStates27)
open import Sovereign.Logic.Transition27 using (frob27; stepAt27)
open import Sovereign.Logic.Relation27 using (isYes-holds)
open import Sovereign.Logic.Orbit11 using (decAllState27)
open import Sovereign.Logic.TransInv27
  using (origin27; neg27; st27-toGF-inj; st27-toGF-neg27)
open import Sovereign.Logic.FrobInv27 using (frob27-neg)

--------------------------------------------------------------------------------
-- 1. 对合
--------------------------------------------------------------------------------

-- GF27 侧：逐分量用 Trit 的 negate²（按名字检索，GF27 里没有这条）。
negate27² : ∀ x → negate27 (negate27 x) ≡ x
negate27² (a , b , c) = cong-triple (negate² a) (negate² b) (negate² c)

-- ★ 反射是对合。
neg27² : ∀ s → neg27 (neg27 s) ≡ s
neg27² s = st27-toGF-inj (neg27 (neg27 s)) s (
  begin
    st27-toGF (neg27 (neg27 s))
  ≡⟨ st27-toGF-neg27 (neg27 s) ⟩
    negate27 (st27-toGF (neg27 s))
  ≡⟨ cong negate27 (st27-toGF-neg27 s) ⟩
    negate27 (negate27 (st27-toGF s))
  ≡⟨ negate27² (st27-toGF s) ⟩
    st27-toGF s
  ∎)

--------------------------------------------------------------------------------
-- 2. 唯一不动点
--------------------------------------------------------------------------------

-- ★ 只有原点是反射的不动点（内核对 27 个状态逐个判定）。
neg27-fixed-unique : ∀ s → neg27 s ≡ s → s ≡ origin27
neg27-fixed-unique =
  isYes-holds
    (decAllState27
      (λ s → neg27 s ≡ s → s ≡ origin27)
      (λ s → decEqState27 (neg27 s) s →? decEqState27 s origin27))
    refl

--------------------------------------------------------------------------------
-- 3. 计数：1 个不动点、13 对反态、14 条轨道
--------------------------------------------------------------------------------

-- 可判定的两个谓词（stdlib 的 filter 吃可判定谓词）。
-- 是否不动点。
neg27-fixed? : (s : State27) → Dec (neg27 s ≡ s)
neg27-fixed? s = decEqState27 (neg27 s) s

-- 是否在「编码较小的一半」：s 的编码小于 neg27 s 的编码。
neg27-lower? : (s : State27) → Dec (toℕ (st27-code s) < toℕ (st27-code (neg27 s)))
neg27-lower? s = toℕ (st27-code s) <? toℕ (st27-code (neg27 s))

-- neg27-lower? (neg27 s) 换成关于 s 的形式：neg27 (neg27 s) 与 s 只命题相等（对合），要经 subst。
neg27-upper? : (s : State27) → Dec (toℕ (st27-code (neg27 s)) < toℕ (st27-code s))
neg27-upper? s =
  subst (λ t → Dec (toℕ (st27-code (neg27 s)) < toℕ (st27-code t)))
        (neg27² s) (neg27-lower? (neg27 s))

-- 四张表（都是 allStates27 的子表）。
neg27-fixed-list : List State27
neg27-fixed-list = filter neg27-fixed? allStates27

neg27-nonfixed-list : List State27
neg27-nonfixed-list = filter (λ s → neg27-fixed? s →? no (λ (x : ⊥) → x)) allStates27

neg27-lower-list : List State27
neg27-lower-list = filter neg27-lower? allStates27

-- 轨道代表元：不动点 + 每对取编码较小者。
neg27-rep-list : List State27
neg27-rep-list = filter (λ s → neg27-fixed? s ⊎? neg27-lower? s) allStates27

-- 不动点 1 个、非不动点 26 个（内核计数）。
neg27-fixed-count : length neg27-fixed-list ≡ 1
neg27-fixed-count = refl

neg27-nonfixed-count : length neg27-nonfixed-list ≡ 26
neg27-nonfixed-count = refl

-- ★ 每个状态三选一：不动；s 较小；neg27 s 较小（内核对 27 个状态逐个判定）。
neg27-trich : ∀ s →
  (neg27 s ≡ s) ⊎
  (toℕ (st27-code s) < toℕ (st27-code (neg27 s))) ⊎
  (toℕ (st27-code (neg27 s)) < toℕ (st27-code s))
neg27-trich =
  isYes-holds
    (decAllState27
      (λ s →
        (neg27 s ≡ s) ⊎
        (toℕ (st27-code s) < toℕ (st27-code (neg27 s))) ⊎
        (toℕ (st27-code (neg27 s)) < toℕ (st27-code s)))
      (λ s → neg27-fixed? s ⊎? (neg27-lower? s ⊎? neg27-upper? s)))
    refl

-- ★ 较小的一半被反射映到另一半：所以每一对反态恰有一个成员算「较小」
--   （配合 neg27-trich：不在较小一半的非不动点，其反态在较小一半）。
neg27-lower-swap : ∀ s →
  toℕ (st27-code s) < toℕ (st27-code (neg27 s)) →
  ¬ (toℕ (st27-code (neg27 s)) < toℕ (st27-code s))
neg27-lower-swap =
  isYes-holds
    (decAllState27
      (λ s →
        toℕ (st27-code s) < toℕ (st27-code (neg27 s)) →
        ¬ (toℕ (st27-code (neg27 s)) < toℕ (st27-code s)))
      (λ s → neg27-lower? s →? (neg27-upper? s →? no (λ (x : ⊥) → x))))
    refl

-- 较小的一半 13 个：即 13 对反态（内核计数）。
neg27-pair-count : length neg27-lower-list ≡ 13
neg27-pair-count = refl

-- 轨道 14 条（内核计数）。
neg27-orbit-count : length neg27-rep-list ≡ 14
neg27-orbit-count = refl

--------------------------------------------------------------------------------
-- 4. 反射与 Frobenius
--------------------------------------------------------------------------------

-- ★ 反射与 Frobenius 交换（FrobInv27 的 frob27-neg 反过来写）。
neg27-frob : ∀ s → neg27 (frob27 s) ≡ frob27 (neg27 s)
neg27-frob s = sym (frob27-neg s)

--------------------------------------------------------------------------------
-- 5. 反射与坐标步进
--------------------------------------------------------------------------------

-- ★ 反射把「第 j 坐标 +1」变成「第 j 坐标 −1」，而 −1 就是连步两次
--   （内核对 3 × 27 个 (j, s) 逐个判定）。
neg27-step : ∀ j s → neg27 (stepAt27 j s) ≡ stepAt27 j (stepAt27 j (neg27 s))
neg27-step =
  isYes-holds
    (all? λ j →
      decAllState27
        (λ s → neg27 (stepAt27 j s) ≡ stepAt27 j (stepAt27 j (neg27 s)))
        (λ s → decEqState27 (neg27 (stepAt27 j s)) (stepAt27 j (stepAt27 j (neg27 s)))))
    refl
