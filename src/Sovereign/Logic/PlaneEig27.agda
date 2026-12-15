{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.PlaneEig27
-- span{I, N} 全可逆 ⟺ N 没有 F₃ 特征值（N₁₁ = 0 的补空间上），以及由此得到的第二个计数。
--
-- 数学背景
--   全可逆平面 = span{I, N} 的 8 个非零元全可逆（Logic.MatrixEnum27.allInv-IN）；
--   「没有 F₃ 特征值」= det(N − rI) ≠ 0，r = 0, 1, 2（Logic.OrbitCount27.noEig）。
--   ★ allInv-IN≡noEig : ∀ q r s t u v w x → allInv-IN … ≡ noEig T₀ …
--   证明方式：Trit 上的全称判定 decAllTrit（同 Relation27.decAll27 的做法）套 8 层，
--   内核对全部 3⁸ = 6,561 个补空间元素逐个算出两边相等（一次 refl）。
--   [直觉·未进内核：为什么成立——8 个非零元 a·I + b·N 里 I、2I 恒可逆，2N、2(I+N)、2(2I+N)
--    各与 N、I+N、2I+N 只差数乘 2，行列式差因子 2³ = 2，可逆性不变。要进内核需补 det₃ 的
--    行齐次引理（TritSolver 可证「某一行乘变量 c」，库里现在没有）。]
--
-- 推论
--   · eigRepCount（规范代表元 ∧ 无特征值的 N 的个数）≡ planeRepCount ≡ 576：
--     前一半由 sumℕ-cong 逐层搬运，后一半另有一次独立的内核枚举（与 MatrixEnum27 的判据不同）。
--
-- 诚实边界
--   · 「规范代表元 ↔ 过 I 的 2 维子空间」仍不在内核（见 MatrixEnum27 头注）。
--   · 等价只对 N₁₁ = 0 的 N 陈述（allInv-IN 的定义域）。
--
-- 复用（先查后写）：Relation27.decBoolEq / isYes-holds；TensorRankSparseLawsGF3.sumℕ-cong；
--   Base.Trit.fin3ToTrit / tritToFin3 / tr-to-f3-to-tr；OrbitCount27.noEig；
--   MatrixEnum27.allInv-IN / canonRep / goodRep / planeRepCount。
-- 0 postulate / 0 hole / 0 REWRITE 规则。
module Sovereign.Logic.PlaneEig27 where

open import Data.Nat using (ℕ)
open import Data.Bool using (Bool; _∧_)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (all?)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable.Core using (isYes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; subst)

open import Sovereign.Base.Trit
  using (Trit; T₀; fin3ToTrit; tritToFin3; tr-to-f3-to-tr)
open import Sovereign.Synthesis.NumberTheory.HammingMetric using (bool→ℕ)
open import Sovereign.Algebra.LinearAlgebra.TensorRankCircuitGF3 using (sumℕ)
open import Sovereign.Algebra.LinearAlgebra.TensorRankSparseLawsGF3 using (sumℕ-cong)
open import Sovereign.Logic.Relation27 using (decBoolEq; isYes-holds)
open import Sovereign.Logic.OrbitCount27 using (noEig)
open import Sovereign.Logic.MatrixEnum27
  using (allInv-IN; canonRep; goodRep; planeRepCount)

--------------------------------------------------------------------------------
-- 1. Trit 上的全称判定（3 个取值；同 Relation27.decAll27 的做法）
--------------------------------------------------------------------------------

-- fin3ToTrit ∘ tritToFin3 ≡ id，所以「对 3 个 Fin 取值成立」蕴含「对全部 Trit 成立」。
coverTrit : (P : Trit → Set) → (∀ k → P (fin3ToTrit k)) → ∀ a → P a
coverTrit P p a = subst P (tr-to-f3-to-tr a) (p (tritToFin3 a))

decAllTrit : ∀ (P : Trit → Set) → (∀ a → Dec (P a)) → Dec (∀ a → P a)
decAllTrit P P? with all? {P = λ k → P (fin3ToTrit k)} (λ k → P? (fin3ToTrit k))
... | yes p = yes (coverTrit P p)
... | no ¬p = no (λ q → ¬p (λ k → q (fin3ToTrit k)))

-- 8 层嵌套。
decAllTrit⁸ :
  (P : Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Set) →
  (∀ q r s t u v w x → Dec (P q r s t u v w x)) →
  Dec (∀ q r s t u v w x → P q r s t u v w x)
decAllTrit⁸ P P? =
  decAllTrit (λ q → ∀ (r s t u v w x : Trit) → P q r s t u v w x)
    (λ q →
  decAllTrit (λ r → ∀ (s t u v w x : Trit) → P q r s t u v w x)
    (λ r →
  decAllTrit (λ s → ∀ (t u v w x : Trit) → P q r s t u v w x)
    (λ s →
  decAllTrit (λ t → ∀ (u v w x : Trit) → P q r s t u v w x)
    (λ t →
  decAllTrit (λ u → ∀ (v w x : Trit) → P q r s t u v w x)
    (λ u →
  decAllTrit (λ v → ∀ (w x : Trit) → P q r s t u v w x)
    (λ v →
  decAllTrit (λ w → ∀ (x : Trit) → P q r s t u v w x)
    (λ w →
  decAllTrit (λ x → P q r s t u v w x)
    (λ x → P? q r s t u v w x))))))))

--------------------------------------------------------------------------------
-- 2. 全可逆 ⟺ 无特征值（N₁₁ = 0）
--------------------------------------------------------------------------------

eigAgree : Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Set
eigAgree q r s t u v w x =
  allInv-IN q r s t u v w x ≡ noEig T₀ q r s t u v w x

eigAgree? : ∀ q r s t u v w x → Dec (eigAgree q r s t u v w x)
eigAgree? q r s t u v w x =
  decBoolEq (allInv-IN q r s t u v w x) (noEig T₀ q r s t u v w x)

-- ★ span{I,N} 全可逆 ⟺ N 没有 F₃ 特征值。内核对 3⁸ = 6,561 个 N 逐个判定，全部相等。
allInv-IN≡noEig : ∀ q r s t u v w x → eigAgree q r s t u v w x
allInv-IN≡noEig = isYes-holds (decAllTrit⁸ eigAgree eigAgree?) refl

--------------------------------------------------------------------------------
-- 3. 第二个计数：规范代表元 ∧ 无特征值
--------------------------------------------------------------------------------

eigRep : Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Bool
eigRep q r s t u v w x = canonRep q r s t u v w x ∧ noEig T₀ q r s t u v w x

-- 8 重求和（与 MatrixEnum27.planeRepCount 的枚举结构逐层相同）。
sumTrit₈ : (Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → ℕ) → ℕ
sumTrit₈ f =
  sumℕ {3} (λ q →
  sumℕ {3} (λ r →
  sumℕ {3} (λ s →
  sumℕ {3} (λ t →
  sumℕ {3} (λ u →
  sumℕ {3} (λ v →
  sumℕ {3} (λ w →
  sumℕ {3} (λ x →
    f (fin3ToTrit q) (fin3ToTrit r) (fin3ToTrit s) (fin3ToTrit t)
      (fin3ToTrit u) (fin3ToTrit v) (fin3ToTrit w) (fin3ToTrit x)))))))))

eigRepCount : ℕ
eigRepCount = sumTrit₈ (λ q r s t u v w x → bool→ℕ (eigRep q r s t u v w x))

-- 内核逐项归约：恰 576 个（与 planeRepCount 判据不同的一次独立枚举）。
eigRepCount-576 : eigRepCount ≡ 576
eigRepCount-576 = refl

sumTrit₈-cong :
  (f g : Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → ℕ) →
  (∀ q r s t u v w x → f q r s t u v w x ≡ g q r s t u v w x) →
  sumTrit₈ f ≡ sumTrit₈ g
sumTrit₈-cong f g h =
  sumℕ-cong _ _ (λ q →
  sumℕ-cong _ _ (λ r →
  sumℕ-cong _ _ (λ s →
  sumℕ-cong _ _ (λ t →
  sumℕ-cong _ _ (λ u →
  sumℕ-cong _ _ (λ v →
  sumℕ-cong _ _ (λ w →
  sumℕ-cong _ _ (λ x →
    h (fin3ToTrit q) (fin3ToTrit r) (fin3ToTrit s) (fin3ToTrit t)
      (fin3ToTrit u) (fin3ToTrit v) (fin3ToTrit w) (fin3ToTrit x)))))))))

-- 两个判据逐点相同。
goodRep≡eigRep : ∀ q r s t u v w x →
  goodRep q r s t u v w x ≡ eigRep q r s t u v w x
goodRep≡eigRep q r s t u v w x =
  cong (λ z → canonRep q r s t u v w x ∧ z) (allInv-IN≡noEig q r s t u v w x)

-- 两个计数相同：左边由上一条逐层搬运，右边 planeRepCount 是 MatrixEnum27 的定义。
eigRepCount≡planeRepCount : eigRepCount ≡ planeRepCount
eigRepCount≡planeRepCount =
  sumTrit₈-cong
    (λ q r s t u v w x → bool→ℕ (eigRep q r s t u v w x))
    (λ q r s t u v w x → bool→ℕ (goodRep q r s t u v w x))
    (λ q r s t u v w x → cong bool→ℕ (sym (goodRep≡eigRep q r s t u v w x)))
