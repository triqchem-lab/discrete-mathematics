{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Application.Problems.RH.EigenPowerNorm
-- 本征值幂的推广：E2 / E6 / E2-9 的 α 在一切 n 上满足迹递推与范数恒等式。
--
-- 数学背景：WeilRigidity 里 E2 / E6 只有 n = 1、E2-9 / E6-9 只有 n = 2 的闭实例（weil-norm-E2 等，全是 refl）；
-- WitnessViaFrobenius（M4）的幂定理 trace-pow / norm-pow 对任意 α ∈ Z[ω] 成立，落到具体曲线的只有 n = 1 的实例
-- （wvf-norm-E2 / weil-norm-E2-from-alpha 等）；「一个具体的 α 在一切 n 上」只做了 E1（π = √−3：pow-even /
-- pow-odd / norm-alphaPow）。本模块不新增数学，只做推广——把「一切 n」也给 E2 / E6 / E2-9：
--   · t-rec (N α) (tr α) n = tr(αⁿ⁺¹)：把 M4 的结论拆掉 wvf-re 包装（★ ep-t-rec-trace）；
--   · αⁿ 的范数：N α = 3 的 α（E2 / E6）给 3ⁿ，N α = 9 的 α（E2-9）给 9ⁿ = 3²ⁿ（★ ep-pow9）；
--   · 见证与范数恒等式对任意 q 成立（★ ep-weil-norm-gen / ★ ep-witness-from-norm），不必是 3ⁿ；
--   · ★ E2 / E6 / E2-9 在一切 n 上的范数恒等式（ep-weil-norm-E2 / E6 / E2-9）与迹递推实例。
--
-- 既有件只引用、不修改：WeilRigidity（alpha-E* / t1-E* / t2-E*）、WitnessViaFrobenius（M4）、
-- DiscriminantMatch（four-norm / traceᵉ / imᵉ）、NewtonIdentity（powℤ）、NoNormPrelude（pow3 / dub / dub-suc）。
--
-- 本件（0 postulate / 0 条 REWRITE 规则；--rewriting 旗标由 Eisenstein / BSD_L3 传染，本模块无规则）：
--   辅助引理一律带 ep- 前缀，★ 定理不带前缀。
--   §1 ★ ep-pow9（9ⁿ = 3²ⁿ）
--   §2 ★ ep-t-rec-trace 与三条实例 ep-t-rec-E2 / E6 / E2-9
--   §3 αⁿ 的范数：ep-norm-pow3、ep-norm-pow-E2 / E6 / E2-9
--   §4 ★ ep-weil-norm-gen、★ ep-witness-from-norm，与 ep-weil-norm-E2 / E6 / E2-9
--   §5 闭链：ep-alpha-E6-sq / ep-alpha-E6-cube / ep-alpha-E2-sq-unit
--
-- 诚实边界：
--   · [直觉·未验证]「这三条曲线的 Frobenius 本征值就是 WeilRigidity 里的这些 α」——本库没有「曲线的 Frobenius
--     本征值」这个对象，这只是 WeilRigidity 头注的口径；本模块只对这些 α 陈述。
--   · M4 的 weil-norm-from-alpha 要求范数形如 + (pow3 n)（q 是 3 的幂）；本模块的 ★ ep-weil-norm-gen /
--     ★ ep-witness-from-norm 把这个限制摘掉（q 任意）。E6-9 没有单独的条目：WeilRigidity 里 alpha-E6-9 与
--     alpha-E2-9 是同一个元素 eis (+ 3) (+ 3)，§5 的 ep-alpha-E6-sq 给出它就是 α₆²。
--   · αⁿ 的闭式（像 E1 的 M4.pow-even / pow-odd 那样）没有做；「tₙ / sₙ 满足 Hasse 界」也没有做。

module Sovereign.Application.Problems.RH.EigenPowerNorm where

open import Data.Nat using (ℕ; zero; suc; _+_; _*_)
import Data.Nat.Properties as ℕp
open import Data.Integer using (ℤ; +_; -[1+_]; 0ℤ)
import Data.Integer as ℤm
import Data.Integer.Properties as ℤp
open import Data.Product using (∃₂; _,_)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open ≡-Reasoning
import Sovereign.Foundation.Eisenstein as E
import Sovereign.Algebra.RingTheory.NewtonIdentity as N2
import Sovereign.Algebra.RingTheory.DiscriminantMatch as D
import Sovereign.Application.Problems.BSD.BSD_L3 as B
import Sovereign.Application.Problems.RH.WeilRigidity as WR
import Sovereign.Application.Problems.RH.NoNormT0Even as N
open N.NoNormPrelude using (pow3; dub; dub-suc)
import Sovereign.Application.Problems.RH.WitnessViaFrobenius as M4

--------------------------------------------------------------------------------
-- §1 9ⁿ = 3²ⁿ（ℤ 上）
--------------------------------------------------------------------------------

-- ★ powℤ n 9 = + (pow3 (dub n))
ep-pow9 : ∀ n → N2.powℤ n (ℤm.+ 9) ≡ ℤm.+ (pow3 (dub n))
ep-pow9 zero = refl
ep-pow9 (suc n) = begin
    N2.powℤ (suc n) (ℤm.+ 9)
      ≡⟨⟩
    (ℤm.+ 9) ℤm.* N2.powℤ n (ℤm.+ 9)
      ≡⟨ cong (λ z → (ℤm.+ 9) ℤm.* z) (ep-pow9 n) ⟩
    (ℤm.+ 9) ℤm.* ℤm.+ (pow3 (dub n))
      ≡⟨ sym (ℤp.pos-* 9 (pow3 (dub n))) ⟩
    ℤm.+ (9 * pow3 (dub n))
      ≡⟨ cong (λ z → ℤm.+ z) (ℕp.*-assoc 3 3 (pow3 (dub n))) ⟩
    ℤm.+ (3 * (3 * pow3 (dub n)))
      ≡⟨⟩
    ℤm.+ (pow3 (suc (suc (dub n))))
      ≡⟨ cong (λ z → ℤm.+ (pow3 z)) (sym (dub-suc n)) ⟩
    ℤm.+ (pow3 (dub (suc n)))
      ∎

--------------------------------------------------------------------------------
-- §2 迹递推 = 本征值幂的迹
--------------------------------------------------------------------------------

-- ★ M4.trace-pow 拆掉 wvf-re 包装：t-rec (N α) (tr α) n = tr(αⁿ⁺¹)
ep-t-rec-trace : ∀ α n → B.t-rec (E.normᵉ α) (D.traceᵉ α) n ≡ D.traceᵉ (M4.powᵉ (suc n) α)
ep-t-rec-trace α n = M4.wvf-re-inj (M4.trace-pow α n)

-- E2：t₁ = −3，q = 3
ep-t-rec-E2 : ∀ n → B.t-rec (ℤm.+ 3) WR.t1-E2 n ≡ D.traceᵉ (M4.powᵉ (suc n) WR.alpha-E2)
ep-t-rec-E2 n = ep-t-rec-trace WR.alpha-E2 n

-- E6：t₁ = +3，q = 3
ep-t-rec-E6 : ∀ n → B.t-rec (ℤm.+ 3) WR.t1-E6 n ≡ D.traceᵉ (M4.powᵉ (suc n) WR.alpha-E6)
ep-t-rec-E6 n = ep-t-rec-trace WR.alpha-E6 n

-- E2-9：迹是 E2 的 t₂ = 3，q = 9
ep-t-rec-E2-9 : ∀ n → B.t-rec (ℤm.+ 9) WR.t2-E2 n ≡ D.traceᵉ (M4.powᵉ (suc n) WR.alpha-E2-9)
ep-t-rec-E2-9 n = ep-t-rec-trace WR.alpha-E2-9 n

--------------------------------------------------------------------------------
-- §3 αⁿ 的范数
--------------------------------------------------------------------------------

-- N α = 3 ⟹ N(αⁿ) = 3ⁿ
ep-norm-pow3 : ∀ α → E.normᵉ α ≡ ℤm.+ 3 → ∀ n → E.normᵉ (M4.powᵉ n α) ≡ ℤm.+ (pow3 n)
ep-norm-pow3 α h n =
  trans (M4.norm-pow n α) (trans (cong (λ z → N2.powℤ n z) h) (M4.wvf-P-pow3 n))

ep-norm-pow-E2 : ∀ n → E.normᵉ (M4.powᵉ n WR.alpha-E2) ≡ ℤm.+ (pow3 n)
ep-norm-pow-E2 = ep-norm-pow3 WR.alpha-E2 M4.wvf-norm-E2

ep-norm-pow-E6 : ∀ n → E.normᵉ (M4.powᵉ n WR.alpha-E6) ≡ ℤm.+ (pow3 n)
ep-norm-pow-E6 = ep-norm-pow3 WR.alpha-E6 M4.wvf-norm-E6

-- N = 9：9ⁿ = 3²ⁿ
ep-norm-pow-E2-9 : ∀ n → E.normᵉ (M4.powᵉ n WR.alpha-E2-9) ≡ ℤm.+ (pow3 (dub n))
ep-norm-pow-E2-9 n =
  trans (M4.norm-pow n WR.alpha-E2-9)
       (trans (cong (λ z → N2.powℤ n z) M4.wvf-norm-E2-9) (ep-pow9 n))

--------------------------------------------------------------------------------
-- §4 范数恒等式与见证（q 任意）
--------------------------------------------------------------------------------

-- ★ t² + 3s² = 4q：q 不必是 3ⁿ（M4.weil-norm-from-alpha 的推广）
ep-weil-norm-gen : ∀ α q t s → E.normᵉ α ≡ q → D.traceᵉ α ≡ t → D.imᵉ α ≡ s →
  t ℤm.* t ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s) ≡ (ℤm.+ 4) ℤm.* q
ep-weil-norm-gen α q t s hn ht hs =
  trans (sym (cong₂ (λ u v → u ℤm.* u ℤm.+ (ℤm.+ 3) ℤm.* (v ℤm.* v)) ht hs))
       (trans (sym (D.four-norm α)) (cong (λ z → (ℤm.+ 4) ℤm.* z) hn))

-- ★ 任意 N α = q 的 α = a + bω 给出 t = tr α、s = im α（M4.witnessFromAlpha 的推广）
ep-witness-from-norm : ∀ α q → E.normᵉ α ≡ q →
  ∃₂ λ t s → t ℤm.* t ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s) ≡ (ℤm.+ 4) ℤm.* q
ep-witness-from-norm α q h =
  D.traceᵉ α , D.imᵉ α , trans (sym (D.four-norm α)) (cong (λ z → (ℤm.+ 4) ℤm.* z) h)

-- ★ E2：N = 3 的曲线，一切 n
ep-weil-norm-E2 : ∀ n t s → D.traceᵉ (M4.powᵉ n WR.alpha-E2) ≡ t → D.imᵉ (M4.powᵉ n WR.alpha-E2) ≡ s →
  t ℤm.* t ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s) ≡ (ℤm.+ 4) ℤm.* ℤm.+ (pow3 n)
ep-weil-norm-E2 n t s ht hs =
  ep-weil-norm-gen (M4.powᵉ n WR.alpha-E2) (ℤm.+ (pow3 n)) t s (ep-norm-pow-E2 n) ht hs

-- ★ E6：N = 3 的曲线，一切 n
ep-weil-norm-E6 : ∀ n t s → D.traceᵉ (M4.powᵉ n WR.alpha-E6) ≡ t → D.imᵉ (M4.powᵉ n WR.alpha-E6) ≡ s →
  t ℤm.* t ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s) ≡ (ℤm.+ 4) ℤm.* ℤm.+ (pow3 n)
ep-weil-norm-E6 n t s ht hs =
  ep-weil-norm-gen (M4.powᵉ n WR.alpha-E6) (ℤm.+ (pow3 n)) t s (ep-norm-pow-E6 n) ht hs

-- ★ E2-9：N = 9，一切 n，右边是 4·3²ⁿ
ep-weil-norm-E2-9 : ∀ n t s → D.traceᵉ (M4.powᵉ n WR.alpha-E2-9) ≡ t →
  D.imᵉ (M4.powᵉ n WR.alpha-E2-9) ≡ s →
  t ℤm.* t ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s) ≡ (ℤm.+ 4) ℤm.* ℤm.+ (pow3 (dub n))
ep-weil-norm-E2-9 n t s ht hs =
  ep-weil-norm-gen (M4.powᵉ n WR.alpha-E2-9) (ℤm.+ (pow3 (dub n))) t s (ep-norm-pow-E2-9 n) ht hs

--------------------------------------------------------------------------------
-- §5 闭链（三个 α 之间的关系）
--------------------------------------------------------------------------------

-- α₆² = 3 + 3ω
ep-alpha-E6-sq : WR.alpha-E6 E.*ᵉ WR.alpha-E6 ≡ WR.alpha-E2-9
ep-alpha-E6-sq = refl

-- α₆³ = 3 + 6ω = 3·π（π = √−3 = alpha-E1）
ep-alpha-E6-cube : (WR.alpha-E6 E.*ᵉ WR.alpha-E6) E.*ᵉ WR.alpha-E6 ≡ E.eis (ℤm.+ 3) E.0ℤ E.*ᵉ WR.alpha-E1
ep-alpha-E6-cube = refl

-- α₂² = −3ω；再乘单位 ω 才是 alpha-E2-9 = 3 + 3ω（两者只差一个单位）
ep-alpha-E2-sq-unit : WR.alpha-E2 E.*ᵉ WR.alpha-E2 E.*ᵉ E.eis E.0ℤ (ℤm.+ 1) ≡ WR.alpha-E2-9
ep-alpha-E2-sq-unit = refl
