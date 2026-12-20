{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Application.Problems.RH.BoundaryFrobenius
-- 方法论链的边界：迹递推 / 判别式匹配 / 见证这套代数在 t = 0、偶扩张处失效。
--
-- 数学背景：链上的每一步都要求 Z[ω] 里有一个范数 3ⁿ 的本征值 π（NewtonIdentity →
--   DiscriminantMatch → WitnessViaFrobenius）。t = 0 时范数方程退化成 3s² = 4·3ⁿ；
--   n = 2m + 2 时 3-adic 赋值一奇一偶，无整数解——所以 Z[ω] 里没有范数 3^(2m+2)、迹 0 的元素
--   （no-trace-zero-Zomega），判别式 Δ = −4·3^(2m+2) 也匹配不上任何 −3s²（disc-not-match-t0）。
--   这是 Weil 刚性形式在 Z[ω] 里的适用域边界。NoNormT0Even 头注把这类现象叫「投影域失配」。
--   [直觉·未验证] 那类曲线的本征值落在 ℚ(i)：本库没有「曲线的 Frobenius 本征值」这个对象，
--   这句没法陈述成定理；能陈述、已证的是它的整数环影子——见 BoundarySquare：
--   迹 0 的 x 满足 x² = −N x（★ trace-zero-square），−9ᵏ 在 ℤ[i] 里是平方、在 Z[ω] 里不是平方。
--   本模块的定理只到「Z[ω] 里不存在」为止。
--
-- 既有件只引用、不修改：NoNormT0Even.no-norm-t0-even（自包含的 ℤ 层主定理）、
--   NoNormPrelude.¬tri-suc、DiscriminantMatch.four-norm / pos*pos / neg*neg / disc-match←。
--   NoNormT0Even 自带一套极简 ℤ（构造子同形、乘法自定义），与标准库 Data.Integer.ℤ 不是同一个类型；
--   §1 的 toN / toN-mul 是这两个 ℤ 之间的桥（库内原先没有，这里补的是真证明，不是公理）。
--
-- 本件（0 postulate / 0 条 REWRITE 规则；--rewriting 旗标由 Eisenstein 传染，本模块无规则）：
--   §1 桥：toN / bridge / toN-mul
--   §2 ★ no-t0even-ℤ（3s² = 4·3^(2m+2) 无解，Data.Integer 口径）/
--         ★ disc-not-match-t0（Δ = −4·3^(2m+2) 匹配不上 −3s²；m = 0 即 DiscriminantMatch.disc-not-match-q9）
--   §3 ★ no-trace-zero-Zomega（Z[ω] 里没有范数 3^(2m+2)、迹 0 的元素）/ trace-zero-key /
--         no-t0-n0-ℕ / no-t0-n0-ℤ / no-trace-zero-n0（n = 0 一档）
--
-- 诚实边界：
--   · §3 停在「Z[ω] 里不存在」。ℚ(i) 在本库里没有做成域；整数环 ℤ[i] 是库内既有件
--     Foundation/Gaussian。（2026-12-20 更正：这两行原先写「库内没有现成件 [待后续]」，
--     是没查就下的否定断言，错。）平方件 −9ᵏ 见 BoundarySquare；本模块不声称任何关于 ℚ(i) 的话。
--   · 奇数 n 不在边界内：n = 1 时 (t, s) = (0, 2) 有解，π = 1 + 2ω（WeilRigidity.alpha-E1，
--     见 WitnessViaFrobenius.frobα）。本模块没有任何「奇数 n 无解」的定理。

module Sovereign.Application.Problems.RH.BoundaryFrobenius where

open import Data.Nat using (ℕ; zero; suc; _+_; _*_)
import Data.Nat.Properties as ℕp
open import Data.Integer using (ℤ; +_; -[1+_]; 0ℤ)
import Data.Integer as ℤm
import Data.Integer.Properties as ℤp
open import Relation.Nullary using (¬_)
open import Data.Product using (_×_; _,_; ∃; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using
  (_≡_; _≢_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open ≡-Reasoning
import Data.Nat.Solver as ℕS
open ℕS.+-*-Solver
  using (_:=_; _:+_; _:*_) renaming (con to conₙ; solve to solveₙ)
import Sovereign.Foundation.Eisenstein as E
import Sovereign.Algebra.RingTheory.DiscriminantMatch as D
import Sovereign.Application.Problems.RH.NoNormT0Even as N
open N.NoNormPrelude using (pow3; dub; ¬tri-suc) renaming (_,_ to _,N_)

--------------------------------------------------------------------------------
-- §1 两个 ℤ 之间的桥：Data.Integer.ℤ → NoNormT0Even 的 ℤ
--------------------------------------------------------------------------------

toN : ℤ → N.ℤ
toN (+ n)        = N.+ n
toN (-[1+ n ])   = N.-[1+ n ]

-- 桥方程（ℕ）：b + a·(b+1) = a + (a+1)·b，两边都是 a + b + ab
bridge : ∀ a b → b + a * suc b ≡ a + suc a * b
bridge a b =
  solveₙ 2 (λ x y → y :+ x :* (conₙ 1 :+ y) := x :+ (conₙ 1 :+ x) :* y) refl a b

-- ★ toN 保乘法（NoNormT0Even 的 _*ℤ_ 对四个符号组合各有一条定义等式）
toN-mul : ∀ x y → toN (x ℤm.* y) ≡ toN x N.*ℤ toN y
toN-mul (+ n) (+ m) =
  cong toN (sym (ℤp.pos-* n m))
toN-mul (+ zero) (-[1+ b ]) =
  cong toN (trans (sym (ℤp.neg-distribʳ-* (+ zero) (+ suc b)))
            (cong (λ z → ℤm.- z) (ℤp.pos-* zero (suc b))))
toN-mul (+ suc a) (-[1+ b ]) =
  cong toN (trans (sym (ℤp.neg-distribʳ-* (+ suc a) (+ suc b)))
            (trans (cong (λ z → ℤm.- z) (ℤp.pos-* (suc a) (suc b)))
                   (cong (λ z → ℤm.- (+ suc z)) (bridge a b))))
-- 这一档单独写：suc a · 0 对变元 a 不归约，(suc a)·0 的范式 Sign.+ ◃ (a·0) 与 + (a·0) 不定义等价，
-- 所以 pos-* 的实例必须先落成带签名的具名引理，再 cong（直接内联时内核会把它整个展开）。
toN-mul (-[1+ a ]) (+ zero) = cong toN (begin
    (-[1+ a ]) ℤm.* (ℤm.+ zero)
      ≡˘⟨ ℤp.neg-distribˡ-* (ℤm.+ suc a) (ℤm.+ zero) ⟩
    ℤm.- ((ℤm.+ suc a) ℤm.* (ℤm.+ zero))
      ≡⟨ cong ℤm.-_ (sym e) ⟩
    ℤm.- (ℤm.+ (suc a * zero))
      ≡⟨ cong (λ z → ℤm.- (ℤm.+ z)) (ℕp.*-zeroʳ (suc a)) ⟩
    ℤm.- (ℤm.+ zero)
      ∎)
  where
  e : ℤm.+ (suc a * zero) ≡ (ℤm.+ suc a) ℤm.* (ℤm.+ zero)
  e = ℤp.pos-* (suc a) zero
toN-mul (-[1+ a ]) (+ suc b) =
  cong toN (trans (sym (ℤp.neg-distribˡ-* (+ suc a) (+ suc b)))
            (trans (cong (λ z → ℤm.- z) (ℤp.pos-* (suc a) (suc b)))
                   (cong (λ z → ℤm.- (ℤm.+ suc z)) (bridge a b))))
toN-mul (-[1+ a ]) (-[1+ b ]) =
  cong toN (trans (sym (ℤp.neg-distribˡ-* (+ suc a) (-[1+ b ])))
            (trans (cong (λ z → ℤm.- z) (ℤp.neg-distribʳ-* (+ suc a) (+ suc b)))
                   (trans (cong (λ z → ℤm.- (ℤm.- z)) (ℤp.pos-* (suc a) (suc b)))
                          (ℤp.neg-involutive (ℤm.+ (suc a * suc b))))))

--------------------------------------------------------------------------------
-- §2 t = 0 的边界（ℤ）
--------------------------------------------------------------------------------

-- ★ 3·s² = 4·3^(2m+2) 无整数解——NoNormT0Even.no-norm-t0-even 经桥换到 Data.Integer 口径
no-t0even-ℤ : ∀ m s →
  (ℤm.+ 3) ℤm.* (s ℤm.* s) ≢ (ℤm.+ 4) ℤm.* ℤm.+ (pow3 (suc (suc (dub m))))
no-t0even-ℤ m s e =
  N.NoNormPrelude.⊥-elim (N.no-norm-t0-even m (toN s ,N eq))
  where
  eq : (N.+ 3) N.*ℤ (toN s N.*ℤ toN s) ≡
       (N.+ 4) N.*ℤ N.ℤpow3 (suc (suc (dub m)))
  eq = begin
      (N.+ 3) N.*ℤ (toN s N.*ℤ toN s)
        ≡⟨ cong (N.+ 3 N.*ℤ_) (sym (toN-mul s s)) ⟩
      (N.+ 3) N.*ℤ toN (s ℤm.* s)
        ≡˘⟨ toN-mul (ℤm.+ 3) (s ℤm.* s) ⟩
      toN ((ℤm.+ 3) ℤm.* (s ℤm.* s))
        ≡⟨ cong toN e ⟩
      toN ((ℤm.+ 4) ℤm.* ℤm.+ (pow3 (suc (suc (dub m)))))
        ≡⟨ toN-mul (ℤm.+ 4) (ℤm.+ (pow3 (suc (suc (dub m))))) ⟩
      toN (ℤm.+ 4) N.*ℤ toN (ℤm.+ (pow3 (suc (suc (dub m)))))
        ∎

-- ★ 判别式在 t = 0 处的边界：Δ(0, 3^(2m+2)) = −4·3^(2m+2) 匹配不上任何 −3s²
--   （DiscriminantMatch.disc-not-match-q9 是 m = 0 的那一档，见下面的交叉核对）
disc-not-match-t0 : ∀ m s →
  D.discrm ℤm.0ℤ (ℤm.+ (pow3 (suc (suc (dub m))))) ≢ ℤm.- ((ℤm.+ 3) ℤm.* (s ℤm.* s))
disc-not-match-t0 m s d =
  no-t0even-ℤ m s (begin
      (ℤm.+ 3) ℤm.* (s ℤm.* s)
        ≡˘⟨ ℤp.+-identityˡ ((ℤm.+ 3) ℤm.* (s ℤm.* s)) ⟩
      ℤm.0ℤ ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s)
        ≡˘⟨ cong (λ z → z ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s)) (D.pos*pos 0 0) ⟩
      (ℤm.+ 0) ℤm.* (ℤm.+ 0) ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s)
        ≡⟨ D.disc-match← ℤm.0ℤ s (ℤm.+ (pow3 (suc (suc (dub m))))) d ⟩
      (ℤm.+ 4) ℤm.* ℤm.+ (pow3 (suc (suc (dub m))))
        ∎)

-- 交叉核对：m = 0 一档与 DiscriminantMatch.disc-not-match-q9 是同一条陈述，
-- 两条证明互不依赖（那边走 sq12ℤ，这边走 NoNormT0Even）。
disc-not-match-q9-via-NoNorm : ∀ s →
  D.discrm ℤm.0ℤ (ℤm.+ 9) ≢ ℤm.- ((ℤm.+ 3) ℤm.* (s ℤm.* s))
disc-not-match-q9-via-NoNorm = disc-not-match-t0 zero

--------------------------------------------------------------------------------
-- §3 Z[ω] 里的边界
--------------------------------------------------------------------------------

-- 迹为 0 时范数方程只剩虚部：3·(im π)² = 4q
trace-zero-key : ∀ π q → E.normᵉ π ≡ ℤm.+ q → D.traceᵉ π ≡ ℤm.0ℤ →
  (ℤm.+ 3) ℤm.* (D.imᵉ π ℤm.* D.imᵉ π) ≡ (ℤm.+ 4) ℤm.* ℤm.+ q
trace-zero-key π q hn ht = begin
    (ℤm.+ 3) ℤm.* (D.imᵉ π ℤm.* D.imᵉ π)
      ≡˘⟨ ℤp.+-identityˡ ((ℤm.+ 3) ℤm.* (D.imᵉ π ℤm.* D.imᵉ π)) ⟩
    ℤm.0ℤ ℤm.+ (ℤm.+ 3) ℤm.* (D.imᵉ π ℤm.* D.imᵉ π)
      ≡˘⟨ cong (λ z → z ℤm.+ (ℤm.+ 3) ℤm.* (D.imᵉ π ℤm.* D.imᵉ π)) (D.pos*pos 0 0) ⟩
    (ℤm.+ 0) ℤm.* (ℤm.+ 0) ℤm.+ (ℤm.+ 3) ℤm.* (D.imᵉ π ℤm.* D.imᵉ π)
      ≡˘⟨ cong (λ z → z ℤm.* z ℤm.+ (ℤm.+ 3) ℤm.* (D.imᵉ π ℤm.* D.imᵉ π)) ht ⟩
    D.traceᵉ π ℤm.* D.traceᵉ π ℤm.+ (ℤm.+ 3) ℤm.* (D.imᵉ π ℤm.* D.imᵉ π)
      ≡˘⟨ D.four-norm π ⟩
    (ℤm.+ 4) ℤm.* E.normᵉ π
      ≡⟨ cong (λ z → (ℤm.+ 4) ℤm.* z) hn ⟩
    (ℤm.+ 4) ℤm.* ℤm.+ q
      ∎

-- ★ Z[ω] 里没有范数 3^(2m+2)、迹 0 的元素（m ≥ 0；n = 0 一档见 no-trace-zero-n0）
no-trace-zero-Zomega : ∀ m → ¬ ∃ λ π →
  (E.normᵉ π ≡ ℤm.+ (pow3 (suc (suc (dub m))))) × (D.traceᵉ π ≡ ℤm.0ℤ)
no-trace-zero-Zomega m (π , hn , ht) =
  no-t0even-ℤ m (D.imᵉ π) (trace-zero-key π (pow3 (suc (suc (dub m)))) hn ht)

-- n = 0 一档（q = 1）：3·n² = 4 无解，单独证——no-norm-t0-even 的指数 2m + 2 ≥ 2 不覆盖它。
-- 4 = suc (tri 1)，NoNormPrelude.¬tri-suc 直接给矛盾。
no-t0-n0-ℕ : ∀ n → 3 * (n * n) ≢ 4
no-t0-n0-ℕ n e = N.NoNormPrelude.⊥-elim (¬tri-suc (n * n) (suc zero) e)

no-t0-n0-ℤ : ∀ s → (ℤm.+ 3) ℤm.* (s ℤm.* s) ≢ ℤm.+ 4
no-t0-n0-ℤ (+ n) e =
  no-t0-n0-ℕ n (ℤp.+-injective (begin
      ℤm.+ (3 * (n * n))
        ≡˘⟨ D.pos*pos 3 (n * n) ⟩
      (ℤm.+ 3) ℤm.* ℤm.+ (n * n)
        ≡˘⟨ cong (λ z → (ℤm.+ 3) ℤm.* z) (D.pos*pos n n) ⟩
      (ℤm.+ 3) ℤm.* (ℤm.+ n ℤm.* ℤm.+ n)
        ≡⟨ e ⟩
      ℤm.+ 4
        ∎))
no-t0-n0-ℤ (-[1+ n ]) e =
  no-t0-n0-ℕ (suc n) (ℤp.+-injective (begin
      ℤm.+ (3 * (suc n * suc n))
        ≡˘⟨ D.pos*pos 3 (suc n * suc n) ⟩
      (ℤm.+ 3) ℤm.* ℤm.+ (suc n * suc n)
        ≡˘⟨ cong (λ z → (ℤm.+ 3) ℤm.* z) (D.neg*neg n n) ⟩
      (ℤm.+ 3) ℤm.* (-[1+ n ] ℤm.* -[1+ n ])
        ≡⟨ e ⟩
      ℤm.+ 4
        ∎))

-- Z[ω] 里也没有范数 1、迹 0 的元素（即单位 ±1、±ω、±ω² 的迹都不是 0）
no-trace-zero-n0 : ¬ ∃ λ π → (E.normᵉ π ≡ ℤm.+ 1) × (D.traceᵉ π ≡ ℤm.0ℤ)
no-trace-zero-n0 (π , hn , ht) =
  no-t0-n0-ℤ (D.imᵉ π) (trans (trace-zero-key π 1 hn ht) (D.pos*pos 4 1))

-- 奇数 n 不在边界内：n = 1 时 (t, s) = (0, 2) 有解，读数见检查件 CheckMethodChain.agda。
