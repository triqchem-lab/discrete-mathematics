{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.RingTheory.DiscriminantMatch
-- 判别式匹配：t² + 3s² = 4q ⟺ Δ = t² − 4q = −3s²，以及它在 Eisenstein 整数环 Z[ω] 里的对应
--   π = u + vω，  tr π = 2u − v，  N π = u² − uv + v²，  4·N π = (tr π)² + 3·(im π)²。
--
-- 数学背景：椭圆曲线 E/F_q 的 Frobenius 本征值 π 满足 π·π̄ = q、π + π̄ = t。
--   判别式 Δ = t² − 4q ≤ 0 ⟺ 特征方程的根是 ℚ(ω) 里的共轭对；Δ = −3s² 的整数形式就是
--   t² + 3s² = 4q（Hasse 界 t² ≤ 4q 的整数形式）。t 与 s 同奇偶时 (t + s√−3)/2 = u + vω 落进 Z[ω]，
--   其中 u = (t + s)/2、v = s——本件把这条「判别式匹配」做成定理（代数层，∀ t s q，不接具体曲线）。
--
-- 本件（0 postulate / 0 条 REWRITE 规则；--rewriting 旗标由 Foundation/Eisenstein 传染，本模块无规则）：
--   §1 ℕ：t-s-same-parity（t² + 3s² = 4q ⇒ t + s 是偶数）
--   §2 ℤ：discrm / disc-match→ / disc-match← / disc-not-match-q9
--   §3 Z[ω]：traceᵉ / imᵉ / four-norm / eis-comring / EisSolver / discrm-to-Zomega /
--            pair-to-Zomega / disc-to-Zomega
--
-- 诚实边界：
--   · 只做代数层。「∀ 曲线 tₙ 满足范数恒等式」是 Weil 定理本身，库内没有，本件不声称。
--   · 依赖标准库（同 NewtonIdentity 头注）：ℕ/ℤ 的多项式重排交给 Data.Nat.Solver /
--     Data.Integer.Solver，Z[ω] 的环包按 Algebra/Bundles 的结构逐字段取 Eisenstein.agda 已证的律；
--     求解器生成的证明项仍由内核检查。库内先例：Algebra/RingTheory/TritStdlibRing.agda。
--   · ω 是 Z[ω] = Z[e^{2πi/3}] 的本原三次单位根（特征 0），与 GF(9) 的 α 没有任何等同关系
--     （规范 docs/数学大厦底层更新-离散连续界面规范-v7.0.md §2.3 禁止操作表）。
--
-- module Sovereign.Algebra.RingTheory.DiscriminantMatch where

module Sovereign.Algebra.RingTheory.DiscriminantMatch where

open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as ℕp
open import Data.Integer using (ℤ; +_; -[1+_])
import Data.Integer as ℤm
import Data.Integer.Properties as ℤp
import Data.Sign as Sign
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product using (_×_; _,_; ∃; proj₁; proj₂)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality using
  (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂; isEquivalence; module ≡-Reasoning)
open ≡-Reasoning
open import Relation.Nullary using (Dec; yes; no)
import Algebra.Bundles
open Algebra.Bundles using (CommutativeRing)
import Algebra.Solver.Ring.Simple as Solver
import Algebra.Solver.Ring.AlmostCommutativeRing as ACR
open import Sovereign.Foundation.Eisenstein using
  ( Eisenstein; eis; 0ᵉ; 1ᵉ; _+ᵉ_; _*ᵉ_; -ᵉ_; normᵉ
  ; +ᵉ-comm; +ᵉ-assoc; +ᵉ-identityˡ; +ᵉ-identityʳ; +ᵉ-inverseˡ; +ᵉ-inverseʳ
  ; *ᵉ-comm; *ᵉ-assoc; *ᵉ-identityˡ; *ᵉ-identityʳ; *ᵉ-distribˡ; *ᵉ-distribʳ )

-- 两个环求解器：ℕ 的与 ℤ 的导出名相同，用改名区分。
-- 注意：带 renaming 时不要再写 using（原名重复列出被 RepeatedNamesInImportDirective 拒，
-- 写新名字则触发 ModuleDoesntExport 警告）；只写 renaming 即可。
import Data.Nat.Solver as ℕS
open ℕS.+-*-Solver
  using (_:=_; _:+_; _:*_) renaming (con to conₙ; solve to solveₙ)
import Data.Integer.Solver as ℤS
open ℤS.+-*-Solver
  renaming (_:=_ to _:=ℓ_; _:+_ to _:+ℓ_; _:*_ to _:*ℓ_; _:-_ to _:-ℓ_; :-_ to :-ℓ_; con to conᶻ; solve to solveℓ)

--------------------------------------------------------------------------------
-- §1 ℕ：t² + 3s² = 4q ⇒ t + s 是偶数
--------------------------------------------------------------------------------

-- 偶数的见证形式
Even : ℕ → Set
Even n = ∃ λ h → n ≡ h + h

n+2 : ∀ n → n + 2 ≡ suc (suc n)
n+2 n =
  trans (ℕp.+-suc n 1) (trans (cong suc (ℕp.+-suc n zero)) (cong (λ k → suc (suc k)) (ℕp.+-identityʳ n)))

-- 剥掉一个 4 的倍数：a + 4k = 4q ⇒ a = 4q′
k≤ : ∀ a k q → a + 4 * k ≡ 4 * q → k ≤ q
k≤ a k q e =
  ℕp.*-cancelʳ-≤ k q 4 (subst₂ (λ x y → x ≤ y) (ℕp.*-comm 4 k) (ℕp.*-comm 4 q)
    (ℕp.≤-trans (ℕp.m≤n+m (4 * k) a) (subst (λ z → a + 4 * k ≤ z) e ℕp.≤-refl)))

dm-peel : ∀ a k q → a + 4 * k ≡ 4 * q → ∃ λ q′ → a ≡ 4 * q′
dm-peel a k q e with k≤ a k q e
... | k≤q = (q ∸ k) , ℕp.+-cancelˡ-≡ (4 * k) a (4 * (q ∸ k)) e′
  where
  e′ : 4 * k + a ≡ 4 * k + 4 * (q ∸ k)
  e′ = trans (ℕp.+-comm (4 * k) a)
        (trans e
          (trans (cong (λ z → 4 * z) (sym (trans (ℕp.+-comm k (q ∸ k)) (ℕp.m∸n+n≡m k≤q))))
            (ℕp.*-distribˡ-+ 4 k (q ∸ k))))

even-suc2 : ∀ {n} → Even n → Even (suc (suc n))
even-suc2 (h , e) = suc h , trans (cong (λ x → suc (suc x)) e) (cong suc (sym (ℕp.+-suc h h)))

-- 两条展开式（多项式恒等式，求解器）
sq-ss : ∀ t → suc (suc t) * suc (suc t) ≡ t * t + 4 * (t + 1)
sq-ss t = trans (cong (λ x → x * x) (sym (n+2 t)))
             (solveₙ 1 (λ x → (x :+ conₙ 2) :* (x :+ conₙ 2) := x :* x :+ conₙ 4 :* (x :+ conₙ 1)) refl t)

tri-ss : ∀ s → 3 * (suc (suc s) * suc (suc s)) ≡ 3 * (s * s) + 4 * (3 * (s + 1))
tri-ss s = trans (cong (λ x → 3 * (x * x)) (sym (n+2 s)))
              (solveₙ 1 (λ x → conₙ 3 :* ((x :+ conₙ 2) :* (x :+ conₙ 2)) := conₙ 3 :* (x :* x) :+ conₙ 4 :* (conₙ 3 :* (x :+ conₙ 1))) refl s)

-- 下降引理：s 或 t 各降 2，方程里的 q 换一个
s-descent : ∀ t s q → t * t + 3 * (suc (suc s) * suc (suc s)) ≡ 4 * q →
            ∃ λ q′ → t * t + 3 * (s * s) ≡ 4 * q′
s-descent t s q e = dm-peel (t * t + 3 * (s * s)) (3 * (s + 1)) q e′
  where
  e′ : t * t + 3 * (s * s) + 4 * (3 * (s + 1)) ≡ 4 * q
  e′ = begin
    t * t + 3 * (s * s) + 4 * (3 * (s + 1))      ≡⟨ ℕp.+-assoc (t * t) (3 * (s * s)) (4 * (3 * (s + 1))) ⟩
    t * t + (3 * (s * s) + 4 * (3 * (s + 1)))    ≡˘⟨ cong (λ x → t * t + x) (tri-ss s) ⟩
    t * t + 3 * (suc (suc s) * suc (suc s))      ≡⟨ e ⟩
    4 * q                                         ∎

t-descent : ∀ t s q → suc (suc t) * suc (suc t) + 3 * (s * s) ≡ 4 * q →
            ∃ λ q′ → t * t + 3 * (s * s) ≡ 4 * q′
t-descent t s q e = dm-peel (t * t + 3 * (s * s)) (t + 1) q e′
  where
  e′ : t * t + 3 * (s * s) + 4 * (t + 1) ≡ 4 * q
  e′ = begin
    t * t + 3 * (s * s) + 4 * (t + 1)             ≡⟨ ℕp.+-assoc (t * t) (3 * (s * s)) (4 * (t + 1)) ⟩
    t * t + (3 * (s * s) + 4 * (t + 1))           ≡⟨ cong (λ x → t * t + x) (ℕp.+-comm (3 * (s * s)) (4 * (t + 1))) ⟩
    t * t + (4 * (t + 1) + 3 * (s * s))           ≡⟨ sym (ℕp.+-assoc (t * t) (4 * (t + 1)) (3 * (s * s))) ⟩
    (t * t + 4 * (t + 1)) + 3 * (s * s)           ≡˘⟨ cong (λ x → x + 3 * (s * s)) (sq-ss t) ⟩
    suc (suc t) * suc (suc t) + 3 * (s * s)       ≡⟨ e ⟩
    4 * q                                         ∎

-- 比 m 大的数加上非负数不等于 m
gt-add : ∀ m n x → suc m ≤ n → m ≡ n + x → ⊥
gt-add m n x h e =
  ℕp.<-irrefl refl (ℕp.≤-trans h (ℕp.≤-trans (ℕp.m≤m+n n x) (ℕp.≤-reflexive (sym e))))

three≢4q : ∀ q → 3 ≡ 4 * q → ⊥
three≢4q zero ()
three≢4q (suc q′) e = gt-add 3 4 (4 * q′) ℕp.≤-refl (trans e (ℕp.*-suc 4 q′))

one≢4q : ∀ q → 1 ≡ 4 * q → ⊥
one≢4q zero ()
one≢4q (suc q′) e = gt-add 1 4 (4 * q′) (s≤s (s≤s z≤n)) (trans e (ℕp.*-suc 4 q′))

-- ★ t² + 3s² = 4q ⇒ t + s 是偶数（即 t 与 s 同奇偶）
t-s-same-parity : ∀ (t s q : ℕ) → t * t + 3 * (s * s) ≡ 4 * q → Even (t + s)
t-s-same-parity zero zero q e = zero , refl
t-s-same-parity zero (suc zero) q e = ⊥-elim (three≢4q q e)
t-s-same-parity zero (suc (suc s)) q e with s-descent zero s q e
... | q′ , h = even-suc2 (t-s-same-parity zero s q′ h)
t-s-same-parity (suc zero) zero q e = ⊥-elim (one≢4q q e)
t-s-same-parity (suc zero) (suc zero) q e = suc zero , refl
t-s-same-parity (suc zero) (suc (suc s)) q e with s-descent (suc zero) s q e
... | q′ , h = even-suc2 (t-s-same-parity (suc zero) s q′ h)
t-s-same-parity (suc (suc t)) zero q e with t-descent t zero q e
... | q′ , h =
  even-suc2 (t-s-same-parity t zero q′ h)
t-s-same-parity (suc (suc t)) (suc zero) q e with t-descent t (suc zero) q e
... | q′ , h = even-suc2 (t-s-same-parity t (suc zero) q′ h)
t-s-same-parity (suc (suc t)) (suc (suc s)) q e with s-descent (suc (suc t)) s q e
... | q′ , h =
  subst (λ z → Even (suc (suc z))) (sym (trans (ℕp.+-suc t (suc s)) (cong suc (ℕp.+-suc t s))))
    (even-suc2 (t-s-same-parity (suc (suc t)) s q′ h))

--------------------------------------------------------------------------------
-- §2 ℤ：判别式 Δ = t² − 4q
--------------------------------------------------------------------------------

discrm : ℤ → ℤ → ℤ
discrm t q = t ℤm.* t ℤm.- (ℤm.+ 4) ℤm.* q

sub-zero : ∀ x y → x ℤm.- y ≡ ℤm.0ℤ → x ≡ y
sub-zero x y e =
  trans (sym (ℤp.+-identityʳ x))
    (trans (cong (λ z → x ℤm.+ z) (sym (ℤp.+-inverseʳ y)))
      (trans (sym (ℤp.+-assoc x y (ℤm.- y)))
        (trans (cong (λ z → z ℤm.+ ℤm.- y) (ℤp.+-comm x y))
          (trans (ℤp.+-assoc y x (ℤm.- y))
            (trans (cong (λ z → y ℤm.+ z) e) (ℤp.+-identityʳ y))))))

-- ★ t² + 3s² = 4q ⇒ Δ = −3s²
disc-match→ : ∀ t s q → t ℤm.* t ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s) ≡ (ℤm.+ 4) ℤm.* q →
              discrm t q ≡ ℤm.- ((ℤm.+ 3) ℤm.* (s ℤm.* s))
disc-match→ t s q h = sub-zero (discrm t q) (ℤm.- ((ℤm.+ 3) ℤm.* (s ℤm.* s))) e′
  where
  e : discrm t q ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s) ≡ ℤm.0ℤ
  e = trans (solveℓ 3 (λ x y z → x :*ℓ x :-ℓ conᶻ (ℤm.+ 4) :*ℓ z :+ℓ conᶻ (ℤm.+ 3) :*ℓ (y :*ℓ y)
                          :=ℓ x :*ℓ x :+ℓ conᶻ (ℤm.+ 3) :*ℓ (y :*ℓ y) :-ℓ conᶻ (ℤm.+ 4) :*ℓ z) refl t s q)
        (trans (cong (λ z → z ℤm.- (ℤm.+ 4) ℤm.* q) h) (ℤp.+-inverseʳ ((ℤm.+ 4) ℤm.* q)))
  -- x − (−y) = x + y：对 −y 取 sub-zero，前提正是 x + y ≡ 0
  e′ : discrm t q ℤm.- ℤm.- ((ℤm.+ 3) ℤm.* (s ℤm.* s)) ≡ ℤm.0ℤ
  e′ = trans (cong (λ z → discrm t q ℤm.+ z) (ℤp.neg-involutive _)) e

-- ★ Δ = −3s² ⇒ t² + 3s² = 4q
disc-match← : ∀ t s q → discrm t q ≡ ℤm.- ((ℤm.+ 3) ℤm.* (s ℤm.* s)) →
              t ℤm.* t ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s) ≡ (ℤm.+ 4) ℤm.* q
disc-match← t s q d =
  trans (solveℓ 3 (λ x y z → x :*ℓ x :+ℓ conᶻ (ℤm.+ 3) :*ℓ (y :*ℓ y)
                        :=ℓ (x :*ℓ x :-ℓ conᶻ (ℤm.+ 4) :*ℓ z :+ℓ conᶻ (ℤm.+ 3) :*ℓ (y :*ℓ y)) :+ℓ conᶻ (ℤm.+ 4) :*ℓ z)
                  refl t s q)
    (trans (cong (λ z → z ℤm.+ (ℤm.+ 4) ℤm.* q) e0) (ℤp.+-identityˡ ((ℤm.+ 4) ℤm.* q)))
  where
  e0 : discrm t q ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s) ≡ ℤm.0ℤ
  e0 = trans (cong (λ z → z ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s)) d)
             (ℤp.+-inverseˡ ((ℤm.+ 3) ℤm.* (s ℤm.* s)))

-- n² = 12 在 ℕ 上无解
sq12 : ∀ n → n * n ≡ 12 → ⊥
sq12 zero ()
sq12 (suc zero) ()
sq12 (suc (suc zero)) ()
sq12 (suc (suc (suc zero))) ()
sq12 (suc (suc (suc (suc k)))) e =
  ℕp.<-irrefl refl (ℕp.≤-trans (ℕp.m≤m+n 13 3) (ℕp.≤-trans (≤16 _ 4≤) (ℕp.≤-reflexive e)))
  where
  4≤ : 4 ≤ suc (suc (suc (suc k)))
  4≤ = s≤s (s≤s (s≤s (s≤s z≤n)))
  ≤16 : ∀ n → 4 ≤ n → 16 ≤ n * n
  ≤16 n h = ℕp.≤-trans (ℕp.*-monoʳ-≤ 4 h) (ℕp.*-monoˡ-≤ n h)

-- ℤ 的乘法按「符号 × 绝对值」定义，对变元不归约；同号相乘用标准库的 ◃-distrib-* 搬回 ℕ
pos◃ : ∀ n → Sign.+ ℤm.◃ n ≡ ℤm.+ n
pos◃ zero = refl
pos◃ (suc n) = refl

pos*pos : ∀ m n → (ℤm.+ m) ℤm.* (ℤm.+ n) ≡ ℤm.+ (m * n)
pos*pos m n = begin
  ℤm.+ m ℤm.* ℤm.+ n                     ≡˘⟨ cong₂ ℤm._*_ (pos◃ m) (pos◃ n) ⟩
  (Sign.+ ℤm.◃ m) ℤm.* (Sign.+ ℤm.◃ n)    ≡˘⟨ ℤp.◃-distrib-* Sign.+ Sign.+ m n ⟩
  Sign.+ ℤm.◃ (m * n)                     ≡⟨ pos◃ (m * n) ⟩
  ℤm.+ (m * n)                            ∎

neg*neg : ∀ m n → (-[1+ m ]) ℤm.* (-[1+ n ]) ≡ ℤm.+ (suc m * suc n)
neg*neg m n = begin
  (-[1+ m ]) ℤm.* (-[1+ n ])              ≡˘⟨ ℤp.◃-distrib-* Sign.- Sign.- (suc m) (suc n) ⟩
  Sign.+ ℤm.◃ (suc m * suc n)             ≡⟨ pos◃ (suc m * suc n) ⟩
  ℤm.+ (suc m * suc n)                    ∎

-- s² = 12 在 ℤ 上无解
sq12ℤ : ∀ s → s ℤm.* s ≡ ℤm.+ 12 → ⊥
sq12ℤ (+ n) e = sq12 n (ℤp.+-injective (trans (sym (pos*pos n n)) e))
sq12ℤ (-[1+ n ]) e = sq12 (suc n) (ℤp.+-injective (trans (sym (neg*neg n n)) e))

-- ★ 反例：t = 0、q = 9 时判别式匹配不上（3s² = 36 无整数解）
disc-not-match-q9 : ∀ s → discrm (ℤm.+ 0) (ℤm.+ 9) ≢ ℤm.- ((ℤm.+ 3) ℤm.* (s ℤm.* s))
disc-not-match-q9 s e = sq12ℤ s (ℤp.*-cancelˡ-≡ (ℤm.+ 3) (s ℤm.* s) (ℤm.+ 12) c)
  where
  c : (ℤm.+ 3) ℤm.* (s ℤm.* s) ≡ (ℤm.+ 3) ℤm.* (ℤm.+ 12)
  c = trans (sym (ℤp.neg-injective e)) refl

--------------------------------------------------------------------------------
-- §3 Z[ω]：迹、虚部、四倍范数恒等式、环包与求解器
--------------------------------------------------------------------------------

-- 迹 tr(u + vω) = 2u − v（π + π̄ 的实部），虚部 im(u + vω) = v
traceᵉ : Eisenstein → ℤ
traceᵉ (eis a b) = (ℤm.+ 2) ℤm.* a ℤm.- b

imᵉ : Eisenstein → ℤ
imᵉ (eis a b) = b

-- ★ 4·N π = (tr π)² + 3·(im π)²
four-norm : ∀ x → (ℤm.+ 4) ℤm.* normᵉ x ≡
            traceᵉ x ℤm.* traceᵉ x ℤm.+ (ℤm.+ 3) ℤm.* (imᵉ x ℤm.* imᵉ x)
four-norm (eis a b) =
  solveℓ 2 (λ x y → conᶻ (ℤm.+ 4) :*ℓ (x :*ℓ x :-ℓ x :*ℓ y :+ℓ y :*ℓ y)
                       :=ℓ (conᶻ (ℤm.+ 2) :*ℓ x :-ℓ y) :*ℓ (conᶻ (ℤm.+ 2) :*ℓ x :-ℓ y)
                        :+ℓ conᶻ (ℤm.+ 3) :*ℓ (y :*ℓ y)) refl a b

-- Z[ω] 的交换环结构：逐字段取 Foundation/Eisenstein 已证的律
eis-comring : CommutativeRing 0ℓ 0ℓ
eis-comring = record
  { Carrier = Eisenstein
  ; _≈_ = _≡_
  ; _+_ = _+ᵉ_
  ; _*_ = _*ᵉ_
  ; -_ = -ᵉ_
  ; 0# = 0ᵉ
  ; 1# = 1ᵉ
  ; isCommutativeRing = record
      { isRing = record
          { +-isAbelianGroup = record
              { isGroup = record
                  { isMonoid = record
                      { isSemigroup = record
                          { isMagma = record
                              { isEquivalence = isEquivalence
                              ; ∙-cong = cong₂ _+ᵉ_ }
                          ; assoc = +ᵉ-assoc }
                      ; identity = +ᵉ-identityˡ , +ᵉ-identityʳ }
                  ; inverse = +ᵉ-inverseˡ , +ᵉ-inverseʳ
                  ; ⁻¹-cong = cong (λ x → -ᵉ x) }
              ; comm = +ᵉ-comm }
          ; *-cong = cong₂ _*ᵉ_
          ; *-assoc = *ᵉ-assoc
          ; *-identity = *ᵉ-identityˡ , *ᵉ-identityʳ
          ; distrib = *ᵉ-distribˡ , (λ x y z → *ᵉ-distribʳ y z x) }
      ; *-comm = *ᵉ-comm } }

_≟ᵉ_ : ∀ (x y : Eisenstein) → Dec (x ≡ y)
eis a b ≟ᵉ eis c d with a ℤp.≟ c | b ℤp.≟ d
... | yes p | yes q = yes (cong₂ eis p q)
... | no ¬p | _      = no (λ e → ¬p (cong (λ { (eis a _) → a }) e))
... | _      | no ¬q = no (λ e → ¬q (cong (λ { (eis _ b) → b }) e))

-- Z[ω] 上的环求解器（同 Data/Integer/Solver 的接法）
module EisSolver = Solver (ACR.fromCommutativeRing eis-comring) _≟ᵉ_

-- ★ 判别式匹配在 Z[ω] 里的正向：π = u + vω 给出 t = 2u − v、s = v 的一组匹配
discrm-to-Zomega : ∀ u v →
  discrm ((ℤm.+ 2) ℤm.* u ℤm.- v) (normᵉ (eis u v)) ≡ ℤm.- ((ℤm.+ 3) ℤm.* (v ℤm.* v))
discrm-to-Zomega u v =
  disc-match→ ((ℤm.+ 2) ℤm.* u ℤm.- v) v (normᵉ (eis u v)) (sym (four-norm (eis u v)))

pair-to-Zomega : ∀ t s h → t ℤm.+ s ≡ (ℤm.+ 2) ℤm.* h →
                 ∃ λ u → ∃ λ v → (t ≡ (ℤm.+ 2) ℤm.* u ℤm.- v) × (s ≡ v)
pair-to-Zomega t s h e = h , s , p , refl
  where
  p : t ≡ (ℤm.+ 2) ℤm.* h ℤm.- s
  p = trans (sym (ℤp.+-identityʳ t))
        (trans (cong (λ z → t ℤm.+ z) (sym (ℤp.+-inverseʳ s)))
          (trans (sym (ℤp.+-assoc t s (ℤm.- s)))
            (cong (λ z → z ℤm.+ ℤm.- s) e)))

-- ★ 判别式匹配 ⇒ Z[ω] 元素：t + s 偶时 π = h + sω（h = (t + s)/2）满足 N π = q、tr π = t、im π = s
disc-to-Zomega : ∀ t s q h →
  t ℤm.* t ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s) ≡ (ℤm.+ 4) ℤm.* q →
  t ℤm.+ s ≡ (ℤm.+ 2) ℤm.* h →
  (normᵉ (eis h s) ≡ q) × (traceᵉ (eis h s) ≡ t) × (imᵉ (eis h s) ≡ s)
disc-to-Zomega t s q h eq par =
  ℤp.*-cancelˡ-≡ (ℤm.+ 4) (normᵉ (eis h s)) q c , sym p , refl
  where
  p : t ≡ (ℤm.+ 2) ℤm.* h ℤm.- s
  p = proj₁ (proj₂ (proj₂ (pair-to-Zomega t s h par)))
  c : (ℤm.+ 4) ℤm.* normᵉ (eis h s) ≡ (ℤm.+ 4) ℤm.* q
  c = begin
    (ℤm.+ 4) ℤm.* normᵉ (eis h s)                    ≡⟨ four-norm (eis h s) ⟩
    traceᵉ (eis h s) ℤm.* traceᵉ (eis h s)
      ℤm.+ (ℤm.+ 3) ℤm.* (imᵉ (eis h s) ℤm.* imᵉ (eis h s))
                                                      ≡⟨ cong (λ z → z ℤm.* z ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s)) (sym p) ⟩
    t ℤm.* t ℤm.+ (ℤm.+ 3) ℤm.* (s ℤm.* s)           ≡⟨ eq ⟩
    (ℤm.+ 4) ℤm.* q                                  ∎
