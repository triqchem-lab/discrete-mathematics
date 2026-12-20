{-# OPTIONS --safe #-}

-- | Sovereign.Algebra.RingTheory.NewtonIdentity
-- 两根牛顿恒等式（抽象交换环）：幂和 pₙ = αⁿ + βⁿ 满足递推
--   pₙ₊₂ = (α + β)·pₙ₊₁ − (α·β)·pₙ ，
-- 这是曲线 Frobenius 本征值 π、π̄ 的迹递推 tₙ = t₁·tₙ₋₁ − q·tₙ₋₂ 的代数来源
-- （q = π·π̄，t₁ = π + π̄）。
--
-- 本件（0 postulate / 0 条 REWRITE 规则 / --safe）：
--   §1 参数化模块 Newton (R : CommutativeRing 0ℓ 0ℓ)：
--        pow / traceSum / newton-step / traceRec / traceRec-sound
--   §2 ℤ 实例：powℤ / traceSumℤ / newton-rec / traceRecℤ / traceRecℤ-sound
--
-- 诚实边界：
--   · 载体不要求可判等——newton-step 真在抽象交换环上证，证明是手写的环律链。
--     没用求解器：标准库 2.4.1 的 NaturalCoefficients.Default 走半环，带减号的形式证不了；
--     而 solve 的第三个实参是 n 元逐点等式 Eqʰ，4 个原子起 `refl` 过不了（探针实测，
--     3 个原子能过）。本模块因此不依赖任何求解器。
--   · traceRec 的下标约定与 Application.Problems.BSD.BSD_L3 的 t-rec 相同（下标 0 = t₁）。
--     「t-rec ≡ 本征值幂和」属 L4，在 Application.Problems.RH.WitnessViaFrobenius 里证——
--     层序：本模块在 L2，不能 import L4。
--   · 依赖标准库：结构定义 Algebra.Bundles.CommutativeRing、ℤ 的环包
--     Data.Integer.Properties.+-*-commutativeRing、ℕ 的两条加法律（+-identityʳ / +-suc）。
--     库内先例：Algebra/RingTheory/TritStdlibRing.agda、Foundation/Eisenstein.agda。
--     宪法第 6 条「标准库信任度 = 0」的边界同 TritStdlibRing 头注——这里只借用结构定义与
--     ℤ 的环律打包，牛顿恒等式本身由下面的证明项承证。
--
-- module Sovereign.Algebra.RingTheory.NewtonIdentity where

module Sovereign.Algebra.RingTheory.NewtonIdentity where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
import Data.Nat.Properties as ℕp
open import Data.Integer.Properties using () renaming (+-*-commutativeRing to ℤ-comring)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality using (_≡_)
import Relation.Binary.PropositionalEquality as ≡
import Relation.Binary.Reasoning.Setoid as ≈-Reasoning

--------------------------------------------------------------------------------
-- §1 抽象交换环上的两根牛顿恒等式
--------------------------------------------------------------------------------

module Newton (R : CommutativeRing 0ℓ 0ℓ) where

  -- 环包整体 open 会把 refl / zero / _+_ 等通用名带进作用域，与 ℕ、_≡_ 的同名物歧义，
  -- 故只按名取用到的结构运算与环律。
  open CommutativeRing R
    using (Carrier; _≈_; _+_ ; _*_ ; -_ ; 0#; 1#; setoid; refl; sym; trans)
    using (+-assoc; +-comm; +-identityˡ; +-identityʳ; -‿inverseˡ; -‿inverseʳ; +-cong; +-congˡ; +-congʳ; -‿cong)
    using (*-assoc; *-comm; *-identityˡ; *-identityʳ; *-cong; *-congˡ; *-congʳ; distribˡ; distribʳ)

  private
    module ≈R = ≈-Reasoning setoid
    open ≈R

  -- 环上的一般幂（标准库 2.4.1 的 Algebra.Operations 没有 CommutativeRing 版本的幂，这里自建）
  pow : ℕ → Carrier → Carrier
  pow zero x = 1#
  pow (suc n) x = x * pow n x

  -- 幂和 pₙ = αⁿ + βⁿ
  traceSum : Carrier → Carrier → ℕ → Carrier
  traceSum α β n = pow n α + pow n β

  -- 交换幺半群的换位：x + (y + z) ≈ y + (x + z)
  +-swap : ∀ x y z → x + (y + z) ≈ y + (x + z)
  +-swap x y z = begin
    x + (y + z)   ≈˘⟨ +-assoc x y z ⟩
    (x + y) + z   ≈⟨ +-congʳ (+-comm x y) ⟩
    (y + x) + z   ≈⟨ +-assoc y x z ⟩
    y + (x + z)   ∎

  -- 重新配对：x + (y + (z + w)) ≈ (x + w) + (y + z)
  +-rebrick : ∀ x y z w → x + (y + (z + w)) ≈ (x + w) + (y + z)
  +-rebrick x y z w = begin
    x + (y + (z + w))   ≈⟨ +-congˡ (+-swap y z w) ⟩
    x + (z + (y + w))   ≈⟨ +-swap x z (y + w) ⟩
    z + (x + (y + w))   ≈⟨ +-congˡ (+-swap x y w) ⟩
    z + (y + (x + w))   ≈⟨ +-swap z y (x + w) ⟩
    y + (z + (x + w))   ≈˘⟨ +-assoc y z (x + w) ⟩
    (y + z) + (x + w)   ≈⟨ +-comm (y + z) (x + w) ⟩
    (x + w) + (y + z)   ∎

  -- 半环恒等式（无减号）：(α+β)(αa+βb) = α(αa) + β(βb) + αβ(a+b)
  -- 展开即 α²a + αβb + αβa + β²b 的重排；牛顿递推的算术核心。
  newton-semiring : ∀ α β a b →
    (α + β) * (α * a + β * b) ≈ α * (α * a) + β * (β * b) + α * β * (a + b)
  newton-semiring α β a b = begin
    (α + β) * (α * a + β * b)
      ≈⟨ distribʳ (α * a + β * b) α β ⟩
    α * (α * a + β * b) + β * (α * a + β * b)
      ≈⟨ +-cong (distribˡ α (α * a) (β * b)) (distribˡ β (α * a) (β * b)) ⟩
    (α * (α * a) + α * (β * b)) + (β * (α * a) + β * (β * b))
      ≈⟨ +-assoc (α * (α * a)) (α * (β * b)) (β * (α * a) + β * (β * b)) ⟩
    α * (α * a) + (α * (β * b) + (β * (α * a) + β * (β * b)))
      ≈⟨ +-rebrick (α * (α * a)) (α * (β * b)) (β * (α * a)) (β * (β * b)) ⟩
    (α * (α * a) + β * (β * b)) + (α * (β * b) + β * (α * a))
      ≈⟨ +-congˡ (+-cong (sym (*-assoc α β b)) (trans (sym (*-assoc β α a)) (*-congʳ (*-comm β α)))) ⟩
    (α * (α * a) + β * (β * b)) + (α * β * b + α * β * a)
      ≈⟨ +-congˡ (+-comm (α * β * b) (α * β * a)) ⟩
    (α * (α * a) + β * (β * b)) + (α * β * a + α * β * b)
      ≈⟨ +-congˡ (sym (distribˡ (α * β) a b)) ⟩
    α * (α * a) + β * (β * b) + α * β * (a + b)
      ∎

  -- n +ℕ 2 与 suc (suc n) 在 ℕ 上相等（_+_ 对第一参数递归，对变元不是定义等价）
  n+2≡ssn : ∀ n → n +ℕ 2 ≡ suc (suc n)
  n+2≡ssn n =
    ≡.trans (ℕp.+-suc n 1)
      (≡.trans (≡.cong suc (ℕp.+-suc n zero)) (≡.cong (λ k → suc (suc k)) (ℕp.+-identityʳ n)))

  -- 「x ≈ y − z」的充分条件：x + z ≈ y（环包不提供 _−_，写成 y + (- z)）
  sub-solve : ∀ x y z → x + z ≈ y → x ≈ y + (- z)
  sub-solve x y z e = begin
    x                         ≈˘⟨ +-identityʳ x ⟩
    x + 0#                    ≈˘⟨ +-congˡ (-‿inverseʳ z) ⟩
    x + (z + (- z))           ≈˘⟨ +-assoc x z (- z) ⟩
    (x + z) + (- z)           ≈⟨ +-congʳ e ⟩
    y + (- z)                 ∎

  -- ★ 两根牛顿恒等式：pₙ₊₂ = (α+β)·pₙ₊₁ − (α·β)·pₙ
  newton-step : ∀ α β n →
    traceSum α β (n +ℕ 2) ≈ (α + β) * traceSum α β (suc n) + (- ((α * β) * traceSum α β n))
  newton-step α β n = sub-solve _ _ _ (sym (begin
      (α + β) * traceSum α β (suc n)
        ≈⟨ newton-semiring α β (pow n α) (pow n β) ⟩
      α * (α * pow n α) + β * (β * pow n β) + α * β * (pow n α + pow n β)
        ≡˘⟨ ≡.cong (λ k → pow k α + pow k β + α * β * (pow n α + pow n β)) (n+2≡ssn n) ⟩
      traceSum α β (n +ℕ 2) + α * β * traceSum α β n
        ∎))

  -- 与 t-rec 同形的递归（下标 0 = t₁ = α + β）
  traceRec : Carrier → Carrier → ℕ → Carrier
  traceRec α β zero          = α + β
  traceRec α β (suc zero)    = (α + β) * (α + β) + (- ((1# + 1#) * (α * β)))
  traceRec α β (suc (suc n)) = (α + β) * traceRec α β (suc n) + (- ((α * β) * traceRec α β n))

  two-times : ∀ x → (1# + 1#) * x ≈ x + x
  two-times x = begin
    (1# + 1#) * x     ≈⟨ distribʳ x 1# 1# ⟩
    1# * x + 1# * x   ≈⟨ +-cong (*-identityˡ x) (*-identityˡ x) ⟩
    x + x             ∎

  pow-sq : ∀ x → pow 2 x ≈ x * x
  pow-sq x = *-congˡ (*-identityʳ x)

  square-sum : ∀ x y → (x + y) * (x + y) ≈ x * x + y * y + (x * y + y * x)
  square-sum x y = begin
    (x + y) * (x + y)
      ≈⟨ distribʳ (x + y) x y ⟩
    x * (x + y) + y * (x + y)
      ≈⟨ +-cong (distribˡ x x y) (distribˡ y x y) ⟩
    (x * x + x * y) + (y * x + y * y)
      ≈⟨ +-assoc (x * x) (x * y) (y * x + y * y) ⟩
    x * x + (x * y + (y * x + y * y))
      ≈⟨ +-rebrick (x * x) (x * y) (y * x) (y * y) ⟩
    (x * x + y * y) + (x * y + y * x)
      ∎

  -- ★ traceRec 的可靠性：traceRec α β n ≈ α^(n+1) + β^(n+1)
  traceRec-sound : ∀ α β n → traceRec α β n ≈ traceSum α β (suc n)
  traceRec-sound α β zero = begin
      α + β                 ≈˘⟨ +-cong (*-identityʳ α) (*-identityʳ β) ⟩
      α * 1# + β * 1#       ∎
  traceRec-sound α β (suc zero) =
    sym (sub-solve (pow 2 α + pow 2 β) ((α + β) * (α + β)) ((1# + 1#) * (α * β)) (sym (begin
      (α + β) * (α + β)
        ≈⟨ square-sum α β ⟩
      α * α + β * β + (α * β + β * α)
        ≈⟨ +-congˡ {x = α * α + β * β} (+-cong refl (*-comm β α)) ⟩
      α * α + β * β + (α * β + α * β)
        ≈˘⟨ +-congˡ (two-times (α * β)) ⟩
      α * α + β * β + (1# + 1#) * (α * β)
        ≈⟨ +-congʳ (+-cong (sym (pow-sq α)) (sym (pow-sq β))) ⟩
      pow 2 α + pow 2 β + (1# + 1#) * (α * β)
        ∎)))
  traceRec-sound α β (suc (suc n)) = begin
      (α + β) * traceRec α β (suc n) + (- ((α * β) * traceRec α β n))
        ≈⟨ +-cong (*-congˡ (traceRec-sound α β (suc n))) (-‿cong (*-congˡ (traceRec-sound α β n))) ⟩
      (α + β) * traceSum α β (suc (suc n)) + (- ((α * β) * traceSum α β (suc n)))
        ≈˘⟨ newton-step α β (suc n) ⟩
      traceSum α β (suc n +ℕ 2)
        ≡⟨ ≡.cong (traceSum α β) (n+2≡ssn (suc n)) ⟩
      traceSum α β (suc (suc (suc n)))
        ∎

--------------------------------------------------------------------------------
-- §2 ℤ 实例
--------------------------------------------------------------------------------

-- ℤ 的运算符放在 Newton 模块之后才 open：环包的 _+_ / _*_ 只在 Newton 内部可见，
-- 两者同在一个作用域会歧义。
open import Data.Integer using (ℤ; _+_; _-_; _*_)

powℤ : ℕ → ℤ → ℤ
powℤ = Newton.pow ℤ-comring

traceSumℤ : ℤ → ℤ → ℕ → ℤ
traceSumℤ = Newton.traceSum ℤ-comring

traceRecℤ : ℤ → ℤ → ℕ → ℤ
traceRecℤ = Newton.traceRec ℤ-comring

-- ★ ℤ 上的牛顿递推（ℤ 的 x - y 定义即 x + (- y)，与抽象环的写法定义等价）
newton-rec : ∀ α β n →
  traceSumℤ α β (n +ℕ 2) ≡ (α + β) * traceSumℤ α β (suc n) - (α * β) * traceSumℤ α β n
newton-rec = Newton.newton-step ℤ-comring

traceRecℤ-sound : ∀ α β n → traceRecℤ α β n ≡ traceSumℤ α β (suc n)
traceRecℤ-sound = Newton.traceRec-sound ℤ-comring

-- 闭项读数不在这里手写：统一放检查件 engineering/kernel_checks/CheckMethodChain.agda，
-- 数值由 probe-method-chain/gen_method_chain.py 的 Python 镜像算出（数值不手打）。
