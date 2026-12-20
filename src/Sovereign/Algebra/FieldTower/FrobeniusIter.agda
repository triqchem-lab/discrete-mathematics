{-# OPTIONS --rewriting #-}

-- | Sovereign.Algebra.FieldTower.FrobeniusIter
-- 域元素层的 Frobenius 迭代：GF(27) 与 GF(9) 上的 σⁿ（σ = x ↦ x³）。
--
-- 数学背景：GF(3ᵏ)/GF(3) 的 Frobenius 自同构 σ(x) = x³ 生成 k 阶 Galois 群。
--   迭代满足 σⁿ(x) = x^(3ⁿ)（frobIter-char / frobIter9-char），σ 保持加法与乘法
--   （frobIter-add / frobIter-mul 及 GF9 对应件），σᵏ = id（frobIter-period 周期 3、
--   frobIter9-period 周期 2）。
--   库内的单步件（只引用、不改）：GF27.frobenius / frobenius-add / frobenius-mul /
--   frobenius-is-cube / frobenius³-id；GF9.galoisConjugate / galoisConjugate-add /
--   galoisConjugate-mul / frobenius-is-cube / galoisConjugate² / gf9-pow。
--   本模块把单步件迭代成对一切 n 成立的定理。
--
-- 「Frobenius」在这里的含义（重要）：只指**域元素层**的自同构 σ(x) = x³，
--   与曲线 Frobenius 的本征值层（Weil q-数 π ∈ Z[ω]，见
--   Application.Problems.RH.WitnessViaFrobenius）是两回事。
--   规范 docs/数学大厦底层更新-离散连续界面规范-v7.0.md §2.3 禁止把 ω 等同于 GF(9) 的 α。
--   本模块与 WitnessViaFrobenius 互不 import，也不提供两层之间的桥。
--
-- 本件（0 postulate / 0 条 REWRITE 规则；--rewriting 旗标由 GF27 / GF9 传染）：
--   §1 GF27：pow27 / pow27-add / frobIter / frobIter-char / frobIter-add / frobIter-mul /
--            frobIter-comp / frobIter-period（及 n + 3 写法 frobIter-period-add）/
--            frobIter-order-1 / frobIter-order-2
--   §2 GF9 ：frobIter9 / gf9-pow-add / frobIter9-char / frobIter9-add / frobIter9-mul /
--            frobIter9-comp / frobIter9-period（及 n + 2 写法 frobIter9-period-add）/
--            frobIter9-order-1
--
-- 诚实边界：
--   · 「确阶」只在见证元 alpha 上陈述：frobIter-order-1 / frobIter-order-2 给出
--     σ(alpha) ≢ alpha、σ²(alpha) ≢ alpha，合上 frobenius³-id 即 σ 的阶恰为 3
--     （σ ≠ id 且 σ² ≠ id）。没有陈述「每个不在 GF(3) 里的 x 轨道长恰为 3」。
--   · GF(81) / GF(243) / GF(729) 的 σⁿ 本模块没有做（库内没有统一的 GaloisField 接口，
--     只能按域各写一份）。
--   · 与 Logic.Group81.frobPow、Algebra.GF9FrobeniusC4.alphaPow（状态层 / 展示层）之间
--     本模块不提供桥。
--   · 闭读数（α 的 σ 轨道等）不在这里手写：统一放检查件 engineering/kernel_checks/
--     CheckMethodChain.agda，数值由 probe-method-chain/gen_method_chain.py 的 Python 镜像算出。

module Sovereign.Algebra.FieldTower.FrobeniusIter where

open import Data.Nat using (ℕ; zero; suc; _+_; _^_)
import Data.Nat.Properties as ℕp
open import Relation.Binary.PropositionalEquality using
  (_≡_; _≢_; refl; sym; trans; cong; module ≡-Reasoning)
open ≡-Reasoning
import Sovereign.Algebra.FieldTower.GF27 as G27
import Sovereign.Algebra.FieldTower.GF9 as G9

--------------------------------------------------------------------------------
-- §1 GF(27)：σ 的阶 3
--------------------------------------------------------------------------------

-- 幂 xⁿ（GF27.agda 自己没有幂函数；与 GF9.gf9-pow 同形）
pow27 : G27.GF27 → ℕ → G27.GF27
pow27 x zero = G27.gf27-one
pow27 x (suc n) = x G27.*gf27 pow27 x n

pow27-add : ∀ x m n → pow27 x (m + n) ≡ pow27 x m G27.*gf27 pow27 x n
pow27-add x zero n = sym (G27.*gf27-identityˡ (pow27 x n))
pow27-add x (suc m) n = begin
    x G27.*gf27 pow27 x (m + n)
      ≡⟨ cong (λ z → x G27.*gf27 z) (pow27-add x m n) ⟩
    x G27.*gf27 (pow27 x m G27.*gf27 pow27 x n)
      ≡⟨ sym (G27.*gf27-assoc x (pow27 x m) (pow27 x n)) ⟩
    (x G27.*gf27 pow27 x m) G27.*gf27 pow27 x n
      ∎

-- σⁿ：迭代 n 次
frobIter : ℕ → G27.GF27 → G27.GF27
frobIter zero x = x
frobIter (suc n) x = G27.frobenius (frobIter n x)

-- ★ σⁿ(x) = x^(3ⁿ)
frobIter-char : ∀ n x → frobIter n x ≡ pow27 x (3 ^ n)
frobIter-char zero x = sym (G27.*gf27-identityʳ x)
frobIter-char (suc n) x = begin
    frobIter (suc n) x
      ≡⟨ cong G27.frobenius (frobIter-char n x) ⟩
    G27.frobenius (pow27 x a)
      ≡⟨ G27.frobenius-is-cube (pow27 x a) ⟩
    pow27 x a G27.*gf27 (pow27 x a G27.*gf27 pow27 x a)
      ≡˘⟨ cube ⟩
    pow27 x (3 ^ suc n)
      ∎
  where
  a : ℕ
  a = 3 ^ n

  -- 3^(n+1) 的定义范式：_*_ 对第一参递归，3 * a = a + (a + (a + 0))
  three-pow-suc : 3 ^ suc n ≡ a + (a + (a + zero))
  three-pow-suc = refl

  cube : pow27 x (3 ^ suc n) ≡ pow27 x a G27.*gf27 (pow27 x a G27.*gf27 pow27 x a)
  cube = begin
      pow27 x (3 ^ suc n)
        ≡⟨ cong (pow27 x) three-pow-suc ⟩
      pow27 x (a + (a + (a + zero)))
        ≡⟨ pow27-add x a (a + (a + zero)) ⟩
      pow27 x a G27.*gf27 pow27 x (a + (a + zero))
        ≡⟨ cong (λ z → pow27 x a G27.*gf27 z) (pow27-add x a (a + zero)) ⟩
      pow27 x a G27.*gf27 (pow27 x a G27.*gf27 pow27 x (a + zero))
        ≡⟨ cong (λ z → pow27 x a G27.*gf27 (pow27 x a G27.*gf27 z)) (pow27-add x a zero) ⟩
      pow27 x a G27.*gf27 (pow27 x a G27.*gf27 (pow27 x a G27.*gf27 pow27 x zero))
        ≡⟨ cong (λ z → pow27 x a G27.*gf27 (pow27 x a G27.*gf27 z))
                 (G27.*gf27-identityʳ (pow27 x a)) ⟩
      pow27 x a G27.*gf27 (pow27 x a G27.*gf27 pow27 x a)
        ∎

-- ★ σⁿ 保加法
frobIter-add : ∀ n x y → frobIter n (x G27.+gf27 y) ≡ frobIter n x G27.+gf27 frobIter n y
frobIter-add zero x y = refl
frobIter-add (suc n) x y = begin
    frobIter (suc n) (x G27.+gf27 y)
      ≡⟨ cong G27.frobenius (frobIter-add n x y) ⟩
    G27.frobenius (frobIter n x G27.+gf27 frobIter n y)
      ≡⟨ G27.frobenius-add (frobIter n x) (frobIter n y) ⟩
    G27.frobenius (frobIter n x) G27.+gf27 G27.frobenius (frobIter n y)
      ∎

-- ★ σⁿ 保乘法
frobIter-mul : ∀ n x y → frobIter n (x G27.*gf27 y) ≡ frobIter n x G27.*gf27 frobIter n y
frobIter-mul zero x y = refl
frobIter-mul (suc n) x y = begin
    frobIter (suc n) (x G27.*gf27 y)
      ≡⟨ cong G27.frobenius (frobIter-mul n x y) ⟩
    G27.frobenius (frobIter n x G27.*gf27 frobIter n y)
      ≡⟨ G27.frobenius-mul (frobIter n x) (frobIter n y) ⟩
    G27.frobenius (frobIter n x) G27.*gf27 G27.frobenius (frobIter n y)
      ∎

-- 迭代的合成：先迭代 n 次再迭代 m 次 = 迭代 m + n 次
frobIter-comp : ∀ m n x → frobIter (m + n) x ≡ frobIter m (frobIter n x)
frobIter-comp zero n x = refl
frobIter-comp (suc m) n x = cong G27.frobenius (frobIter-comp m n x)

-- n + 3 的 suc 范式（_+_ 对第一参递归，变元 + 字面量不归约）
n+3≡sss : ∀ n → n + 3 ≡ suc (suc (suc n))
n+3≡sss n =
  trans (ℕp.+-suc n 2)
    (trans (cong suc (ℕp.+-suc n 1))
      (trans (cong (λ k → suc (suc k)) (ℕp.+-suc n zero))
             (cong (λ k → suc (suc (suc k))) (ℕp.+-identityʳ n))))

-- ★ 周期 3：σ³∘σⁿ = σⁿ
frobIter-period : ∀ n x → frobIter (suc (suc (suc n))) x ≡ frobIter n x
frobIter-period n x = G27.frobenius³-id (frobIter n x)

-- 同一条定理的 n + 3 写法
frobIter-period-add : ∀ n x → frobIter (n + 3) x ≡ frobIter n x
frobIter-period-add n x =
  trans (cong (λ k → frobIter k x) (n+3≡sss n)) (frobIter-period n x)

-- 确阶 3 的两半：σ(alpha) ≠ alpha、σ²(alpha) ≠ alpha
-- （两端都是闭的三元组字面量，分量上的构造子冲突，空模式）
frobIter-order-1 : frobIter 1 G27.alpha ≢ G27.alpha
frobIter-order-1 ()

frobIter-order-2 : frobIter 2 G27.alpha ≢ G27.alpha
frobIter-order-2 ()

--------------------------------------------------------------------------------
-- §2 GF(9)：σ 的阶 2（σ = Galois 共轭 a + bα ↦ a − bα）
--------------------------------------------------------------------------------

-- n + 2 的 suc 范式（同 n+3≡sss 的理由）
n+2≡ss : ∀ n → n + 2 ≡ suc (suc n)
n+2≡ss n =
  trans (ℕp.+-suc n 1)
    (trans (cong suc (ℕp.+-suc n zero)) (cong (λ k → suc (suc k)) (ℕp.+-identityʳ n)))

-- GF9.agda 的 gf9-pow 与本模块的 pow27 同形；这里只补它的加法分解
gf9-pow-add : ∀ x m n →
  G9.gf9-pow x (m + n) ≡ G9.gf9-pow x m G9.*gf9 G9.gf9-pow x n
gf9-pow-add x zero n = sym (G9.*gf9-identityˡ (G9.gf9-pow x n))
gf9-pow-add x (suc m) n = begin
    x G9.*gf9 G9.gf9-pow x (m + n)
      ≡⟨ cong (λ z → x G9.*gf9 z) (gf9-pow-add x m n) ⟩
    x G9.*gf9 (G9.gf9-pow x m G9.*gf9 G9.gf9-pow x n)
      ≡⟨ sym (G9.*gf9-assoc x (G9.gf9-pow x m) (G9.gf9-pow x n)) ⟩
    (x G9.*gf9 G9.gf9-pow x m) G9.*gf9 G9.gf9-pow x n
      ∎

frobIter9 : ℕ → G9.GF9 → G9.GF9
frobIter9 zero x = x
frobIter9 (suc n) x = G9.galoisConjugate (frobIter9 n x)

-- ★ σⁿ(x) = x^(3ⁿ)
frobIter9-char : ∀ n x → frobIter9 n x ≡ G9.gf9-pow x (3 ^ n)
frobIter9-char zero x = sym (G9.*gf9-identityʳ x)
frobIter9-char (suc n) x = begin
    frobIter9 (suc n) x
      ≡⟨ cong G9.galoisConjugate (frobIter9-char n x) ⟩
    G9.galoisConjugate (G9.gf9-pow x a)
      ≡⟨ G9.frobenius-is-cube (G9.gf9-pow x a) ⟩
    G9.gf9-pow x a G9.*gf9 (G9.gf9-pow x a G9.*gf9 G9.gf9-pow x a)
      ≡˘⟨ cube ⟩
    G9.gf9-pow x (3 ^ suc n)
      ∎
  where
  a : ℕ
  a = 3 ^ n

  three-pow-suc : 3 ^ suc n ≡ a + (a + (a + zero))
  three-pow-suc = refl

  cube : G9.gf9-pow x (3 ^ suc n) ≡
          G9.gf9-pow x a G9.*gf9 (G9.gf9-pow x a G9.*gf9 G9.gf9-pow x a)
  cube = begin
      G9.gf9-pow x (3 ^ suc n)
        ≡⟨ cong (G9.gf9-pow x) three-pow-suc ⟩
      G9.gf9-pow x (a + (a + (a + zero)))
        ≡⟨ gf9-pow-add x a (a + (a + zero)) ⟩
      G9.gf9-pow x a G9.*gf9 G9.gf9-pow x (a + (a + zero))
        ≡⟨ cong (λ z → G9.gf9-pow x a G9.*gf9 z) (gf9-pow-add x a (a + zero)) ⟩
      G9.gf9-pow x a G9.*gf9 (G9.gf9-pow x a G9.*gf9 G9.gf9-pow x (a + zero))
        ≡⟨ cong (λ z → G9.gf9-pow x a G9.*gf9 (G9.gf9-pow x a G9.*gf9 z)) (gf9-pow-add x a zero) ⟩
      G9.gf9-pow x a G9.*gf9 (G9.gf9-pow x a G9.*gf9 (G9.gf9-pow x a G9.*gf9 G9.gf9-pow x zero))
        ≡⟨ cong (λ z → G9.gf9-pow x a G9.*gf9 (G9.gf9-pow x a G9.*gf9 z))
                 (G9.*gf9-identityʳ (G9.gf9-pow x a)) ⟩
      G9.gf9-pow x a G9.*gf9 (G9.gf9-pow x a G9.*gf9 G9.gf9-pow x a)
        ∎

-- ★ σⁿ 保加法
frobIter9-add : ∀ n x y → frobIter9 n (x G9.+gf9 y) ≡ frobIter9 n x G9.+gf9 frobIter9 n y
frobIter9-add zero x y = refl
frobIter9-add (suc n) x y = begin
    frobIter9 (suc n) (x G9.+gf9 y)
      ≡⟨ cong G9.galoisConjugate (frobIter9-add n x y) ⟩
    G9.galoisConjugate (frobIter9 n x G9.+gf9 frobIter9 n y)
      ≡⟨ G9.galoisConjugate-add (frobIter9 n x) (frobIter9 n y) ⟩
    G9.galoisConjugate (frobIter9 n x) G9.+gf9 G9.galoisConjugate (frobIter9 n y)
      ∎

-- ★ σⁿ 保乘法
frobIter9-mul : ∀ n x y → frobIter9 n (x G9.*gf9 y) ≡ frobIter9 n x G9.*gf9 frobIter9 n y
frobIter9-mul zero x y = refl
frobIter9-mul (suc n) x y = begin
    frobIter9 (suc n) (x G9.*gf9 y)
      ≡⟨ cong G9.galoisConjugate (frobIter9-mul n x y) ⟩
    G9.galoisConjugate (frobIter9 n x G9.*gf9 frobIter9 n y)
      ≡⟨ G9.galoisConjugate-mul (frobIter9 n x) (frobIter9 n y) ⟩
    G9.galoisConjugate (frobIter9 n x) G9.*gf9 G9.galoisConjugate (frobIter9 n y)
      ∎

frobIter9-comp : ∀ m n x → frobIter9 (m + n) x ≡ frobIter9 m (frobIter9 n x)
frobIter9-comp zero n x = refl
frobIter9-comp (suc m) n x = cong G9.galoisConjugate (frobIter9-comp m n x)

-- ★ 周期 2：σ²∘σⁿ = σⁿ
frobIter9-period : ∀ n x → frobIter9 (suc (suc n)) x ≡ frobIter9 n x
frobIter9-period n x = G9.galoisConjugate² (frobIter9 n x)

-- 同一条定理的 n + 2 写法
frobIter9-period-add : ∀ n x → frobIter9 (n + 2) x ≡ frobIter9 n x
frobIter9-period-add n x =
  trans (cong (λ k → frobIter9 k x) (n+2≡ss n)) (frobIter9-period n x)

-- 确阶 2 的另一半：σ(alpha) ≠ alpha
frobIter9-order-1 : frobIter9 1 G9.alpha ≢ G9.alpha
frobIter9-order-1 ()
