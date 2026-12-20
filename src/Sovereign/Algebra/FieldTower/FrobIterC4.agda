{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.FieldTower.FrobIterC4
-- GF(9) 桥：域元素层的 Frobenius 迭代（FrobeniusIter.frobIter9）落到 C₄ = ⟨α⟩ 上——
-- 偶数次迭代是恒等，奇数次迭代是取逆。
--
-- 数学背景：GF(9) = GF(3)[α]/(α²+1)，galoisConjugate (a , b) = (a , −b) 就是 σ(x) = x³
--   （GF9.frobenius-is-cube），σ² = id（GF9.galoisConjugate²）。
--   C₄ = ⟨α⟩ 的四个元素列成幂表 GF9FrobeniusC4.alphaPow : Fin 4 → GF9，取逆是 inv4 : Fin 4 → Fin 4；
--   σ 在 C₄ 上逐元素等于取逆（GF9FrobeniusC4.frob9-c4-action），x·σ(x) = 1（GF9FrobeniusC4.frob9-c4-inverse）。
--
-- 定位（两件此前互不 import；本模块只把它们接起来，既有件只引用、不改）：
--   · Algebra/FieldTower/FrobeniusIter（M1）：迭代 frobIter9 n 与周期 2（frobIter9-period）；
--   · Algebra/GF9FrobeniusC4：C₄ 的幂表、取逆、单步 σ 的作用。
--   不新增数学：
--   · c4-alphaPow-pow：幂表 alphaPow k 就是 α 的自然数幂 gf9-pow α k；
--   · ★ c4-even：σ^(2m) 在 C₄ 上是恒等；★ c4-odd：σ^(2m+1) 在 C₄ 上是取逆；
--   · c4-sigma：n = 1 时与既有的 frob9-c4-action 是同一句话（桥的两头说的是同一件事）；
--   · c4-odd-inverse / c4-even-square：代数形式——x·σ^(2m+1)(x) = 1，x·σ^(2m)(x) = x·x。
--
-- 本件（0 postulate / 0 条 REWRITE 规则；--rewriting 旗标由 GF9 / FrobeniusIter 传染）：
--   名字一律带 c4- 前缀，★ 定理也带（沿用 EigenPowerNorm 的做法）。
--   §1 c4-alphaPow-pow   §2 ★ c4-even / ★ c4-odd / c4-sigma   §3 c4-odd-inverse / c4-even-square
--
-- 诚实边界：
--   · 只对 C₄ 的四个元素陈述。GF(9) 的一般元素上 σⁿ 的性质（σⁿ(x) = x^(3ⁿ)、保加法、保乘法、周期 2）
--     全部在 FrobeniusIter，本模块不重复。
--   · σ 是域自同构，不是群反转，也不是 12 律的相位时钟（范畴红线见 GF9FrobeniusC4 头注）。
--   · 与域元素层的 GF(27) 一侧、状态层（Logic.Transition27.frob27）之间本模块没有桥；
--     状态层的桥在 Logic.FrobIterBridge27。
--   · 闭读数（σⁿ 在 α 上的闭值）不在这里手写：统一放检查件 engineering/kernel_checks/CheckMethodChain.agda，
--     数值由 probe-method-chain/gen_method_chain.py 的 Python 镜像算出。

module Sovereign.Algebra.FieldTower.FrobIterC4 where

open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Nat.Properties using (+-suc)
open import Data.Fin using (Fin; zero; suc; toℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
import Sovereign.Algebra.FieldTower.GF9 as G9
import Sovereign.Algebra.FieldTower.FrobeniusIter as F
import Sovereign.Algebra.GF9FrobeniusC4 as C4

--------------------------------------------------------------------------------
-- §1 C₄ 的幂表就是 α 的自然数幂
--------------------------------------------------------------------------------

-- alphaPow k ≡ αᵏ（k = 0, 1, 2, 3 逐个算）
c4-alphaPow-pow : ∀ k → C4.alphaPow k ≡ G9.gf9-pow G9.alpha (toℕ k)
c4-alphaPow-pow zero = refl
c4-alphaPow-pow (suc zero) = sym (G9.*gf9-identityʳ G9.alpha)
c4-alphaPow-pow (suc (suc zero)) = cong (λ z → G9.alpha G9.*gf9 z) (G9.*gf9-identityʳ G9.alpha)
c4-alphaPow-pow (suc (suc (suc zero))) =
  trans (sym (G9.*gf9-assoc G9.alpha G9.alpha G9.alpha))
       (cong (λ z → G9.alpha G9.*gf9 z) (c4-alphaPow-pow (suc (suc zero))))

--------------------------------------------------------------------------------
-- §2 迭代在 C₄ 上的作用：偶数次恒等，奇数次取逆
--------------------------------------------------------------------------------

-- ★ σ^(2m) 在 C₄ 上是恒等（对 m 归纳；每一步用 M1 的周期 2）
c4-even : ∀ m k → F.frobIter9 (m + m) (C4.alphaPow k) ≡ C4.alphaPow k
c4-even zero k = refl
c4-even (suc m) k =
  trans (cong (λ z → F.frobIter9 z (C4.alphaPow k)) (cong suc (+-suc m m)))
       (trans (F.frobIter9-period (m + m) (C4.alphaPow k)) (c4-even m k))

-- ★ σ^(2m+1) 在 C₄ 上是取逆
c4-odd : ∀ m k → F.frobIter9 (suc (m + m)) (C4.alphaPow k) ≡ C4.alphaPow (C4.inv4 k)
c4-odd m k = trans (cong G9.galoisConjugate (c4-even m k)) (C4.frob9-c4-action k)

-- n = 1：与既有的 frob9-c4-action 逐字一致（桥的两头说的是同一件事）
c4-sigma : ∀ k → F.frobIter9 (suc zero) (C4.alphaPow k) ≡ C4.alphaPow (C4.inv4 k)
c4-sigma k = C4.frob9-c4-action k

--------------------------------------------------------------------------------
-- §3 代数形式
--------------------------------------------------------------------------------

-- x · σ^(2m+1)(x) = 1
c4-odd-inverse : ∀ m k →
  C4.alphaPow k G9.*gf9 F.frobIter9 (suc (m + m)) (C4.alphaPow k) ≡ G9.gf9-one
c4-odd-inverse m k =
  trans (cong (λ z → C4.alphaPow k G9.*gf9 z) (c4-odd m k))
       (trans (cong (λ z → C4.alphaPow k G9.*gf9 z) (sym (C4.frob9-c4-action k)))
              (C4.frob9-c4-inverse k))

-- x · σ^(2m)(x) = x · x
c4-even-square : ∀ m k →
  C4.alphaPow k G9.*gf9 F.frobIter9 (m + m) (C4.alphaPow k)
    ≡ C4.alphaPow k G9.*gf9 C4.alphaPow k
c4-even-square m k = cong (λ z → C4.alphaPow k G9.*gf9 z) (c4-even m k)
