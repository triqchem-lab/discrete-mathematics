{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- 探针（预期通过、且快）：内核的转换检查遇到「两个写法只差一个定义展开」时的快格（对照）。
-- 没有表：q 是模块参数（黑箱函数），k 是变元，所以 proj₁ (q k) 归约不了（卡住）。
-- 记 u₁ = proj₁ (q k)、u₂ = proj₂ (q k)（展开形）；r₁ q k、r₂ q k 是它们的折叠形（各差一个定义展开）。
-- 检验的只有一件事：模块参数 H 的类型能不能转成目标的类型（不用 postulate）。
--   t1：span-distinct? 的第二个参数差写法（假设写在展开形上）→ 秒级接受。
--   t2：span-distinct? 的第二个参数差写法（假设写在折叠形上）→ 秒级接受。
--   t3：mat≡ᵇ 的两个参数都差写法 → 秒级接受。
-- 慢的格子（span-distinct? 的第一个参数差写法，另一个参数相同或同样不同）单独放在 ConvSlowSlow.agda 里，
-- 那一格 45 秒内跑不完，不要与这一份放进同一个文件或同一个不带超时的循环。
-- 运行（2026-12-16 的读数见 README「kernel-eval」一节）：
-- agda --no-write-interfaces -i src -i engineering/kernel_checks/probe-27-bridge/kernel-eval
--     engineering/kernel_checks/probe-27-bridge/kernel-eval/ConvSlowOk.agda
module ConvSlowOk where

open import Data.Bool using (Bool; true)
open import Data.Fin using (Fin)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Logic.F27Copies using (mat≡ᵇ; span-distinct?)

r₁ : (Fin 2 → Mat₃ × Mat₃) → Fin 2 → Mat₃
r₁ q k = proj₁ (q k)

r₂ : (Fin 2 → Mat₃ × Mat₃) → Fin 2 → Mat₃
r₂ q k = proj₂ (q k)

-- 第二个参数差写法：假设写在展开形上、目标是折叠形
module SecondArgFoldedOnRight (q : Fin 2 → Mat₃ × Mat₃)
  (H : ∀ k → span-distinct? (proj₁ (q k)) (proj₂ (q k)) ≡ true) where

  t1 : ∀ k → span-distinct? (proj₁ (q k)) (r₂ q k) ≡ true
  t1 = H

-- 第二个参数差写法：假设写在折叠形上、目标是展开形
module SecondArgUnfoldedOnRight (q : Fin 2 → Mat₃ × Mat₃)
  (H : ∀ k → span-distinct? (r₁ q k) (r₂ q k) ≡ true) where

  t2 : ∀ k → span-distinct? (r₁ q k) (proj₂ (q k)) ≡ true
  t2 = H

-- 换成 mat≡ᵇ：两个参数都差写法
module MatEqBothDiffer (q : Fin 2 → Mat₃ × Mat₃)
  (H : ∀ k → mat≡ᵇ (proj₁ (q k)) (proj₂ (q k)) ≡ true) where

  t3 : ∀ k → mat≡ᵇ (r₁ q k) (r₂ q k) ≡ true
  t3 = H
