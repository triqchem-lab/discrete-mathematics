{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- 探针（预期慢，不要放进门禁或循环）：内核的转换检查在「span-distinct? 的第一个参数只差一个定义展开」时极慢的最小复现。
-- 与 ConvSlowOk.agda 同样的写法（q 是模块参数，k 是变元，proj₁ (q k) 卡住），只有一处不同：
-- 目标是 span-distinct? (r₁ q k) (proj₂ (q k))，即第一个参数只差写法（r₁ q k = proj₁ (q k)，差一个定义展开），
-- 第二个参数逐字相同。
-- 预期（2026-12-16）：45 秒的超时内跑不完（被 alarm 杀掉）。同一形状下只有第二个参数差写法则是秒级（ConvSlowOk.agda）。
-- 这里只断言「实测如此」。为什么第一个参数特殊，没有读内核代码去确认 [未验证·机制推测]。
-- 运行（带超时；读数见 README「kernel-eval」一节）：
-- perl -e 'alarm shift; exec @ARGV' 45 agda --no-write-interfaces -i src -i engineering/kernel_checks/probe-27-bridge/kernel-eval
--     engineering/kernel_checks/probe-27-bridge/kernel-eval/ConvSlowSlow.agda
module ConvSlowSlow where

open import Data.Bool using (Bool; true)
open import Data.Fin using (Fin)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Logic.F27Copies using (span-distinct?)

r₁ : (Fin 2 → Mat₃ × Mat₃) → Fin 2 → Mat₃
r₁ q k = proj₁ (q k)

-- 第一个参数差写法：假设写在展开形上、目标是折叠形；第二个参数逐字相同
module FirstArgFoldedOnRight (q : Fin 2 → Mat₃ × Mat₃)
  (H : ∀ k → span-distinct? (proj₁ (q k)) (proj₂ (q k)) ≡ true) where

  t4 : ∀ k → span-distinct? (r₁ q k) (proj₂ (q k)) ≡ true
  t4 = H
