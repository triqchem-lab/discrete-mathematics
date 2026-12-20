{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.FrobIterBridge27
-- 状态层的干净桥：27 状态上的 Frobenius 迭代，经 st27-toGF 就是域元素层的 frobIter。
--
-- 数学背景：State27 = Fin 3 × Fin 3 × Fin 3 是 F₂₇ 元素集的坐标表示，st27-toGF / gfTo-st27 是它与 GF27
--   之间的双射（Logic.State27：st27-toGF-gfTo / gfTo-st27-toGF）。Logic.Transition27.frob27 是状态层的单步
--   Frobenius（定义就是 gfTo-st27 ∘ frobenius ∘ st27-toGF），frob27-toGF 给出它与域元素层单步的一致性。
--   Algebra/FieldTower/FrobeniusIter（M1）是域元素层的迭代 frobIter n，周期 3（frobIter-period-add）。
--   状态层此前没有「按自然数迭代」的对象（写之前全库检索 ℕ → State27 → State27 型的顶层定义与名字带 frob 的迭代件，
--   只找到本模块）：Logic.Group81.frobPow 的指数是 Fin 3，且它的闭包带 T6 的 postulate
--   （PROVEN §四十五 债务台账）。本模块定义状态层的迭代 frob27-iter 并接上 M1（既有件只引用、不改）：
--   · ★ frob27-iter-toGF：st27-toGF (frob27-iter n s) ≡ frobIter n (st27-toGF s)；
--   · frob27-iter-add：frob27-iter (m + n) s ≡ frob27-iter m (frob27-iter n s)（状态层自己归纳，不经桥）；
--   · ★ frob27-iter-period：frob27-iter (n + 3) s ≡ frob27-iter n s——经桥继承 M1 的周期 3。
--
-- 关于 frob27-iter-period（先说清楚它是什么、不是什么）：
--   · n = 0 的实例与既有的 Transition27.frob27³ 是同一句话（frob27 (frob27 (frob27 s)) ≡ s），不另起名字。
--   · 它只是既有单步件的结论按 n 迭代，不是新对象。[探针·未入库] 不走桥也有一行证明
--     （frob27-iter-add n 3 s 接 cong (frob27-iter n) (frob27³ s)；2026-12-20 在一次性探针里过内核，rc=0；
--     记录在 PROVEN §四十七）。这里走桥，为的是让 M1 的定理落到状态层，并让桥有一个能用的推论。
--   · 单射引理不另写：用既有的 Logic.TransInv27.st27-toGF-inj。
--
-- 本件（0 postulate / 0 条 REWRITE 规则；--rewriting 旗标由 GF27 / FrobeniusIter 传染）：
--   **不 import Logic.Group81**（用户 2026-12-20 裁决：接 Group81.frobPow 的桥不做，等 T6 工程债清理之后再说）。
--   名字一律带 frob27- 前缀，★ 定理也带（沿用 EigenPowerNorm 的做法）。
--   §1 frob27-iter   §2 ★ frob27-iter-toGF   §3 frob27-iter-add   §4 ★ frob27-iter-period
--
-- 诚实边界：
--   · 状态层的加法（Logic.TransInv27 的 add27）、frob27 对它的线性（Logic.FrobInv27 的 frob27-add）、
--     按 Fin 3 取幂的 Group81.frobPow 及其性质，本模块都没有搬成「按自然数迭代」的版本；
--     M1 的保加法 / 保乘法（frobIter-add / frobIter-mul）因此也没有状态层的对应件。
--   · frob27-iter 与 Group81.frobPow 的一致性没有定理。
--   · 闭读数不在这里手写：统一放检查件 engineering/kernel_checks/CheckMethodChain.agda，
--     数值由 probe-method-chain/gen_method_chain.py 的 Python 镜像算出。

module Sovereign.Logic.FrobIterBridge27 where

open import Data.Nat using (ℕ; zero; suc; _+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
import Sovereign.Algebra.FieldTower.GF27 as G27
import Sovereign.Algebra.FieldTower.FrobeniusIter as F
import Sovereign.Logic.State27 as S
import Sovereign.Logic.Transition27 as T
import Sovereign.Logic.TransInv27 as TI

--------------------------------------------------------------------------------
-- §1 状态层的 n 次 Frobenius
--------------------------------------------------------------------------------

frob27-iter : ℕ → S.State27 → S.State27
frob27-iter zero s = s
frob27-iter (suc n) s = T.frob27 (frob27-iter n s)

--------------------------------------------------------------------------------
-- §2 桥：状态层的迭代经 st27-toGF 就是域元素层的 frobIter
--------------------------------------------------------------------------------

-- ★ st27-toGF (frob27-iter n s) ≡ frobIter n (st27-toGF s)
frob27-iter-toGF : ∀ n s → S.st27-toGF (frob27-iter n s) ≡ F.frobIter n (S.st27-toGF s)
frob27-iter-toGF zero s = refl
frob27-iter-toGF (suc n) s =
  trans (T.frob27-toGF (frob27-iter n s)) (cong G27.frobenius (frob27-iter-toGF n s))

--------------------------------------------------------------------------------
-- §3 迭代的复合（状态层自己归纳，不经桥）
--------------------------------------------------------------------------------

frob27-iter-add : ∀ m n s → frob27-iter (m + n) s ≡ frob27-iter m (frob27-iter n s)
frob27-iter-add zero n s = refl
frob27-iter-add (suc m) n s = cong T.frob27 (frob27-iter-add m n s)

--------------------------------------------------------------------------------
-- §4 周期 3：经桥继承 M1 的 frobIter-period-add
--------------------------------------------------------------------------------

-- ★ frob27-iter (n + 3) s ≡ frob27-iter n s
frob27-iter-period : ∀ n s → frob27-iter (n + 3) s ≡ frob27-iter n s
frob27-iter-period n s =
  TI.st27-toGF-inj (frob27-iter (n + 3) s) (frob27-iter n s)
    (trans (frob27-iter-toGF (n + 3) s)
      (trans (F.frobIter-period-add n (S.st27-toGF s)) (sym (frob27-iter-toGF n s))))
