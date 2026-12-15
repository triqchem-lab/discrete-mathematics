{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.Reach27
-- 27 状态机的可达关系与单轨性。
--
-- 数学背景
--   Reach27 是 5 条确定性转移（恒等、Frobenius、三个坐标步进，即 Transition27.Trans27）
--   的传递闭包。第 j 个坐标的步进只改第 j 个坐标，走 3 次回到原处（stepAt27³）。
--   从任一 s 出发，对第 2、1、0 个坐标依次走 diff3 z z′、diff3 y y′、diff3 x x′ 步就到 t：
--     ★ reach27-all : ∀ s t → Reach27 s t
--   即 27 个状态在本机自身转移的作用下恰是一条轨道（证明只用三个坐标步进，Frobenius 用不到）。
--
-- 用途（勘误-27状态机 §2 第 2 条的内核依据）
--   736 是 9 维矩阵空间 M₃(F₃) 的全部子空间在 GL₃(F₃)×GL₃(F₃)（⋊转置）下的轨道数（工程证书，
--   PROVEN §二十一 / §二十三），作用集与这里的 27 个点不同。本定理说明：把「27 状态机的轨道」
--   读成本机自身转移下的轨道，答案恰是 1，不是 736。
--   [直觉·未验证（未进内核）：27 个点在任何群作用下的轨道数 ≤ 27（每条轨道非空）；
--    要进内核需接到 Algebra.GroupTheory.OrbitPartition 的 #orbits 定义上。]
--
-- 复用（先查后写）
--   · Transition27：stepAt27 / frob27 / Trans27；T6CayleyGraph：succF3。
--   · 不复用 Synthesis.Graphs.Connectivity.Reachable：那是无向简单图的自反传递闭包
--     （Graph 要求 adj-sym 与 adj-irrefl），而本机的转移带自环（恒等）且不对称。
--   · diff3 的 9 条子句由 python3 -I engineering/kernel_checks/probe-27-bridge/gen_diff3.py 机械生成
--     （--check 与本文件逐字对账）；diff3-correct 在内核里穷尽 Fin 3 × Fin 3，表写错会被拒绝。
--
-- 0 postulate / 0 hole / 0 REWRITE 规则。
module Sovereign.Logic.Reach27 where

open import Data.Nat using (ℕ; zero; suc)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; trans; cong; cong₂; subst)

open import Sovereign.Synthesis.Homotopy.T6CayleyGraph using (succF3)
open import Sovereign.Logic.State27 using (State27)
open import Sovereign.Logic.Transition27
  using (stepAt27; frob27; Trans27; via-id; via-frob; via-step0; via-step1; via-step2)

--------------------------------------------------------------------------------
-- 1. 沿一个坐标走 k 步
--------------------------------------------------------------------------------

stepN27 : Fin 3 → ℕ → State27 → State27
stepN27 j zero    s = s
stepN27 j (suc k) s = stepAt27 j (stepN27 j k s)

succN : ℕ → Fin 3 → Fin 3
succN zero    a = a
succN (suc k) a = succF3 (succN k a)

-- 第 j 个坐标的步进只改第 j 个坐标（对 k 归纳）。
step027 : ∀ k a b c → stepN27 fzero k (a , b , c) ≡ (succN k a , b , c)
step027 zero    a b c = refl
step027 (suc k) a b c = trans (cong (stepAt27 fzero) (step027 k a b c)) refl

step127 : ∀ k a b c → stepN27 (fsuc fzero) k (a , b , c) ≡ (a , succN k b , c)
step127 zero    a b c = refl
step127 (suc k) a b c = trans (cong (stepAt27 (fsuc fzero)) (step127 k a b c)) refl

step227 : ∀ k a b c → stepN27 (fsuc (fsuc fzero)) k (a , b , c) ≡ (a , b , succN k c)
step227 zero    a b c = refl
step227 (suc k) a b c =
  trans (cong (stepAt27 (fsuc (fsuc fzero))) (step227 k a b c)) refl

--------------------------------------------------------------------------------
-- 2. 差值表：从 a 走到 a′ 要几步
--------------------------------------------------------------------------------

-- BEGIN diff3 (generated)
diff3 : Fin 3 → Fin 3 → ℕ
diff3 fzero fzero = 0
diff3 fzero (fsuc fzero) = 1
diff3 fzero (fsuc (fsuc fzero)) = 2
diff3 (fsuc fzero) fzero = 2
diff3 (fsuc fzero) (fsuc fzero) = 0
diff3 (fsuc fzero) (fsuc (fsuc fzero)) = 1
diff3 (fsuc (fsuc fzero)) fzero = 1
diff3 (fsuc (fsuc fzero)) (fsuc fzero) = 2
diff3 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = 0

diff3-correct : ∀ a a′ → succN (diff3 a a′) a ≡ a′
diff3-correct fzero fzero = refl
diff3-correct fzero (fsuc fzero) = refl
diff3-correct fzero (fsuc (fsuc fzero)) = refl
diff3-correct (fsuc fzero) fzero = refl
diff3-correct (fsuc fzero) (fsuc fzero) = refl
diff3-correct (fsuc fzero) (fsuc (fsuc fzero)) = refl
diff3-correct (fsuc (fsuc fzero)) fzero = refl
diff3-correct (fsuc (fsuc fzero)) (fsuc fzero) = refl
diff3-correct (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
-- END diff3 (generated)

--------------------------------------------------------------------------------
-- 3. 可达关系与单轨性
--------------------------------------------------------------------------------

-- 5 条转移的传递闭包。
data Reach27 : State27 → State27 → Set where
  r-id   : ∀ s → Reach27 s s
  r-step : ∀ j s → Reach27 s (stepAt27 j s)
  r-frob : ∀ s → Reach27 s (frob27 s)
  r-seq  : ∀ {s t u} → Reach27 s t → Reach27 t u → Reach27 s u

trans27→reach27 : ∀ {s t} → Trans27 s t → Reach27 s t
trans27→reach27 (via-id s)    = r-id s
trans27→reach27 (via-frob s)  = r-frob s
trans27→reach27 (via-step0 s) = r-step fzero s
trans27→reach27 (via-step1 s) = r-step (fsuc fzero) s
trans27→reach27 (via-step2 s) = r-step (fsuc (fsuc fzero)) s

reach-stepN27 : ∀ j k s → Reach27 s (stepN27 j k s)
reach-stepN27 j zero    s = r-id s
reach-stepN27 j (suc k) s =
  r-seq (reach-stepN27 j k s) (r-step j (stepN27 j k s))

-- ★ 任意两个状态互相可达：27 个状态恰是一条轨道。
reach27-all : ∀ s t → Reach27 s t
reach27-all (x , y , z) (x′ , y′ , z′) =
  subst (Reach27 (x , y , z)) final
    (r-seq (reach-stepN27 (fsuc (fsuc fzero)) (diff3 z z′) (x , y , z))
    (r-seq (reach-stepN27 (fsuc fzero) (diff3 y y′) W)
           (reach-stepN27 fzero (diff3 x x′)
             (stepN27 (fsuc fzero) (diff3 y y′) W))))
  where
  W : State27
  W = stepN27 (fsuc (fsuc fzero)) (diff3 z z′) (x , y , z)

  inner : stepN27 (fsuc fzero) (diff3 y y′) W ≡
          (x , succN (diff3 y y′) y , succN (diff3 z z′) z)
  inner =
    trans (cong (stepN27 (fsuc fzero) (diff3 y y′)) (step227 (diff3 z z′) x y z))
          (step127 (diff3 y y′) x y (succN (diff3 z z′) z))

  final : stepN27 fzero (diff3 x x′) (stepN27 (fsuc fzero) (diff3 y y′) W) ≡ (x′ , y′ , z′)
  final =
    trans (cong (stepN27 fzero (diff3 x x′)) inner)
          (trans (step027 (diff3 x x′) x (succN (diff3 y y′) y) (succN (diff3 z z′) z))
                 (cong₂ _,_ (diff3-correct x x′)
                   (cong₂ _,_ (diff3-correct y y′) (diff3-correct z z′))))
