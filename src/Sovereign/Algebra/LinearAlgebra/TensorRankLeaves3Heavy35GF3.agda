{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy35GF3
-- M55 的重条目分册: 证书里 d = 3 的一条 backtracking 条目（轨道 35, 界 12）进内核 ——
-- 回溯树建在 M49 上, 平面叶子经 M54 的搬运定理（2026-11-29 登记; 立项书 F-T8b 第三步; 用户同意花这个编译时间）。
--
-- 数学背景
--   做法与 TensorRankLeaves3TreeGF3（M55, 轻条目）完全相同, 数学背景见那里, 这里不重复; 生成器也是同一个。
--   这一条: 2663 片叶子（直线 559、平面 2104）、3789 个内部节点、13 个平面块（每条恰 13 个 = V 的 13 个超平面; 有转置的 1 个）;
--   树里有叶子只选路径的一部分（一般 mask）; mask 的格数分布 {2: 420, 3: 2243}; 10 个块用共用的正交性表, 其余逐片写。
--   目标平面: 轨道 5（forced, 9）; 轨道 7（flatten, 9）; 轨道 11（backtracking, 10）; 轨道 14（backtracking, 10）。
--   模块的组织: 2663 片叶子, 超过 1000, 拆成三类模块 —— 共享数据（TensorRankLeaves3Heavy35DataGF3: 基、候选、覆盖表、平面块的四个矩阵、矩阵等式、正交性表与引理 hyp）, 树（TensorRankLeaves3Heavy35Part<k>GF3: 每个模块不超过 1000 片叶子, 这片子树的叶子的定义也在这里）, 主模块（本件: 把各部分接回去, 给出 V₃₅-bound）。
--   理由是编译的峰值内存: 不拆的话这一条的峰值太大; 全库门禁默认 8 路并行, 拆开后每个模块的峰值才降得下来（读数见 PROVEN §三十九）。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   ★★ V₃₅-bound: 轨道 35 上的张量至少 12 项。
--
-- 诚实边界
--   · 只是一条条目; 叶子的界都是下界, 不是真实秩。
--   · 见证 (q_l, q_t, s_r) 的来源是证书, 本件只做闭项核对, 不自己搜索群元素, 也不证明 W = {L·N·R}。
--   · 这是生成的数据（55 行）, 不打算手读; 要读的话从 V₃₅-bound 往上看。
--   · 不改进全空间的内核下界（仍是 11, M37）。
--
-- 复用（先查后写）: bt-sound·BT·BPath·idx-absurd(TensorRankBacktrackGF3, M49) / 数据与树模块（本分册）/
--   B<nm>·ω<nm>·cov<nm>·tree<nm> 等 / ≤-refl(stdlib)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy35GF3 where

open import Data.Nat using (ℕ; zero; suc; _≤_; _+_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (Σ; _,_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (TB)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanPiecesGF3 using (vec₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankBacktrackGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLineGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3TreeGF3 using (Bc₅; X₅; Y₅; eqBc₅)
open import Sovereign.Algebra.LinearAlgebra.TensorRankForced3GF3 using (B₅; V₅-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₇; V₇-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₁; V₁₁-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₄; V₁₄-bound)

open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy35DataGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy35Part0GF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy35Part1GF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy35Part2GF3
-- 树（与验证端的 DFS 逐条一致）: 根用 node, 其余节点用 upto（孩子表从大到小写）
tree₃₅ : BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ zero ε 13
tree₃₅ = node (s≤s (s≤s z≤n))
  (λ {
    fzero h → sub₃₅k₀t₀
  ; (fsuc fzero) h → sub₃₅k₀t₁
  ; (fsuc (fsuc fzero)) h → sub₃₅k₀t₂
  ; (fsuc (fsuc (fsuc fzero))) h → sub₃₅k₀t₃
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) h → sub₃₅k₀t₄
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) h → sub₃₅k₀t₅
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) h → sub₃₅k₀t₆
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) h → sub₃₅k₀t₇
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) h → sub₃₅k₀t₈
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) h → sub₃₅k₀t₉
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) h → sub₃₅k₁t₀
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) h → sub₃₅k₁t₁
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) h → sub₃₅k₂t₀
  })

-- ★★ 轨道 35 上的张量至少 12 项
V₃₅-bound : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₃₅) r → 12 ≤ r
V₃₅-bound r ρ = bt-sound ω₃₅ (Pos 3) (Out 3) T₃₅ fzero cov₃₅ tree₃₅ r (rank-ix B₃₅ ρ)
