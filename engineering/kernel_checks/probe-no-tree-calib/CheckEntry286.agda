{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | CheckEntry286 — 轨道 286（d = 4, 界 13）经通用构造器 NoTreeBuild.Build 进内核（库外检查件, 2026-12-17; 由 gen_entry_notree.py 发射）。
-- 数据在 Entry286Data; 这里的树不存, 由内核把搜索重放出来。读数对账 R8: statsOf tree ≡ 登记的 Python 读数。
-- 与轨道 35 的手写件同一条搜索规则; 35 / 151 / 286 共用同一个构造器模块。
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module CheckEntry286 where

open import Data.Nat using (ℕ; zero; suc; _≤_; z≤n; s≤s)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Maybe using (nothing)
open import Data.Product using (Σ; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Sovereign.Base.Trit using (Trit)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (TB)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3 using (rank-ix)
open import Sovereign.Algebra.LinearAlgebra.TensorRankBacktrackGF3 using (BT; ε)
open import NoTreeBuild
open import Entry286Data

module B286 = NoTreeBuild.Build 39 11 4 ω₂₈₆ (Pos 3) (Out 3) T₂₈₆ 64 tyE tyA sel₂₈₆ sel-ok₂₈₆ tyHB tyHyp
open B286

-- rootBuild 先落成 root, 之后只用 root 与 tree。实测（截段探针）: 每一处需要求值的提及都让内核重算一遍搜索（零参闭定义与
-- 模块参数化的应用都一样）; 「tree / 定理」这段用 boundOf tree 代替 bound rootHasTree 后从 19.2 秒降到 0.5 秒——机理没有查。
root₂₈₆ : Maybe (BT 40 13 4 ω₂₈₆ (Pos 3) (Out 3) T₂₈₆ zero ε 40)
root₂₈₆ = rootBuild

rootHasTree : root₂₈₆ ≢ nothing
rootHasTree ()

tree₂₈₆ : BT 40 13 4 ω₂₈₆ (Pos 3) (Out 3) T₂₈₆ zero ε 40
tree₂₈₆ = getTree root₂₈₆ rootHasTree

-- ★★ 轨道 286 上的张量至少 13 项（不存树; 通用构造器 + 型表 + bt-sound）
V₂₈₆-bound-no-tree : ∀ r → RankLE (Fin 4 → Trit) (Pos 3) (Out 3) (TB B₂₈₆) r → 13 ≤ r
V₂₈₆-bound-no-tree r ρ = boundOf tree₂₈₆ cov₂₈₆ r (rank-ix B₂₈₆ ρ)

-- R8: 内核自己求出来的树 = 登记的 Python 读数（expected_readings.py, 生成前写死）
stats₂₈₆ : statsOf tree₂₈₆ ≡ ⟨ 14880 , 26595 , 12 ⟩
stats₂₈₆ = refl

