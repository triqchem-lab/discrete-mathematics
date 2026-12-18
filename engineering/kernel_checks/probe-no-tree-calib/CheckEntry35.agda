{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | CheckEntry35 — 轨道 35（d = 3, 界 12）经通用构造器 NoTreeBuild.Build 进内核（库外检查件, 2026-12-17; 由 gen_entry_notree.py 发射）。
-- 数据在 Entry35Data; 这里的树不存, 由内核把搜索重放出来。读数对账 R8: statsOf tree ≡ 登记的 Python 读数。
-- 与轨道 35 的手写件同一条搜索规则; 35 / 151 / 286 共用同一个构造器模块。
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module CheckEntry35 where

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
open import Entry35Data

module B35 = NoTreeBuild.Build 12 10 3 ω₃₅ (Pos 3) (Out 3) T₃₅ 19 tyE tyA sel₃₅ sel-ok₃₅ tyHB tyHyp
open B35

-- rootBuild 先落成 root, 之后只用 root 与 tree。实测（截段探针）: 每一处需要求值的提及都让内核重算一遍搜索（零参闭定义与
-- 模块参数化的应用都一样）; 「tree / 定理」这段用 boundOf tree 代替 bound rootHasTree 后从 19.2 秒降到 0.5 秒——机理没有查。
root₃₅ : Maybe (BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ zero ε 13)
root₃₅ = rootBuild

rootHasTree : root₃₅ ≢ nothing
rootHasTree ()

tree₃₅ : BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ zero ε 13
tree₃₅ = getTree root₃₅ rootHasTree

-- ★★ 轨道 35 上的张量至少 12 项（不存树; 通用构造器 + 型表 + bt-sound）
V₃₅-bound-no-tree : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₃₅) r → 12 ≤ r
V₃₅-bound-no-tree r ρ = boundOf tree₃₅ cov₃₅ r (rank-ix B₃₅ ρ)

-- R8: 内核自己求出来的树 = 登记的 Python 读数（expected_readings.py, 生成前写死）
stats₃₅ : statsOf tree₃₅ ≡ ⟨ 3789 , 2663 , 11 ⟩
stats₃₅ = refl

