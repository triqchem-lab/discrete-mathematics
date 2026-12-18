{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | CheckEntry151 — 轨道 151（d = 4, 界 12）经通用构造器 NoTreeBuild.Build 进内核（库外检查件, 2026-12-17; 由 gen_entry_notree.py 发射）。
-- 数据在 Entry151Data; 这里的树不存, 由内核把搜索重放出来。读数对账 R8: statsOf tree ≡ 登记的 Python 读数。
-- 与轨道 35 的手写件同一条搜索规则; 35 / 151 / 286 共用同一个构造器模块。
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module CheckEntry151 where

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
open import Entry151Data

module B151 = NoTreeBuild.Build 39 10 4 ω₁₅₁ (Pos 3) (Out 3) T₁₅₁ 47 tyE tyA sel₁₅₁ sel-ok₁₅₁ tyHB tyHyp
open B151

-- rootBuild 先落成 root, 之后只用 root 与 tree。实测（截段探针）: 每一处需要求值的提及都让内核重算一遍搜索（零参闭定义与
-- 模块参数化的应用都一样）; 「tree / 定理」这段用 boundOf tree 代替 bound rootHasTree 后从 19.2 秒降到 0.5 秒——机理没有查。
root₁₅₁ : Maybe (BT 40 12 4 ω₁₅₁ (Pos 3) (Out 3) T₁₅₁ zero ε 40)
root₁₅₁ = rootBuild

rootHasTree : root₁₅₁ ≢ nothing
rootHasTree ()

tree₁₅₁ : BT 40 12 4 ω₁₅₁ (Pos 3) (Out 3) T₁₅₁ zero ε 40
tree₁₅₁ = getTree root₁₅₁ rootHasTree

-- ★★ 轨道 151 上的张量至少 12 项（不存树; 通用构造器 + 型表 + bt-sound）
V₁₅₁-bound-no-tree : ∀ r → RankLE (Fin 4 → Trit) (Pos 3) (Out 3) (TB B₁₅₁) r → 12 ≤ r
V₁₅₁-bound-no-tree r ρ = boundOf tree₁₅₁ cov₁₅₁ r (rank-ix B₁₅₁ ρ)

-- R8: 内核自己求出来的树 = 登记的 Python 读数（expected_readings.py, 生成前写死）
stats₁₅₁ : statsOf tree₁₅₁ ≡ ⟨ 636 , 1577 , 9 ⟩
stats₁₅₁ = refl

