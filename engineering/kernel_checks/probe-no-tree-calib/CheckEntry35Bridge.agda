{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | CheckEntry35Bridge — 通用构造器在轨道 35 上的回归（校准步骤 1b）。
-- 与 CheckOrbit35NoTree2 同一份 19 条记录、同一个搜索, 换成参数化的 NoTreeBuild.Build。
-- 过的标准: stats = (3789, 2663, 11); 定理陈述与 TensorRankLeaves3Heavy35GF3.agda:79 逐字相同。
module CheckEntry35Bridge where

open import Data.Nat using (ℕ; zero; suc; _≤_; z≤n; s≤s)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Maybe using (Maybe; nothing)
open import Data.Product using (Σ; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Sovereign.Base.Trit using (Trit)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (TB)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3 using (rank-ix)
open import Sovereign.Algebra.LinearAlgebra.TensorRankBacktrackGF3 using (BT; ε)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy35DataGF3
open import NoTreeBuild
open import Entry35BridgeData

module B35 = NoTreeBuild.Build 12 10 3 ω₃₅ (Pos 3) (Out 3) T₃₅ 19 tyE tyA tySel tySelOk tyHB tyHyp
open B35

-- rootBuild 先落成 root, 之后只用 root 与 tree。实测（截段探针, probe_cost_split.py）: 每一处需要求值的提及都会让内核把搜索
-- 重算一遍（零参闭定义与模块参数化的应用都一样, 不缓存）; 而「tree / 定理」这一段用 boundOf tree 代替 bound rootHasTree 之后,
-- 从 19.2 秒降到 0.5 秒（2026-12-17, 轨道 35 的桥接件）——机理没有查。
root : Maybe (BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ zero ε 13)
root = rootBuild

rootHasTree : root ≢ nothing
rootHasTree ()

tree₃₅-gen : BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ zero ε 13
tree₃₅-gen = getTree root rootHasTree

V₃₅-bound-gen : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₃₅) r → 12 ≤ r
V₃₅-bound-gen r ρ = boundOf tree₃₅-gen cov₃₅ r (rank-ix B₃₅ ρ)

stats₃₅ : statsOf tree₃₅-gen ≡ ⟨ 3789 , 2663 , 11 ⟩
stats₃₅ = refl
