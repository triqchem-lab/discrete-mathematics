{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- 基线探针：只加载 CheckOrbit35NoTree2 的完整 import 闭包，不含任何业务定义。
-- 用于把「闭包加载」与「搜索求值」的墙钟拆开。
module probe-closure35 where

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; m≤m+n; +-suc; _≤?_)
open import Data.Fin using (Fin; toℕ; fromℕ; fromℕ<; inject₁) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (_≟_; suc-injective)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Sovereign.Base.Trit using (Trit; T₀; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (TB)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3 using (rank-ix)
open import Sovereign.Algebra.LinearAlgebra.TensorRankBacktrackGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy35DataGF3
open import Orbit35NoTreeLineData

closure35-loaded : ℕ
closure35-loaded = 12
