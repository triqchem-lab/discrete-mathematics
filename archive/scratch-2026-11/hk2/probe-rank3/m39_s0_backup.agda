{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.Matrix3SliceRankGF3
-- M39（F-T6d）: 切片的秩是矩阵秩的 3 倍 —— 切片分解的项数下界（2026-11-28 登记）。
--
-- 数学背景
--   M36 把首因子读成矩阵并取切片 SL A, 并证了 ★ SL-eval: SL A (a,b) (k′,k) = A k′ a·[b = k],
--   即 SL A = Aᵀ ⊗ I₃（9×9 的块对角阵 diag(Aᵀ, Aᵀ, Aᵀ)）。M38 的容量不等式需要「子空间里的非零矩阵
--   的切片至少多少个秩一项」。本件给出这个数: 若 SL A 是 m 个秩一项之和（M38 的 SliceSum A m）,
--   则 3·rk (rankF A) ≤ m（★★ SL-sum-rank）; 可逆矩阵至少 9 项（★★ SL-det≥9）。
--   证明分三步:
--     · ★ rows-le: SL A 是 m 个秩一项之和、且有 k 行（按 y 取的 z ↦ SL A y z）线性无关 ⟹ k ≤ m。
--       证法与 M38 的 ★ sub-le 同构: 取「第 t 项的系数在这 k 行上的值」Φ c t = Σₓ cₓ·sbₜ(yₓ); 两个系数向量的像相同
--       ⟹ 行组合相同（换序 + Fubini）⟹（行无关）系数相同; 于是 Φ 单射, 鸽笼给 k ≤ m。
--     · 行无关的见证, 三种情形: 单行看主元非零; 两行看一个非零的 2×2 子式（★ 消元 elim₂₀ / elim₂₁）;
--       三行看 det ≠ 0: 行相关（系数在某行非零）⟹ 该行是其余两行的组合 ⟹ A 是两片（row-dep→sum₂）⟹ det = 0。
--       见证由三步搜索 row-wit 给出, 与 M33 的 rankF 同形, 由 rk ≤ n 连接。
--     · ★ SL-rows: 切片的行 (a, b) 对应的是 A 的**列** a（Aᵀ 的行）, 所以见证取在 T₃ A 上:
--       行 (σₜ, b′) 在 (j, b) 处是 A j (σₜ)·δ(b′, b), 对 b′ 求和用 δ 挑出 b′ = b 的那一块。
--       转置不改变片数 / 行列式 / 交叉子式 / 秩（sumOf-ᵀ / det-ᵀ / xminor-ᵀ / rk-ᵀ）。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   · §1 sumFin-comb、RowsIndep、★ rows-le;
--   · §2 RowIndep、sum₃ / sumFin-sum₃ / sum₃-split / sumFin-sum₂、⊕-absorb、⊕-zero→⊖₂、row₁、pair、
--     elim₂₀、elim₂₁、row₂-strip、row₂、σ₂、lam、ℓ₂、rv₂、row-dep-isSum、row-dep→sum₂、id₃、row₃;
--   · §3 T₃、sumOf-ᵀ、rk-ᵀ、det-ᵀ、xminor-ᵀ、SL-y、★ SL-rows、row₀、RowWit、★ row-wit、
--     ★★ SL-sum-rank、rk-3、★★ SL-det≥9。
--
-- 诚实边界
--   · 本件不改进任何下界数字: 它给 M38 的容量不等式提供 n（切片至少 3·rk 项）, 数字要等具体的子空间。
--   · 行无关见证说的是 Aᵀ 的行（= A 的列）。我最初把切片的行读成了 A 的行, 类型检查指出 A j (σₜ) 与 A (σₜ) j 对不上,
--     才改成取在 T₃ A 上 —— 这一处的方向由检查器把关, 不是我事先想清楚的。
--   · row-wit 与 M33 的 rankF 是两段平行的三步搜索, 不共享代码; 两者的秩由 rk ≤ n 连接, 不依赖 rankF 的内部结构。
--   · TritSolver 只证整系数环恒等式、不知道 3 = 0（TritStdlibRing 头注）。§2 的消元恒等式
--     d₀·Δ − E₁·y + E₂·b = 0、d₁·Δ + E₁·x − E₂·a = 0 只用交换律; 我最初写的带系数 2 的版本过不了 refl, 已改。
--
-- 复用（先查后写）: SL·SL-eval·⊗-zero-cancel·neg≡T₂⊗·⊕T₂(Matrix3HyperplaneGF3, M36) /
--   SliceSum·sb·sc·slice-eq·lin-dim(Matrix3SubspaceGF3, M38) / xminor·o₀·o₁(Matrix3CrossGF3, M30) /
--   Mat₃·det₃(Matrix3DetGF3, M29) / SumOf·sumOf-0·det-sumOf≤2(Matrix3SumOfGF3, M30) /
--   ⊖-zero→≡·⊗-invʳ·factor₁(Matrix3Factor2GF3, M31) / factor₂₃(Matrix3Factor23GF3, M32) /
--   RankF·rk·upper·lower·rankF·find₁·find₂·nz?·≢-no·col-decomp₃(Matrix3RankGF3, M33) /
--   inv3(GF3RowOps) / sumFin-scale(TensorRankAlgebraGF3) /
--   sumFin-scale₃·δc-sym·sumFin-swap₃(TensorRankFlattenGF3, M16) / sumFin-combine(TensorRankPowGF3, M16) /
--   sumFin-add(GF3RankNullity) / δc·sumFin-δ(GF3Dim) / sumFin·sumFin-cong(GF3LaplacianN) /
--   combine-surjective·remQuot·remQuot-combine(stdlib Data.Fin / Data.Fin.Properties) /
--   ⊕-identityˡ·⊕-identityʳ·⊗-zeroˡ·⊗-zeroʳ·⊗-comm·⊗-assoc(Base/Trit) / TritSolver(RingTheory/TritStdlibRing)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.Matrix3SliceRankGF3 where

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _*_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-antisym; ≮⇒≥; <⇒≤pred; *-monoʳ-≤)
open import Data.Fin using (Fin; combine; remQuot) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (combine-surjective; remQuot-combine)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (Dec; yes; no; ¬_)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; negate; ⊕-identityˡ; ⊕-identityʳ; ⊕-comm; ⊗-assoc; ⊗-comm;
  ⊗-identityˡ; ⊗-identityʳ; ⊗-zeroˡ; ⊗-zeroʳ; ⊗-distribʳ-⊕)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver)
open TritSolver using (_:=_; _:+_; _:*_; :-_) renaming (con to conₜ)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin; sumFin-cong)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc; sumFin-δ)
open import Sovereign.Algebra.LinearAlgebra.GF3RankNullity using (sumFin-add)
open import Sovereign.Algebra.LinearAlgebra.GF3RowOps using (inv3)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out; mm)
open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (sumFin-scale)
open import Sovereign.Algebra.LinearAlgebra.TensorRankFlattenGF3 using (sumFin-scale₃; δc-sym; sumFin-swap₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPowGF3 using (sumFin-combine)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; det₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3CrossGF3 using (xminor; o₀; o₁)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SumOfGF3 using (SumOf; sumOf-0; det-sumOf≤2)
open import Sovereign.Algebra.LinearAlgebra.Matrix3Factor2GF3 using (⊖-zero→≡; ⊗-invʳ; factor₁)
open import Sovereign.Algebra.LinearAlgebra.Matrix3Factor23GF3 using (factor₂₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3RankGF3 using (RankF; rankF; find₁; find₂; nz?; ≢-no; col-decomp₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3
  using (SL; SL-eval; at₃; ⊗-zero-cancel; neg≡T₂⊗; ⊕T₂)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (SliceSum; sb; sc; slice-eq; lin-dim)

open SumOf using (ℓ; rv; isSum)
open RankF using (rk; upper; lower)
