{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3
-- M36（F-T6）: 直线容量 —— ⟨3,3,3⟩ 的任何分解里, 首因子与任一非零 a₀ 成比例的项至多 r − 10 个（2026-11-28 登记）。
--
-- 数学背景
--   库里的矩阵乘法张量是结构常数形式: mm 3 (i,j) (a,b) (k',k) = [i=k'][j=a][b=k], 首因子 a_t 是输出位置上的
--   系数向量。Hopcroft–Kerr / Wang 框架里的「把第一变元限制到超平面」说的是矩阵空间: 把系数向量 A 与张量在
--   第一变元上缩合, 得到切片（一个 9×9 的双线性型）
--       SL A (a,b) (k',k) = Σ_{ij} A_{ij}·mm 3 (i,j) (a,b) (k',k) = [b=k]·A_{k'a},   即 SL A = Aᵀ ⊗ I₃。
--   （SL 的自变量是系数矩阵, 不是位置: SL E_x = mm 3 x, 而 SL I₃ = Σᵢ mm 3 (i,i)。）
--   取超平面 V = ker a₀（a₀ ≠ 0, 8 维）与沿 E(i₀ j₀) 到 V 的投影 prj, 限制张量 HT ν y z = SL (prj ν) y z。本件证:
--     ① 非零 A 的切片不是两个秩一项之和（★ SL-not-2: 取 y = (j,·)、z = (i,·) 的 3×3 块, 它是 A_{ij}·I,
--        行列式 = A_{ij}³; 而两个秩一项之和的行列式为 0 —— M29 的 det₃-sum₂）;
--     ② HT 的任何分解至少 10 项（★★ hyp-le10）: k = j + 2 项分解给出 Φ : F₃⁹ → F₃^{k−1}
--        （主元坐标 + 前 j 项的系数）。若 Φ(ν) = Φ(ν'), 差分 HT ν − HT ν' 只剩最后两项, 是两个秩一项之和,
--        由 ① 投影后的差为零; 再由主元坐标相同得 ν = ν'。所以 Φ 单射, 3⁹ ≤ 3^{k−1}, k ≥ 10;
--     ③ 直线容量（★★ line-capacity）: 首因子与 a₀ 成比例的项在 V 上全为零, 记 N 个, 则 N + 10 ≤ r。
--   ② 里的「10」是 dim V + (最小秩 3) − 1; 2×2 的同一论证给 3 + 2 − 1 = 4, 正是 Hopcroft–Kerr 的经典引理
--   （限制到迹零子空间至少 4 项）。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   · §1 SL、★ SL-eval（求值公式）、SL-lin（线性）、SL-zero;
--   · §2 ★ SL-not-2: (SL A 是两个秩一项之和) ⟹ A ≡ 0;
--   · §3 投影 prj（不用除法）: prj-kernel（落在 ker a₀ 里）、prj-inj（主元复原）、prj-lin（线性）、prj-ne（非零见证）;
--   · §4 ★ rank-slice（缩合限制, M22 rank-restrict 的位置对版本）、★ hyp-decomp（分解限制到超平面, 项数不变）;
--   · §5 ★★ hyp-le10: HT 的任何分解至少 10 项;
--   · §6 ★★ line-capacity: N + 10 ≤ r。
--
-- 诚实边界
--   · 不改进任何下界数字。对 Laderman 分解 (r = 23) 只给出「成比例的首因子至多 13 个」;
--     实测它的 23 个首因子两两不成比例（N ≤ 1; oracle_matrix_hyperplane_gf3.py 丁）, 这一条非常松。
--   · 10 不是最优: 容量–剖面探针里证书给超平面的下界是 16（PROVEN §二十三）, 那个没有进内核。
--   · 原先立项书写的「N ≤ r − 3·rank(a₀)」是错的: 3·rank(a₀) 是切片的秩, 不是限制后张量的秩。
--
-- 复用（先查后写）: mm·Pos·Out·oneIf(TensorRankGF3) / oneIf-δc·δc-sym·sumX·sumX-swap·sumFin-scale₃(TensorRankFlattenGF3) /
--   δc·δc-self·δc-neq·sumFin-δ(GF3Dim) / sumFin·sumFin-cong·sumFin-zero(GF3LaplacianN) / sumFin-zero'(GF3Slice) /
--   sumFin-add·3^-mono-<(GF3RankNullity) / sumFin-scale·rank-cong(TensorRankAlgebraGF3) / sumFin-↑(TensorRankPowGF3) /
--   fromFun·toFun·fromFun-toFun·toFun-fromFun(GF3Count) / fromFun-cong(GF3BasisCount) / inv3·p-scale-cancel(GF3RowOps) /
--   RankLE(TensorRankIndexGF3) / yesCnt·yesCnt≤·rank-drops·LowerBound·inSpan(TensorRankCapacityGF3, M25) /
--   ⊖-zero→≡·neg-zero→zero(Matrix3Factor2GF3, M31) / det₃·det₃-ext·det₃-sum₂(Matrix3DetGF3, M29) / TritSolver。
--   rank-restrict（M22）是 Fin m 单重和上的同一条限制引理; 本件的 rank-slice 是位置对（双重和）版本, 证明同构。
--   预核对: engineering/oracle_matrix_hyperplane_gf3.py（切片公式 / 切片秩 = 3·rank / 投影三条性质 / Laderman 的直线数）。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 where

open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _^_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (<⇒≱; ≮⇒≥; m∸n+n≡m; +-monoʳ-≤; +-comm)
open import Data.Fin using (Fin; combine; _↑ˡ_; _↑ʳ_) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (injective⇒≤; combine-surjective)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Empty using (⊥; ⊥-elim)
open import Function.Definitions using (Injective)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (Dec; yes; no; ¬_)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; negate; ⊕-identityˡ; ⊕-identityʳ; ⊕-inverse; ⊕-comm;
  ⊗-assoc; ⊗-comm; ⊗-identityˡ; ⊗-identityʳ; ⊗-zeroˡ; ⊗-zeroʳ; ⊗-distribˡ-⊕; ⊗-distribʳ-⊕)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver; _≟ₜ_)
open TritSolver using (_:=_; _:+_; _:*_; :-_) renaming (con to conₜ)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin; sumFin-cong; sumFin-zero)
open import Sovereign.Algebra.LinearAlgebra.GF3Slice using (sumFin-zero')
open import Sovereign.Algebra.LinearAlgebra.GF3RankNullity using (sumFin-add; 3^-mono-<)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc; δc-self; δc-neq; sumFin-δ)
open import Sovereign.Algebra.LinearAlgebra.GF3Count using (fromFun; toFun; fromFun-toFun; toFun-fromFun)
open import Sovereign.Algebra.LinearAlgebra.GF3BasisCount using (fromFun-cong)
open import Sovereign.Algebra.LinearAlgebra.GF3RowOps using (inv3; p-scale-cancel)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out; oneIf; mm)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (sumFin-scale; rank-cong)
open import Sovereign.Algebra.LinearAlgebra.TensorRankFlattenGF3 using (oneIf-δc; δc-sym; sumX; sumX-swap; sumFin-scale₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPowGF3 using (sumFin-↑)
open import Sovereign.Algebra.LinearAlgebra.TensorRankCapacityGF3 using (yesCnt; yesCnt≤; rank-drops; LowerBound; inSpan)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3
open import Sovereign.Algebra.LinearAlgebra.Matrix3Factor2GF3 using (⊖-zero→≡; neg-zero→zero)

-- record 字段不随模块按名字导出, 本地打开泛型 record
open RankLE using (ra; rb; rc; rank-eq)

