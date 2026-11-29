#!/usr/bin/env python3
# 生成检查件 ~/work/checks/CheckTensorRankLeaves3Rest.agda（M56 / M57）。
import importlib.util
import sys
OUT = sys.argv[1]
ROOT = sys.argv[2]
spec = importlib.util.spec_from_file_location("orc", ROOT + "/engineering/oracle_matrix_subspace_gf3.py")
M = importlib.util.module_from_spec(spec)
sys.modules["orc"] = M
spec.loader.exec_module(M)
orbits, archive, base, F = M.load_certificate()
ENTRIES = [(idx, M.d3_degenerate(orbits, F, idx)[0]) for idx in M.D3_DEGENERATE] + [(idx, 9) for idx in M.D3_FLAT]
SUB = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")
sub = lambda k: str(k).translate(SUB)      # noqa: E731
nd, nf = len(M.D3_DEGENERATE), len(M.D3_FLAT)
first, tfirst, ffirst = sub(M.D3_DEGENERATE[0]), sub(M.d3_degenerate(orbits, F, M.D3_DEGENERATE[0])[1]), sub(M.D3_FLAT[0])
O = []
Em = O.append
Em(r'''{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckTensorRankLeaves3Rest —— M56 / M57 独立检查件（TensorRankLeaves3DegenerateGF3 / TensorRankLeaves3FlatGF3）, exit=0 即通过。
--   ① 主签名逐字重述: d = 3 的 ''' + str(nd) + r''' 条 degenerate 条目与 ''' + str(nf) + r''' 条 flatten 条目的界; 第一条的 eqB; restrict-basis; SubMatrix.bound 在 e = 3 上的签名;
--   ② Laderman 23 项分解限制到这 ''' + str(nd + nf) + r''' 个子空间上, 界 ≤ 23;
--   ③ 对照: 每个子空间上「少一项 ⟹ ⊥」。
module CheckTensorRankLeaves3Rest where

open import Data.Nat using (ℕ; zero; _≤_; z≤n; s≤s; _*_)
open import Data.Nat.Properties using (≤-refl; <⇒≱)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Empty using (⊥)
open import Sovereign.Base.Trit using (Trit; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out; mm; RankLE₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE; rankLE₃→idx; rank-pull)
open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (rank-cong)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanGF3 using (rank-laderman)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLower11GF3 using (FT)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (at₃; rank-slice; SL-sumX; SL)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (par; TB)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3DegenerateGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3FlatGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₃; B₁₆; B₁₇)

--------------------------------------------------------------------------------
-- ① 主签名逐字重述
--------------------------------------------------------------------------------
''')
for idx, b in ENTRIES:
    n = sub(idx)
    Em('chk-V%s : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B%s) r → %d ≤ r' % (n, n, b))
    Em('chk-V%s = V%s-bound' % (n, n))
    Em('')
Em('-- 第一条 degenerate（轨道 %d, 目标轨道 %s）的搬运矩阵等式; restrict-basis; SubMatrix.bound 在 e = 3 上（轨道 %d）'
   % (M.D3_DEGENERATE[0], tfirst, M.D3_FLAT[0]))
Em('chk-eqB : ∀ k i j → (mm₃ (mm₃ L̂%s (C%s k)) R̂%s) i j ≡ (B%s k i j)' % (first, first, first, tfirst))
Em('chk-eqB = eqB%s' % first)
Em('')
Em('chk-restrict-basis : ∀ {d e r} (B : Fin d → Mat₃) (A : Fin e → Fin d → Trit) (C : Fin e → Mat₃) →')
Em('  (∀ k i j → sumFin (λ l → (A k l) ⊗ (B l i j)) ≡ (C k i j)) →')
Em('  RankLE (Fin d → Trit) (Pos 3) (Out 3) (TB B) r → RankLE (Fin e) (Pos 3) (Out 3) (λ k y z → SL (C k) y z) r')
Em('chk-restrict-basis {d} {e} {r} B A C eqA ρ = restrict-basis B A C eqA ρ')
Em('')
Em('chk-bound : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (ix B%s) r → 9 ≤ r' % ffirst)
Em('chk-bound ρ = SM%s.bound ρ' % ffirst)
Em('')
Em('--------------------------------------------------------------------------------')
Em('-- ② Laderman 分解限制到这些子空间上')
Em('--------------------------------------------------------------------------------')
Em('')
Em('ρFT : RankLE Mat₃ (Pos 3) (Out 3) FT 23')
Em('ρFT = rank-cong (λ ν y z → SL-sumX ν y z) (rank-slice Mat₃ (mm 3) (λ ν x → at₃ ν x) (rankLE₃→idx 3 23 rank-laderman))')
for idx, b in ENTRIES:
    n = sub(idx)
    Em('')
    Em('ρV%s = rank-pull (Fin 3 → Trit) FT (par B%s) ρFT' % (n, n))
    Em('')
    Em('chk-laderman%s : %d ≤ 23' % (n, b))
    Em('chk-laderman%s = V%s-bound 23 ρV%s' % (n, n, n))
Em('')
Em('--------------------------------------------------------------------------------')
Em('-- ③ 对照')
Em('--------------------------------------------------------------------------------')
for idx, b in ENTRIES:
    n = sub(idx)
    Em('')
    Em('chk-no-%d%s : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B%s) %d → ⊥' % (b - 1, n, n, b - 1))
    Em('chk-no-%d%s ρ = <⇒≱ {x = %d} {y = %d} ≤-refl (V%s-bound %d ρ)' % (b - 1, n, b - 1, b, n, b - 1))
text = '\n'.join(O) + '\n'
open(OUT, 'w', encoding='utf-8').write(text)
assert open(OUT, encoding='utf-8').read() == text
print('检查件 → %d 行' % text.count('\n'))
