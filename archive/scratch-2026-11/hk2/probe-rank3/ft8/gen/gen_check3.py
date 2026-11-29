#!/usr/bin/env python3
# 生成检查件 ~/work/checks/CheckTensorRankLeaves3Heavy.agda（M55 的 18 个重条目分册）。
import importlib.util
import os
import sys
OUT = sys.argv[1]
ROOT = sys.argv[2]
spec = importlib.util.spec_from_file_location("orc", ROOT + "/engineering/oracle_matrix_subspace_gf3.py")
M = importlib.util.module_from_spec(spec)
sys.modules["orc"] = M
spec.loader.exec_module(M)
orbits, archive, base, F = M.load_certificate()
SUB = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")
sub = lambda k: str(k).translate(SUB)      # noqa: E731
bound = {o["index"]: o["rank_lower_bound"] for o in orbits}
IDX = M.D3_HEAVY_TREES
O = []
Em = O.append
Em(r'''{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckTensorRankLeaves3Heavy —— M55 的 18 个重条目分册独立检查件, exit=0 即通过。
--   ① 主签名逐字重述: ''' + str(len(IDX)) + r''' 条重条目的界（与证书的 rank_lower_bound 逐条相同）;
--   ② Laderman 23 项分解限制到这 ''' + str(len(IDX)) + r''' 个子空间上, 界 ≤ 23;
--   ③ 对照: 每个子空间上「少一项 ⟹ ⊥」。
module CheckTensorRankLeaves3Heavy where

open import Data.Nat using (ℕ; zero; _≤_; z≤n; s≤s; _*_)
open import Data.Nat.Properties using (≤-refl; <⇒≱)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out; mm; RankLE₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE; rankLE₃→idx; rank-pull)
open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (rank-cong)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanGF3 using (rank-laderman)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLower11GF3 using (FT)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (at₃; rank-slice; SL-sumX)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (par; TB)
''')
for idx in IDX:
    n = sub(idx)
    # 叶子数 > 1000 的条目拆成了 共享数据 + 树模块 + 主模块（基在共享数据模块里）; 其余单独一个模块
    where_b = 'TensorRankLeaves3Heavy%dDataGF3' % idx if os.path.exists(os.path.join(
        ROOT, 'src/Sovereign/Algebra/LinearAlgebra/TensorRankLeaves3Heavy%dDataGF3.agda' % idx)) else 'TensorRankLeaves3Heavy%dGF3' % idx
    Em('open import Sovereign.Algebra.LinearAlgebra.%s using (B%s)' % (where_b, n))
    Em('open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy%dGF3 using (V%s-bound)' % (idx, n))
Em('')
Em('--------------------------------------------------------------------------------')
Em('-- ① 主签名逐字重述')
Em('--------------------------------------------------------------------------------')
Em('')
for idx in IDX:
    n = sub(idx)
    Em('chk-V%s : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B%s) r → %d ≤ r' % (n, n, bound[idx]))
    Em('chk-V%s = V%s-bound' % (n, n))
    Em('')
Em('--------------------------------------------------------------------------------')
Em('-- ② Laderman 分解限制到这些子空间上')
Em('--------------------------------------------------------------------------------')
Em('')
Em('ρFT : RankLE Mat₃ (Pos 3) (Out 3) FT 23')
Em('ρFT = rank-cong (λ ν y z → SL-sumX ν y z) (rank-slice Mat₃ (mm 3) (λ ν x → at₃ ν x) (rankLE₃→idx 3 23 rank-laderman))')
for idx in IDX:
    n = sub(idx)
    Em('')
    Em('ρV%s = rank-pull (Fin 3 → Trit) FT (par B%s) ρFT' % (n, n))
    Em('')
    Em('chk-laderman%s : %d ≤ 23' % (n, bound[idx]))
    Em('chk-laderman%s = V%s-bound 23 ρV%s' % (n, n, n))
Em('')
Em('--------------------------------------------------------------------------------')
Em('-- ③ 对照')
Em('--------------------------------------------------------------------------------')
for idx in IDX:
    n = sub(idx)
    b = bound[idx]
    Em('')
    Em('chk-no-%d%s : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B%s) %d → ⊥' % (b - 1, n, n, b - 1))
    Em('chk-no-%d%s ρ = <⇒≱ {x = %d} {y = %d} ≤-refl (V%s-bound %d ρ)' % (b - 1, n, b - 1, b, n, b - 1))
text = '\n'.join(O) + '\n'
open(OUT, 'w', encoding='utf-8').write(text)
assert open(OUT, encoding='utf-8').read() == text
print('检查件 → %d 行, %d 条' % (text.count('\n'), len(IDX)))
