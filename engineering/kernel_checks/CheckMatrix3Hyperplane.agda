{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckMatrix3Hyperplane —— M36 独立检查件（Matrix3HyperplaneGF3）, exit=0 即通过。
--   ① 主签名逐字重述;
--   ② 切片: 求值公式在具体输入上由内核计算（SL 的自变量是系数矩阵; 位置标准基的切片就是结构常数）;
--   ③ 投影: 具体输入上的读数与「落在核里」都由内核计算;
--   ④ ★★ line-capacity 作用在库内真实的 Laderman 分解上: 与第 0 个首因子成比例的项数由内核数出 = 1
--      （它的标量倍上也是 1; 第 1 个首因子所在的直线上也是 1; 9 个标准基矩阵自己都是 Laderman 的首因子,
--      所以取「不在直线上」的例子要用混合矩阵 E(0,1)+E(1,0), 那里是 0）, 于是 1 + 10 = 11 ≤ 23;
--   ⑤ ★★ hyp-le10 的两侧都不是空转: HT 确有分解（限制 Laderman 得到 23 项, 其方程在具体输入上由内核算对）,
--      而假设 9 项分解就得到矛盾;
--   ⑥ 与 M25 的词汇对接: LineProp ⟺ inSpan, 第 0 个首因子自己落在 span 里。
module CheckMatrix3Hyperplane where

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; s≤s)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Nat.Properties using (≤-refl; <⇒≱)
open import Data.Product using (_,_)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊗_; _⊕_)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out; mm)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.TensorRankFlattenGF3 using (sumX)
open import Sovereign.Algebra.LinearAlgebra.TensorRankCapacityGF3 using (yesCnt; LowerBound; inSpan)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanPiecesGF3 using (ρL)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SigmaRankGF3 using (matP)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3

open RankLE using (ra; rb; rc; rank-eq)

k₀ k₁ k₂ : Fin 3
k₀ = fzero
k₁ = fsuc fzero
k₂ = fsuc (fsuc fzero)

--------------------------------------------------------------------------------
-- ① 主签名逐字重述
--------------------------------------------------------------------------------

chk-SL-eval : ∀ A a b k' k → SL A (a , b) (k' , k) ≡ (A k' a) ⊗ (δc b k)
chk-SL-eval = SL-eval

chk-SL-not-2 : ∀ (A : Mat₃) (w : Fin 2 → Trit) (p : Fin 2 → Pos 3 → Trit) (q : Fin 2 → Out 3 → Trit) →
  (∀ y z → SL A y z ≡ sumFin (λ u → (w u) ⊗ ((p u y) ⊗ (q u z)))) → ∀ i j → A i j ≡ T₀
chk-SL-not-2 = SL-not-2

chk-prj-kernel : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) (ν : Mat₃) → dot₃ a₀ (prj a₀ i₀ j₀ ν) ≡ T₀
chk-prj-kernel = prj-kernel

chk-prj-inj : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) (ν : Mat₃) → a₀ i₀ j₀ ≢ T₀ →
  (∀ p q → prj a₀ i₀ j₀ ν p q ≡ T₀) → ν i₀ j₀ ≡ T₀ → ∀ p q → ν p q ≡ T₀
chk-prj-inj = prj-inj

chk-rank-slice : (X' : Set) → ∀ {n r} {Y Z : Set} (T : Pos n → Y → Z → Trit) (s : X' → Pos n → Trit) →
  RankLE (Pos n) Y Z T r → RankLE X' Y Z (λ j y z → sumX (λ x → s j x ⊗ T x y z)) r
chk-rank-slice = rank-slice

chk-hyp-decomp : ∀ {r} (ρ : RankLE (Pos 3) (Pos 3) (Out 3) (mm 3) r) (a₀ : Mat₃) (i₀ j₀ : Fin 3) →
  RankLE Mat₃ (Pos 3) (Out 3) (HT a₀ i₀ j₀) r
chk-hyp-decomp = hyp-decomp

chk-hyp-le10 : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) → a₀ i₀ j₀ ≢ T₀ → LowerBound (HT a₀ i₀ j₀) 10
chk-hyp-le10 = hyp-le10

chk-line-capacity : ∀ {r} (ρ : RankLE (Pos 3) (Pos 3) (Out 3) (mm 3) r) (a₀ : Mat₃) (i₀ j₀ : Fin 3) →
  a₀ i₀ j₀ ≢ T₀ → yesCnt (λ t → LineProp? a₀ i₀ j₀ (ra ρ t)) + 10 ≤ r
chk-line-capacity = line-capacity

chk-prop→inSpan : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) (a : Pos 3 → Trit) → a₀ i₀ j₀ ≢ T₀ → LineProp a₀ i₀ j₀ a →
  inSpan (λ (_ : Fin 1) → at₃ a₀) a
chk-prop→inSpan = prop→inSpan

chk-inSpan→prop : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) (a : Pos 3 → Trit) →
  inSpan (λ (_ : Fin 1) → at₃ a₀) a → LineProp a₀ i₀ j₀ a
chk-inSpan→prop = inSpan→prop

--------------------------------------------------------------------------------
-- ② 切片（内核计算）
--------------------------------------------------------------------------------

-- Laderman 第 0 个首因子 = [[0,0,0],[0,1,2],[0,0,0]]
aL : Mat₃
aL = matP (ra ρL) fzero

chk-aL-11 : aL k₁ k₁ ≡ T₁
chk-aL-11 = refl

chk-aL-12 : aL k₁ k₂ ≡ T₂
chk-aL-12 = refl

chk-aL-00 : aL k₀ k₀ ≡ T₀
chk-aL-00 = refl

-- SL aL (a,b) (k',k) = [b=k]·aL[k'][a]
chk-SL-a : SL aL (k₁ , k₂) (k₂ , k₂) ≡ T₀
chk-SL-a = refl

chk-SL-b : SL aL (k₁ , k₂) (k₁ , k₂) ≡ T₁
chk-SL-b = refl

chk-SL-c : SL aL (k₂ , k₁) (k₁ , k₁) ≡ T₂
chk-SL-c = refl

chk-SL-d : SL aL (k₂ , k₁) (k₁ , k₂) ≡ T₀
chk-SL-d = refl

-- 位置标准基的切片就是结构常数: SL E(1,2) (2,2) (1,2) = mm 3 (1,2) (2,2) (1,2) = 1
chk-SE : SL (basis-mat k₁ k₂) (k₂ , k₂) (k₁ , k₂) ≡ mm 3 (k₁ , k₂) (k₂ , k₂) (k₁ , k₂)
chk-SE = refl

--------------------------------------------------------------------------------
-- ③ 投影（内核计算）
--------------------------------------------------------------------------------

-- prj aL (1,1) E(0,1) = E(0,1)（⟨aL, E(0,1)⟩ = aL(0,1) = 0）
chk-prj-1 : prj aL k₁ k₁ (basis-mat k₀ k₁) k₀ k₁ ≡ T₁
chk-prj-1 = refl

chk-prj-2 : prj aL k₁ k₁ (basis-mat k₀ k₁) k₁ k₁ ≡ T₀
chk-prj-2 = refl

-- prj aL (1,1) E(1,2) = E(1,2) − 2·E(1,1): (1,2) 处 1, (1,1) 处 −2 = 1
chk-prj-3 : prj aL k₁ k₁ (basis-mat k₁ k₂) k₁ k₂ ≡ T₁
chk-prj-3 = refl

chk-prj-4 : prj aL k₁ k₁ (basis-mat k₁ k₂) k₁ k₁ ≡ T₁
chk-prj-4 = refl

chk-prj-5 : dot₃ aL (prj aL k₁ k₁ (basis-mat k₁ k₂)) ≡ T₀
chk-prj-5 = refl

--------------------------------------------------------------------------------
-- ④ ★★ line-capacity 在 Laderman 分解上的实例
--------------------------------------------------------------------------------

aL≢ : aL k₁ k₁ ≢ T₀
aL≢ ()

-- 第 0 个首因子的标量倍（同一条直线）
aL2 : Mat₃
aL2 i j = T₂ ⊗ (aL i j)

-- Laderman 第 1 个首因子 = [[0,0,0],[0,1,0],[0,1,0]]
aL1 : Mat₃
aL1 = matP (ra ρL) (fsuc fzero)

-- 与 aL 成比例的项: 只有它自己
chk-N-0 : yesCnt (λ t → LineProp? aL k₁ k₁ (ra ρL t)) ≡ 1
chk-N-0 = refl

chk-N-0′ : yesCnt (λ t → LineProp? aL2 k₁ k₁ (ra ρL t)) ≡ 1
chk-N-0′ = refl

chk-N-1 : yesCnt (λ t → LineProp? aL1 k₁ k₁ (ra ρL t)) ≡ 1
chk-N-1 = refl

chk-lad-cap : yesCnt (λ t → LineProp? aL k₁ k₁ (ra ρL t)) + 10 ≤ 23
chk-lad-cap = line-capacity ρL aL k₁ k₁ aL≢

-- E(0,1) + E(1,0): 与 23 个首因子都不成比例
--   （我第一版在这里写「E(0,0) 不在直线上」, 被内核否掉: 9 个标准基矩阵都是 Laderman 的首因子）
aX : Mat₃
aX i j = ((δc k₀ i) ⊗ (δc k₁ j)) ⊕ ((δc k₁ i) ⊗ (δc k₀ j))

aX≢ : aX k₀ k₁ ≢ T₀
aX≢ ()

chk-N-X : yesCnt (λ t → LineProp? aX k₀ k₁ (ra ρL t)) ≡ 0
chk-N-X = refl

chk-lad-cap-X : yesCnt (λ t → LineProp? aX k₀ k₁ (ra ρL t)) + 10 ≤ 23
chk-lad-cap-X = line-capacity ρL aX k₀ k₁ aX≢

--------------------------------------------------------------------------------
-- ⑤ ★★ hyp-le10 的两侧都不是空转
--------------------------------------------------------------------------------

-- HT 确有分解: 限制 Laderman 得到 23 项
chk-hd : RankLE Mat₃ (Pos 3) (Out 3) (HT aL k₁ k₁) 23
chk-hd = hyp-decomp ρL aL k₁ k₁

-- HT 在具体输入上的值: SL (E(1,2) − 2·E(1,1)) (1,2) (1,2) = [2=2]·(−2)·δ(1,1)... 即 (1,1) 处的 1
chk-HT-val : HT aL k₁ k₁ (basis-mat k₁ k₂) (k₁ , k₂) (k₁ , k₂) ≡ T₁
chk-HT-val = refl

-- 限制后的分解在同一个输入上: 23 项之和由内核算出, 与 HT 的值相同
chk-hd-sum : sumFin (λ t → (ra chk-hd t (basis-mat k₁ k₂)) ⊗
                             ((rb chk-hd t (k₁ , k₂)) ⊗ (rc chk-hd t (k₁ , k₂)))) ≡ T₁
chk-hd-sum = refl

chk-hd-10 : 10 ≤ 23
chk-hd-10 = hyp-le10 aL k₁ k₁ aL≢ 23 chk-hd

-- 反过来: 假设 9 项分解就矛盾
chk-hyp-9 : RankLE Mat₃ (Pos 3) (Out 3) (HT aL k₁ k₁) 9 → ⊥
chk-hyp-9 ρ = <⇒≱ {x = 9} {y = 10} (s≤s ≤-refl) (hyp-le10 aL k₁ k₁ aL≢ 9 ρ)

--------------------------------------------------------------------------------
-- ⑥ 与 M25 的词汇对接
--------------------------------------------------------------------------------

-- 第 0 个首因子自己成比例（系数 1）, 落在 span{aL} 里
chk-aL-line : LineProp aL k₁ k₁ (ra ρL fzero)
chk-aL-line p q = refl

chk-aL-inSpan : inSpan (λ (_ : Fin 1) → at₃ aL) (ra ρL fzero)
chk-aL-inSpan = prop→inSpan aL k₁ k₁ (ra ρL fzero) aL≢ chk-aL-line
