{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.Matrix3F27GF3
-- M40: F27 的容量 —— 一个 3 维、非零元全可逆的子空间（2026-11-28 登记）。
--
-- 数学背景
--   立项书「F-T7 的前置分析」: 初等机制 E(V) = dim V + 3·minrank(V) − 1 在全空间之外的极大值 11,
--   由「非零元全可逆的 3 维子空间」取到（3 + 9 − 1）。本件取 F27 = span{I, N, N²},
--   N 是 x³ + 2x + 2 的友矩阵（GF(3) 上不可约: 三个元素都不是根）。F27 的 26 个非零元全部可逆
--   （★ F27-det: 27 个 (x, y, z) 逐个算, 不用不可约性）。
--   M38 的 ★★ cap-sub 取 V = F27、W = F27^⊥, 配 M39 的 ★★ SL-det≥9（n = 8）:
--     首因子落在 W 里的项数 N 满足 N + 11 ≤ r（★★ F27-cap）。
--   这是余维 3 的子空间上的容量不等式; 初等机制在全空间（M37）与这里都到 11。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   · §1 N₃ / N²₃ / F27、par-pick、par-val、par-read、tri₀ / tri₁ / tri₂、F27-inj、par-val-zero、
--     ★ F27-det、F27-det-par、H₈;
--   · §2 w（W 的六个生成元）、orth、e₁ / e₂ / e₃、W-eq、W-eq?、W-eq→span;
--   · §3 ★★ F27-cap、F27-cap⊥。
--
-- 诚实边界
--   · 不改进内核下界数字（全空间仍是 11）。对 Laderman 分解只读出 N ≤ 12; 实测它的 23 个首因子里只有 1 个落在 W 里。
--   · 证书在低维子空间上给更高的界（立项书: 余维 2 是 15）, 这里只到 11 [未验证·路线推测: 这个 3 维轨道的证书数值
--     我没有核对; 核对动作 = 用 engineering/wang_f3ext 的查表件查 dim 3 全可逆轨道]。
--   · W 由三条线性方程 W-eq 定义; 「W-eq 恰好 = 与 I、N、N² 正交」只做了数值核对（729 个矩阵全部正交）, 没有进内核
--     [直觉·未验证: 缺 dot₃ 的读法引理]。定理 F27-cap 只用到 orth（w 与 F27 正交）与 W-eq→span, 不用到这个等价。
--   · 「26 个非零元全可逆」是 27 条逐个算的, 不是由不可约性推的。
--
-- 复用（先查后写）: I₃·det₃·det₃-ext(Matrix3DetGF3, M29) / at₃·dot₃(Matrix3HyperplaneGF3, M36) /
--   SliceSum·NonZero·par·cap-sub(Matrix3SubspaceGF3, M38) / SL-det≥9·sumFin-sum₃·⊕-absorb(Matrix3SliceRankGF3, M39) /
--   inSpan·yesCnt(TensorRankCapacityGF3, M25) / RankLE(TensorRankIndexGF3, M22) / Pos·Out·mm(TensorRankGF3, M16) /
--   δc(GF3Dim) / sumFin(GF3LaplacianN) / _≟ₜ_·TritSolver(RingTheory/TritStdlibRing) /
--   ⊕-identityʳ·⊗-identityʳ·⊗-zeroʳ(Base/Trit) / <⇒≱·≤-refl·≤-trans(stdlib Data.Nat.Properties)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.Matrix3F27GF3 where

open import Data.Nat using (ℕ; zero; suc; _≤_; _+_)
open import Data.Nat.Properties using (≤-refl; ≤-trans; <⇒≱)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_; Σ)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym; cong)
open import Relation.Nullary using (Dec; yes; no; ¬_)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; ⊕-identityʳ; ⊗-identityʳ; ⊗-zeroʳ)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver; _≟ₜ_)
open TritSolver using (_:=_; _:+_; _:*_; :-_) renaming (con to conₜ)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out; mm)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.TensorRankCapacityGF3 using (inSpan; yesCnt)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; I₃; det₃; det₃-ext)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (at₃; dot₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (SliceSum; NonZero; par; cap-sub)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SliceRankGF3 using (SL-det≥9; sumFin-sum₃; ⊕-absorb)

open RankLE using (ra)

--------------------------------------------------------------------------------
-- §1 F27 的参数化、单射、26 个非零元全可逆
--------------------------------------------------------------------------------

-- N: x³ + 2x + 2 的友矩阵
N₃ : Mat₃
N₃ fzero fzero = T₀
N₃ fzero (fsuc fzero) = T₀
N₃ fzero (fsuc (fsuc fzero)) = T₁
N₃ (fsuc fzero) fzero = T₁
N₃ (fsuc fzero) (fsuc fzero) = T₀
N₃ (fsuc fzero) (fsuc (fsuc fzero)) = T₁
N₃ (fsuc (fsuc fzero)) fzero = T₀
N₃ (fsuc (fsuc fzero)) (fsuc fzero) = T₁
N₃ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = T₀
-- N² = N·N
N²₃ : Mat₃
N²₃ fzero fzero = T₀
N²₃ fzero (fsuc fzero) = T₁
N²₃ fzero (fsuc (fsuc fzero)) = T₀
N²₃ (fsuc fzero) fzero = T₀
N²₃ (fsuc fzero) (fsuc fzero) = T₁
N²₃ (fsuc fzero) (fsuc (fsuc fzero)) = T₁
N²₃ (fsuc (fsuc fzero)) fzero = T₁
N²₃ (fsuc (fsuc fzero)) (fsuc fzero) = T₀
N²₃ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = T₁
-- F27 的三个基矩阵: I、N、N²
F27 : Fin 3 → Mat₃
F27 fzero = I₃
F27 (fsuc fzero) = N₃
F27 (fsuc (fsuc fzero)) = N²₃

-- 三个参数的线性组合在位置 (i, j) 的读法（去掉 sumFin 的零尾）
par-pick : ∀ (B : Fin 3 → Mat₃) (c : Fin 3 → Trit) (i j : Fin 3) →
  (par B c) i j ≡ ((c fzero) ⊗ (B fzero i j)) ⊕
                 (((c (fsuc fzero)) ⊗ (B (fsuc fzero) i j)) ⊕ ((c (fsuc (fsuc fzero))) ⊗ (B (fsuc (fsuc fzero)) i j)))
par-pick B c i j = sumFin-sum₃ (λ k → (c k) ⊗ (B k i j))

-- 显式的三值参数化（行指标是系数: x·I + y·N + z·N²）
par-val : Trit → Trit → Trit → Mat₃
par-val x y z i j = (x ⊗ (I₃ i j)) ⊕ ((y ⊗ (N₃ i j)) ⊕ (z ⊗ (N²₃ i j)))

par-read : ∀ (c : Fin 3 → Trit) (i j : Fin 3) →
  (par F27 c) i j ≡ (par-val (c fzero) (c (fsuc fzero)) (c (fsuc (fsuc fzero)))) i j
par-read c i j = par-pick F27 c i j

-- 三项和为零、其中两个位置上的系数是 0 ⟹ 第三个位置上的值为零（整系数环恒等式 x·1 + y·0 + z·0 = x）
tri₀ : ∀ x y z → ((x ⊗ T₁) ⊕ ((y ⊗ T₀) ⊕ (z ⊗ T₀))) ≡ T₀ → x ≡ T₀
tri₀ x y z h =
  trans (TritSolver.solve 3 (λ p q r → p := (p :* conₜ T₁) :+ ((q :* conₜ T₀) :+ (r :* conₜ T₀))) refl x y z) h

tri₁ : ∀ x y z → ((x ⊗ T₀) ⊕ ((y ⊗ T₁) ⊕ (z ⊗ T₀))) ≡ T₀ → y ≡ T₀
tri₁ x y z h =
  trans (TritSolver.solve 3 (λ p q r → q := (p :* conₜ T₀) :+ ((q :* conₜ T₁) :+ (r :* conₜ T₀))) refl x y z) h

tri₂ : ∀ x y z → ((x ⊗ T₀) ⊕ ((y ⊗ T₀) ⊕ (z ⊗ T₁))) ≡ T₀ → z ≡ T₀
tri₂ x y z h =
  trans (TritSolver.solve 3 (λ p q r → r := (p :* conₜ T₀) :+ ((q :* conₜ T₀) :+ (r :* conₜ T₁))) refl x y z) h

-- 参数化单射: 位置 (0,0) 上只有 I 非零, (0,2) 上只有 N 非零, (2,0) 上只有 N² 非零
F27-inj : ∀ (c : Fin 3 → Trit) → (∀ i j → (par F27 c) i j ≡ T₀) → ∀ k → (c k) ≡ T₀
F27-inj c z fzero =
  tri₀ (c fzero) (c (fsuc fzero)) (c (fsuc (fsuc fzero))) (trans (sym (par-pick F27 c fzero fzero)) (z fzero fzero))
F27-inj c z (fsuc fzero) =
  tri₁ (c fzero) (c (fsuc fzero)) (c (fsuc (fsuc fzero)))
       (trans (sym (par-pick F27 c fzero (fsuc (fsuc fzero)))) (z fzero (fsuc (fsuc fzero))))
F27-inj c z (fsuc (fsuc fzero)) =
  tri₂ (c fzero) (c (fsuc fzero)) (c (fsuc (fsuc fzero)))
       (trans (sym (par-pick F27 c (fsuc (fsuc fzero)) fzero)) (z (fsuc (fsuc fzero)) fzero))

-- 全零的参数值给出零矩阵
par-val-zero : ∀ i j → (par-val T₀ T₀ T₀) i j ≡ T₀
par-val-zero i j =
  TritSolver.solve 3 (λ p q r → (conₜ T₀ :* p) :+ ((conₜ T₀ :* q) :+ (conₜ T₀ :* r)) := conₜ T₀)
    refl (I₃ i j) (N₃ i j) (N²₃ i j)

-- ★ 27 个 (x, y, z) 逐个算行列式: (0, 0, 0) 的是 0, 其余 26 个都不为 0 —— F27 的非零元全可逆
F27-det : ∀ x y z → ¬ ((x ≡ T₀) × ((y ≡ T₀) × (z ≡ T₀))) → (det₃ (par-val x y z)) ≢ T₀
F27-det x y z nz with x | y | z
... | T₀ | T₀ | T₀ = ⊥-elim (nz (refl , (refl , refl)))
... | T₀ | T₀ | T₁ = λ ()
... | T₀ | T₀ | T₂ = λ ()
... | T₀ | T₁ | T₀ = λ ()
... | T₀ | T₁ | T₁ = λ ()
... | T₀ | T₁ | T₂ = λ ()
... | T₀ | T₂ | T₀ = λ ()
... | T₀ | T₂ | T₁ = λ ()
... | T₀ | T₂ | T₂ = λ ()
... | T₁ | T₀ | T₀ = λ ()
... | T₁ | T₀ | T₁ = λ ()
... | T₁ | T₀ | T₂ = λ ()
... | T₁ | T₁ | T₀ = λ ()
... | T₁ | T₁ | T₁ = λ ()
... | T₁ | T₁ | T₂ = λ ()
... | T₁ | T₂ | T₀ = λ ()
... | T₁ | T₂ | T₁ = λ ()
... | T₁ | T₂ | T₂ = λ ()
... | T₂ | T₀ | T₀ = λ ()
... | T₂ | T₀ | T₁ = λ ()
... | T₂ | T₀ | T₂ = λ ()
... | T₂ | T₁ | T₀ = λ ()
... | T₂ | T₁ | T₁ = λ ()
... | T₂ | T₁ | T₂ = λ ()
... | T₂ | T₂ | T₀ = λ ()
... | T₂ | T₂ | T₁ = λ ()
... | T₂ | T₂ | T₂ = λ ()
-- 用在参数 c 上: 先换成显式的三值（par-read）, 非零性排除三个系数全为零
F27-det-par : ∀ (c : Fin 3 → Trit) → NonZero (par F27 c) → (det₃ (par F27 c)) ≢ T₀
F27-det-par c ((p , q) , e) d =
  F27-det (c fzero) (c (fsuc fzero)) (c (fsuc (fsuc fzero))) nz′
          (trans (sym (det₃-ext (par-read c))) d)
  where
  -- 三个系数全为零 ⟹ par F27 c 在 (p, q) 处为零, 与 e 矛盾
  nz′ : ¬ ((c fzero ≡ T₀) × ((c (fsuc fzero) ≡ T₀) × (c (fsuc (fsuc fzero)) ≡ T₀)))
  nz′ (e0 , (e1 , e2)) = e (trans (par-read c p q) step)
    where
    step : (par-val (c fzero) (c (fsuc fzero)) (c (fsuc (fsuc fzero)))) p q ≡ T₀
    step =
      trans (cong (λ v → (par-val v (c (fsuc fzero)) (c (fsuc (fsuc fzero)))) p q) e0)
      (trans (cong (λ v → (par-val T₀ v (c (fsuc (fsuc fzero)))) p q) e1)
             (trans (cong (λ v → (par-val T₀ T₀ v) p q) e2) (par-val-zero p q)))

-- F27 的非零元的切片至少 9 项（M39 的 ★★ SL-det≥9）: 至多 8 项的切片分解不存在
H₈ : ∀ c m → m ≤ 8 → NonZero (par F27 c) → SliceSum (par F27 c) m → ⊥
H₈ c m le nz s = <⇒≱ {x = 8} {y = 9} ≤-refl (≤-trans (SL-det≥9 s (F27-det-par c nz)) le)

--------------------------------------------------------------------------------
-- §2 W 的六个生成元、与 F27 正交、三条定义方程、成员判据
--------------------------------------------------------------------------------

-- W 的六个生成元。记号: 每个生成元 = 自己那个基矩阵 + 第 2 行上的修正项。
--   自由位置是 (0,0) (0,1) (0,2) (1,0) (1,1) (1,2)（第 0、1 行的六个）; 第 2 行由三条方程定出来:
--     a₂₂ = −(a₀₀ + a₁₁),  a₂₀ = a₀₀ − a₀₁ − a₁₂,  a₂₁ = −(a₀₂ + a₁₀ + a₁₂)
w : Fin 6 → Mat₃
w fzero = λ i j → (((δc i fzero) ⊗ (δc j fzero)) ⊕ (((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero)))))))
w (fsuc fzero) = λ i j → (((δc i fzero) ⊗ (δc j (fsuc fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
w (fsuc (fsuc fzero)) = λ i j → (((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
w (fsuc (fsuc (fsuc fzero))) = λ i j → (((δc i (fsuc fzero)) ⊗ (δc j fzero)) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
w (fsuc (fsuc (fsuc (fsuc fzero)))) = λ i j → (((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
w (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = λ i j → (((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))) ⊕ ((T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))))
-- 都与 I、N、N² 正交（十八条全是字面量的计算）
orth : ∀ t k → (dot₃ (w t) (F27 k)) ≡ T₀
orth fzero fzero = refl
orth fzero (fsuc fzero) = refl
orth fzero (fsuc (fsuc fzero)) = refl
orth (fsuc fzero) fzero = refl
orth (fsuc fzero) (fsuc fzero) = refl
orth (fsuc fzero) (fsuc (fsuc fzero)) = refl
orth (fsuc (fsuc fzero)) fzero = refl
orth (fsuc (fsuc fzero)) (fsuc fzero) = refl
orth (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
orth (fsuc (fsuc (fsuc fzero))) fzero = refl
orth (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = refl
orth (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = refl
orth (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = refl
orth (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = refl
orth (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) = refl
orth (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = refl
orth (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = refl
orth (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) = refl

-- W 的三条定义方程的左边（写成显式形状）。数值上它恰好刻画「与 I、N、N² 正交」; 这个等价没有进内核, 见文件头。
e₁ e₂ e₃ : (Pos 3 → Trit) → Trit
e₁ a = ((a (fzero , fzero)) ⊕ ((a ((fsuc fzero) , (fsuc fzero))) ⊕ (a ((fsuc (fsuc fzero)) , (fsuc (fsuc fzero))))))
e₂ a = ((a (fzero , (fsuc (fsuc fzero)))) ⊕ ((a ((fsuc fzero) , fzero)) ⊕ ((a ((fsuc fzero) , (fsuc (fsuc fzero)))) ⊕ (a ((fsuc (fsuc fzero)) , (fsuc fzero))))))
e₃ a = ((a (fzero , (fsuc fzero))) ⊕ ((a ((fsuc fzero) , (fsuc fzero))) ⊕ ((a ((fsuc fzero) , (fsuc (fsuc fzero)))) ⊕ ((a ((fsuc (fsuc fzero)) , fzero)) ⊕ (a ((fsuc (fsuc fzero)) , (fsuc (fsuc fzero))))))))

W-eq : (Pos 3 → Trit) → Set
W-eq a = ((e₁ a) ≡ T₀) × (((e₂ a) ≡ T₀) × ((e₃ a) ≡ T₀))

W-eq? : ∀ a → Dec (W-eq a)
W-eq? a with (e₁ a) ≟ₜ T₀ | (e₂ a) ≟ₜ T₀ | (e₃ a) ≟ₜ T₀
... | yes p₁ | yes p₂ | yes p₃ = yes ((p₁ , (p₂ , p₃)))
... | no n₁ | _ | _ = no (λ (p₁ , _) → n₁ p₁)
... | yes _ | no n₂ | _ = no (λ (_ , (p₂ , _)) → n₂ p₂)
... | yes _ | yes _ | no n₃ = no (λ (_ , (_ , p₃)) → n₃ p₃)

-- 三条方程 ⟹ 落在 w 的张成里; 系数就是六个自由位置上的值
W-eq→span : ∀ a → W-eq a → inSpan (λ s → at₃ (w s)) a
W-eq→span a (e1 , (e2 , e3)) = (c , go)
  where
  -- 系数: 六个自由位置上的值
  c : Fin 6 → Trit
  c fzero = (a (fzero , fzero))
  c (fsuc fzero) = (a (fzero , (fsuc fzero)))
  c (fsuc (fsuc fzero)) = (a (fzero , (fsuc (fsuc fzero))))
  c (fsuc (fsuc (fsuc fzero))) = (a ((fsuc fzero) , fzero))
  c (fsuc (fsuc (fsuc (fsuc fzero)))) = (a ((fsuc fzero) , (fsuc fzero)))
  c (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = (a ((fsuc fzero) , (fsuc (fsuc fzero))))
  -- 自由位置上只有自己那一片非零; 第 2 行的三个位置用一条或两条方程（补上为零的项, 再是环恒等式）
  go : ∀ x → (a x) ≡ sumFin (λ s → (c s) ⊗ (at₃ (w s) x))
  go (fzero , fzero) =
    TritSolver.solve 6 (λ x0 x1 x2 x3 x4 x5 →
                       x0 :=
                       ((x0 :* conₜ T₁) :+ ((x1 :* conₜ T₀) :+ ((x2 :* conₜ T₀) :+ ((x3 :* conₜ T₀) :+ ((x4 :* conₜ T₀) :+ ((x5 :* conₜ T₀) :+ conₜ T₀)))))))
      refl (a (fzero , fzero)) (a (fzero , (fsuc fzero))) (a (fzero , (fsuc (fsuc fzero)))) (a ((fsuc fzero) , fzero)) (a ((fsuc fzero) , (fsuc fzero))) (a ((fsuc fzero) , (fsuc (fsuc fzero))))

  go (fzero , (fsuc fzero)) =
    TritSolver.solve 6 (λ x0 x1 x2 x3 x4 x5 →
                       x1 :=
                       ((x0 :* conₜ T₀) :+ ((x1 :* conₜ T₁) :+ ((x2 :* conₜ T₀) :+ ((x3 :* conₜ T₀) :+ ((x4 :* conₜ T₀) :+ ((x5 :* conₜ T₀) :+ conₜ T₀)))))))
      refl (a (fzero , fzero)) (a (fzero , (fsuc fzero))) (a (fzero , (fsuc (fsuc fzero)))) (a ((fsuc fzero) , fzero)) (a ((fsuc fzero) , (fsuc fzero))) (a ((fsuc fzero) , (fsuc (fsuc fzero))))

  go (fzero , (fsuc (fsuc fzero))) =
    TritSolver.solve 6 (λ x0 x1 x2 x3 x4 x5 →
                       x2 :=
                       ((x0 :* conₜ T₀) :+ ((x1 :* conₜ T₀) :+ ((x2 :* conₜ T₁) :+ ((x3 :* conₜ T₀) :+ ((x4 :* conₜ T₀) :+ ((x5 :* conₜ T₀) :+ conₜ T₀)))))))
      refl (a (fzero , fzero)) (a (fzero , (fsuc fzero))) (a (fzero , (fsuc (fsuc fzero)))) (a ((fsuc fzero) , fzero)) (a ((fsuc fzero) , (fsuc fzero))) (a ((fsuc fzero) , (fsuc (fsuc fzero))))

  go ((fsuc fzero) , fzero) =
    TritSolver.solve 6 (λ x0 x1 x2 x3 x4 x5 →
                       x3 :=
                       ((x0 :* conₜ T₀) :+ ((x1 :* conₜ T₀) :+ ((x2 :* conₜ T₀) :+ ((x3 :* conₜ T₁) :+ ((x4 :* conₜ T₀) :+ ((x5 :* conₜ T₀) :+ conₜ T₀)))))))
      refl (a (fzero , fzero)) (a (fzero , (fsuc fzero))) (a (fzero , (fsuc (fsuc fzero)))) (a ((fsuc fzero) , fzero)) (a ((fsuc fzero) , (fsuc fzero))) (a ((fsuc fzero) , (fsuc (fsuc fzero))))

  go ((fsuc fzero) , (fsuc fzero)) =
    TritSolver.solve 6 (λ x0 x1 x2 x3 x4 x5 →
                       x4 :=
                       ((x0 :* conₜ T₀) :+ ((x1 :* conₜ T₀) :+ ((x2 :* conₜ T₀) :+ ((x3 :* conₜ T₀) :+ ((x4 :* conₜ T₁) :+ ((x5 :* conₜ T₀) :+ conₜ T₀)))))))
      refl (a (fzero , fzero)) (a (fzero , (fsuc fzero))) (a (fzero , (fsuc (fsuc fzero)))) (a ((fsuc fzero) , fzero)) (a ((fsuc fzero) , (fsuc fzero))) (a ((fsuc fzero) , (fsuc (fsuc fzero))))

  go ((fsuc fzero) , (fsuc (fsuc fzero))) =
    TritSolver.solve 6 (λ x0 x1 x2 x3 x4 x5 →
                       x5 :=
                       ((x0 :* conₜ T₀) :+ ((x1 :* conₜ T₀) :+ ((x2 :* conₜ T₀) :+ ((x3 :* conₜ T₀) :+ ((x4 :* conₜ T₀) :+ ((x5 :* conₜ T₁) :+ conₜ T₀)))))))
      refl (a (fzero , fzero)) (a (fzero , (fsuc fzero))) (a (fzero , (fsuc (fsuc fzero)))) (a ((fsuc fzero) , fzero)) (a ((fsuc fzero) , (fsuc fzero))) (a ((fsuc fzero) , (fsuc (fsuc fzero))))

  go ((fsuc (fsuc fzero)) , fzero) =
    (trans (⊕-absorb (a ((fsuc (fsuc fzero)) , fzero)) ((a (fzero , fzero)) ⊕ ((a ((fsuc fzero) , (fsuc fzero))) ⊕ (a ((fsuc (fsuc fzero)) , (fsuc (fsuc fzero)))))) e1)
      (trans (⊕-absorb ((a ((fsuc (fsuc fzero)) , fzero)) ⊕ ((a (fzero , fzero)) ⊕ ((a ((fsuc fzero) , (fsuc fzero))) ⊕ (a ((fsuc (fsuc fzero)) , (fsuc (fsuc fzero))))))) ((T₂ ⊗ ((a (fzero , (fsuc fzero))) ⊕ ((a ((fsuc fzero) , (fsuc fzero))) ⊕ ((a ((fsuc fzero) , (fsuc (fsuc fzero)))) ⊕ ((a ((fsuc (fsuc fzero)) , fzero)) ⊕ (a ((fsuc (fsuc fzero)) , (fsuc (fsuc fzero))))))))))
          (trans
            (cong (λ v → (T₂ ⊗ v)) e3) (⊗-zeroʳ T₂))) (        TritSolver.solve 8 (λ x0 x1 x2 x3 x4 x5 p q →
                           p :+ (x0 :+ (x4 :+ q)) :+ ((conₜ T₂) :* (x1 :+ (x4 :+ (x5 :+ (p :+ q))))) :=
                           ((x0 :* conₜ T₁) :+ ((x1 :* conₜ T₂) :+ ((x2 :* conₜ T₀) :+ ((x3 :* conₜ T₀) :+ ((x4 :* conₜ T₀) :+ ((x5 :* conₜ T₂) :+ conₜ T₀)))))))
          refl (a (fzero , fzero)) (a (fzero , (fsuc fzero))) (a (fzero , (fsuc (fsuc fzero)))) (a ((fsuc fzero) , fzero)) (a ((fsuc fzero) , (fsuc fzero))) (a ((fsuc fzero) , (fsuc (fsuc fzero)))) (a ((fsuc (fsuc fzero)) , fzero)) (a ((fsuc (fsuc fzero)) , (fsuc (fsuc fzero)))))))

  go ((fsuc (fsuc fzero)) , (fsuc fzero)) =
    (trans (⊕-absorb (a ((fsuc (fsuc fzero)) , (fsuc fzero))) ((T₂ ⊗ ((a (fzero , (fsuc (fsuc fzero)))) ⊕ ((a ((fsuc fzero) , fzero)) ⊕ ((a ((fsuc fzero) , (fsuc (fsuc fzero)))) ⊕ (a ((fsuc (fsuc fzero)) , (fsuc fzero))))))))
        (trans
          (cong (λ v → (T₂ ⊗ v)) e2) (⊗-zeroʳ T₂))) (        TritSolver.solve 7 (λ x0 x1 x2 x3 x4 x5 p →
                           p :+ ((conₜ T₂) :* (x2 :+ (x3 :+ (x5 :+ p)))) :=
                           ((x0 :* conₜ T₀) :+ ((x1 :* conₜ T₀) :+ ((x2 :* conₜ T₂) :+ ((x3 :* conₜ T₂) :+ ((x4 :* conₜ T₀) :+ ((x5 :* conₜ T₂) :+ conₜ T₀)))))))
          refl (a (fzero , fzero)) (a (fzero , (fsuc fzero))) (a (fzero , (fsuc (fsuc fzero)))) (a ((fsuc fzero) , fzero)) (a ((fsuc fzero) , (fsuc fzero))) (a ((fsuc fzero) , (fsuc (fsuc fzero)))) (a ((fsuc (fsuc fzero)) , (fsuc fzero)))))

  go ((fsuc (fsuc fzero)) , (fsuc (fsuc fzero))) =
    (trans (⊕-absorb (a ((fsuc (fsuc fzero)) , (fsuc (fsuc fzero)))) ((T₂ ⊗ ((a (fzero , fzero)) ⊕ ((a ((fsuc fzero) , (fsuc fzero))) ⊕ (a ((fsuc (fsuc fzero)) , (fsuc (fsuc fzero))))))))
        (trans
          (cong (λ v → (T₂ ⊗ v)) e1) (⊗-zeroʳ T₂))) (        TritSolver.solve 7 (λ x0 x1 x2 x3 x4 x5 q →
                           q :+ ((conₜ T₂) :* (x0 :+ (x4 :+ q))) :=
                           ((x0 :* conₜ T₂) :+ ((x1 :* conₜ T₀) :+ ((x2 :* conₜ T₀) :+ ((x3 :* conₜ T₀) :+ ((x4 :* conₜ T₂) :+ ((x5 :* conₜ T₀) :+ conₜ T₀)))))))
          refl (a (fzero , fzero)) (a (fzero , (fsuc fzero))) (a (fzero , (fsuc (fsuc fzero)))) (a ((fsuc fzero) , fzero)) (a ((fsuc fzero) , (fsuc fzero))) (a ((fsuc fzero) , (fsuc (fsuc fzero)))) (a ((fsuc (fsuc fzero)) , (fsuc (fsuc fzero))))))

--------------------------------------------------------------------------------
-- §3 容量不等式
--------------------------------------------------------------------------------

-- ★★ F27 容量: V = F27（3 维; 非零元全可逆, 切片至少 9 项）, W 由 w 张成、与 F27 正交。
--   对 ⟨3,3,3⟩ 的任何 r 项分解, 首因子落在 W 里的项数 N 满足 N + 11 ≤ r。
--   （= M38 的 ★★ cap-sub 取 d = 6、u = 2、n = 8: suc 2 + 8 = 11）
F27-cap : ∀ {r} (P : Fin r → Set) (P? : ∀ t → Dec (P t)) (ρ : RankLE (Pos 3) (Pos 3) (Out 3) (mm 3) r) →
  (∀ t (p : P t) → inSpan (λ s → at₃ (w s)) (ra ρ t)) →
  (yesCnt P?) + 11 ≤ r
F27-cap = cap-sub 6 2 8 w F27 orth F27-inj H₈

-- 取判据 P = 三条定义方程: 首因子（位置上的函数）满足 W-eq 的项数 N 满足 N + 11 ≤ r
F27-cap⊥ : ∀ {r} (ρ : RankLE (Pos 3) (Pos 3) (Out 3) (mm 3) r) →
  (yesCnt (λ t → W-eq? (ra ρ t))) + 11 ≤ r
F27-cap⊥ ρ = F27-cap (λ t → W-eq (ra ρ t)) (λ t → W-eq? (ra ρ t)) ρ (λ t p → W-eq→span (ra ρ t) p)
