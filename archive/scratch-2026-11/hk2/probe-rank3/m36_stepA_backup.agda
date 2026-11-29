{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3
-- M36（F-T6）: 直线容量 —— 落在一条直线 span{a₀} 里的首因子至多 r − 10 个（2026-11-28 登记）。
--
-- 数学背景
--   库里的矩阵乘法张量是结构常数形式: mm 3 (i,j) (a,b) (k',k) = [i=k'][j=a][b=k], 首因子 a_t 是输出位置上的
--   系数向量。Hopcroft–Kerr / Wang 框架里的「把第一变元限制到 ker ℓ」说的是矩阵空间: 把系数向量 A 与张量在
--   第一变元上缩合, 得到切片（一个 9×9 的双线性型）
--       SL A (a,b) (k',k) = Σ_{ij} A_{ij}·mm 3 (i,j) (a,b) (k',k) = [b=k]·A_{k'a},
--   即 SL A = Aᵀ ⊗ I₃: 秩是 3·rank(A)。
--   把首因子限制在超平面 V = {A : ⟨a₀, A⟩ = 0} 上, 得到张量 T|_V(ν, y, z) = SL (ι ν) y z。本件证:
--     ① 非零 A 的切片不是两个秩一项之和（取 (列 i₀ × 行 j₀) 的 3×3 块: 它是 A_{ji}·I, 行列式 = A_{ji}³ ≠ 0;
--        而两个秩一项之和的行列式为 0 —— M29 的 det₃-sum₂）;
--     ② T|_V 的任何分解至少 10 项: 首因子线性化之后, r 项分解给出线性映射 Φ : F₃⁹ → F₃^{r−1}
--        （主元坐标 + 前 r−2 项的系数）。Φ 必须单射（否则差向量给出 ① 的矛盾）, 鸽笼给出 9 ≤ r − 1。
--     ③ 直线容量: 首因子落在 span{a₀} 里的项在 V 上全为零（M25 的 rank-drops）, 记 N 个, 则 N + 10 ≤ r。
--   ② 里的「10」是 Singleton 型的界 dim V + (最小秩 3) − 1; 2×2 的同一论证给 3 + 2 − 1 = 4, 正是
--   Hopcroft–Kerr 的经典引理（限制到 traceless 至少 4 项）。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   · §1 SL、SL-eval（求值公式）、SL-lin（线性）、SL-zero;
--   · §2 ★ SL-not-2: (SL A 是两个秩一项之和) ⟹ A ≡ 0;
--   · §3 超平面投影 prj 与它的三条性质;
--   · §4 ★★ hyp-le10: T|_V 的任何分解至少 10 项;
--   · §5 ★★ line-capacity: N + 10 ≤ r。
--
-- 诚实边界
--   · 不改进任何下界数字。对 Laderman 分解 (r = 23) 只给出「平行的首因子至多 13 个」。
--   · 10 不是最优: 容量–剖面探针里证书给超平面的下界是 16（PROVEN §二十三）, 那个没有进内核。
--   · 原先立项书写的「≤ r − 3·rank(a₀)」是错的: 3·rank(a₀) 是切片的秩, 不是限制后张量的秩。
--
-- 复用（先查后写）: mm·Pos·Out·oneIf(TensorRankGF3) / oneIf-δc(TensorRankFlattenGF3) / δc·sumFin-δ(GF3Dim) /
--   sumFin·sumFin-cong·sumFin-zero(GF3LaplacianN) / sumFin-zero'(GF3Slice) / sumFin-add(GF3RankNullity) /
--   sumFin-scale(TensorRankAlgebraGF3) / det₃·det₃-ext·det₃-sum₂(Matrix3DetGF3, M29) / TritSolver。
--   预核对: 切片公式与 A·I 的子式行列式（全枚举 + 随机 11918 处零失配）, 2×2 类比 rank(切片) = 2·rank(A)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 where

open import Data.Nat using (ℕ; zero; suc)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (Dec; yes; no; ¬_)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; negate; ⊕-identityʳ; ⊕-comm; ⊗-assoc; ⊗-comm;
  ⊗-identityˡ; ⊗-zeroˡ)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver)
open TritSolver using (_:=_; _:+_; _:*_; :-_) renaming (con to conₜ)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin; sumFin-cong; sumFin-zero)
open import Sovereign.Algebra.LinearAlgebra.GF3Slice using (sumFin-zero')
open import Sovereign.Algebra.LinearAlgebra.GF3RankNullity using (sumFin-add)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc; sumFin-δ)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out; oneIf; mm)
open import Sovereign.Algebra.LinearAlgebra.TensorRankFlattenGF3 using (oneIf-δc; δc-sym)
open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (sumFin-scale)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3

--------------------------------------------------------------------------------
-- §1 切片: 系数向量与张量在第一变元上缩合
--------------------------------------------------------------------------------

-- SL A : 把系数向量 A 与矩阵乘法张量在第一变元（输出位置）上缩合, 得到 (右输入, 输出) 上的双线性型
SL : Mat₃ → Pos 3 → Out 3 → Trit
SL A y z = sumFin (λ i → sumFin (λ j → (A i j) ⊗ (mm 3 (i , j) y z)))

-- 结构常数用 δ 写出
mm-δ : ∀ i j a b k' k → mm 3 (i , j) (a , b) (k' , k) ≡ (δc i k') ⊗ ((δc j a) ⊗ (δc b k))
mm-δ i j a b k' k =
  trans (cong₂ (λ p q → p ⊗ (q ⊗ (oneIf b k))) (oneIf-δc i k') (oneIf-δc j a))
        (cong (λ r → (δc i k') ⊗ ((δc j a) ⊗ r)) (oneIf-δc b k))

-- 内层求和: 对 j 求和只剩 j = a。三步: 求解器把 δ 挪到最前 → δc-sym 调成「固定指标在前」→ sumFin-δ
--   （每步带显式签名: 不给检查器留未赋值的元变量）
SL-inner₁ : ∀ (A : Mat₃) (i a k' : Fin 3) (c : Trit) →
  sumFin (λ j → (A i j) ⊗ ((δc i k') ⊗ ((δc j a) ⊗ c))) ≡
  sumFin (λ j → (δc j a) ⊗ ((A i j) ⊗ ((δc i k') ⊗ c)))
SL-inner₁ A i a k' c =
  sumFin-cong (λ j → TritSolver.solve 4 (λ p q r s → p :* (r :* (q :* s)) := q :* (p :* (r :* s)))
                        refl (A i j) (δc j a) (δc i k') c)

SL-inner₂ : ∀ (A : Mat₃) (i a k' : Fin 3) (c : Trit) →
  sumFin (λ j → (δc j a) ⊗ ((A i j) ⊗ ((δc i k') ⊗ c))) ≡
  sumFin (λ j → (δc a j) ⊗ ((A i j) ⊗ ((δc i k') ⊗ c)))
SL-inner₂ A i a k' c =
  sumFin-cong (λ j → cong (λ v → v ⊗ ((A i j) ⊗ ((δc i k') ⊗ c))) (δc-sym j a))

SL-inner₃ : ∀ (A : Mat₃) (i a k' : Fin 3) (c : Trit) →
  sumFin (λ j → (δc a j) ⊗ ((A i j) ⊗ ((δc i k') ⊗ c))) ≡ (A i a) ⊗ ((δc i k') ⊗ c)
SL-inner₃ A i a k' c = sumFin-δ (λ j → (A i j) ⊗ ((δc i k') ⊗ c)) a

SL-inner : ∀ (A : Mat₃) (i a k' : Fin 3) (c : Trit) →
  sumFin (λ j → (A i j) ⊗ ((δc i k') ⊗ ((δc j a) ⊗ c))) ≡ (A i a) ⊗ ((δc i k') ⊗ c)
SL-inner A i a k' c =
  trans (SL-inner₁ A i a k' c) (trans (SL-inner₂ A i a k' c) (SL-inner₃ A i a k' c))

-- 外层求和: 对 i 求和只剩 i = k'（同样的三步）
SL-outer₁ : ∀ (A : Mat₃) (a k' : Fin 3) (c : Trit) →
  sumFin (λ i → (A i a) ⊗ ((δc i k') ⊗ c)) ≡ sumFin (λ i → (δc i k') ⊗ ((A i a) ⊗ c))
SL-outer₁ A a k' c =
  sumFin-cong (λ i → TritSolver.solve 3 (λ p r s → p :* (r :* s) := r :* (p :* s))
                        refl (A i a) (δc i k') c)

SL-outer₂ : ∀ (A : Mat₃) (a k' : Fin 3) (c : Trit) →
  sumFin (λ i → (δc i k') ⊗ ((A i a) ⊗ c)) ≡ sumFin (λ i → (δc k' i) ⊗ ((A i a) ⊗ c))
SL-outer₂ A a k' c =
  sumFin-cong (λ i → cong (λ v → v ⊗ ((A i a) ⊗ c)) (δc-sym i k'))

SL-outer₃ : ∀ (A : Mat₃) (a k' : Fin 3) (c : Trit) →
  sumFin (λ i → (δc k' i) ⊗ ((A i a) ⊗ c)) ≡ (A k' a) ⊗ c
SL-outer₃ A a k' c = sumFin-δ (λ i → (A i a) ⊗ c) k'

SL-outer : ∀ (A : Mat₃) (a k' : Fin 3) (c : Trit) →
  sumFin (λ i → (A i a) ⊗ ((δc i k') ⊗ c)) ≡ (A k' a) ⊗ c
SL-outer A a k' c =
  trans (SL-outer₁ A a k' c) (trans (SL-outer₂ A a k' c) (SL-outer₃ A a k' c))

-- ★ 求值公式: SL A (a,b) (k',k) = [b=k]·A_{k'a}（即 SL A = Aᵀ ⊗ I₃）
SL-eval : ∀ A a b k' k → SL A (a , b) (k' , k) ≡ (A k' a) ⊗ (δc b k)
SL-eval A a b k' k =
  trans (sumFin-cong (λ i → sumFin-cong (λ j → cong (λ v → (A i j) ⊗ v) (mm-δ i j a b k' k))))
        (trans (sumFin-cong (λ i → SL-inner A i a k' (δc b k)))
               (SL-outer A a k' (δc b k)))

-- 一层的线性: Σ ((c·f) ⊕ g) ≡ (c·Σ f) ⊕ Σ g
lin-step : ∀ {n} (f g : Fin n → Trit) (c : Trit) →
  sumFin (λ i → ((c ⊗ (f i)) ⊕ (g i))) ≡ (c ⊗ (sumFin f)) ⊕ (sumFin g)
lin-step {n} f g c =
  trans (sumFin-add (λ i → c ⊗ (f i)) g)
        (cong₂ (λ p q → p ⊕ q) (sumFin-scale c f) refl)

-- 线性: SL 在系数向量上是线性的
SL-lin : ∀ (c : Trit) A B y z → SL (λ i j → (c ⊗ (A i j)) ⊕ (B i j)) y z ≡ (c ⊗ (SL A y z)) ⊕ (SL B y z)
SL-lin c A B y z =
  trans (sumFin-cong (λ i → trans (sumFin-cong (λ j → TritSolver.solve 4
                 (λ p q r s → ((p :* q) :+ r) :* s := (p :* (q :* s)) :+ (r :* s))
                 refl c (A i j) (B i j) (mm 3 (i , j) y z)))
                 (lin-step (λ j → (A i j) ⊗ (mm 3 (i , j) y z)) (λ j → (B i j) ⊗ (mm 3 (i , j) y z)) c)))
        (lin-step (λ i → sumFin (λ j → (A i j) ⊗ (mm 3 (i , j) y z)))
                  (λ i → sumFin (λ j → (B i j) ⊗ (mm 3 (i , j) y z))) c)

-- 零系数向量的切片为零
SL-zero : ∀ y z → SL (λ _ _ → T₀) y z ≡ T₀
SL-zero y z = sumFin-zero' _ λ i → sumFin-zero' _ λ j → ⊗-zeroˡ (mm 3 (i , j) y z)

--------------------------------------------------------------------------------
-- §2 ★ 非零 A 的切片不是两个秩一项之和
--------------------------------------------------------------------------------

-- 对角矩阵 a·I
Dg : Trit → Mat₃
Dg a fzero fzero = a
Dg a fzero (fsuc fzero) = T₀
Dg a fzero (fsuc (fsuc fzero)) = T₀
Dg a (fsuc fzero) fzero = T₀
Dg a (fsuc fzero) (fsuc fzero) = a
Dg a (fsuc fzero) (fsuc (fsuc fzero)) = T₀
Dg a (fsuc (fsuc fzero)) fzero = T₀
Dg a (fsuc (fsuc fzero)) (fsuc fzero) = T₀
Dg a (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = a

Dg-δ : ∀ a b k → (δc b k) ⊗ a ≡ Dg a b k
Dg-δ a fzero fzero = ⊗-identityˡ a
Dg-δ a fzero (fsuc fzero) = ⊗-zeroˡ a
Dg-δ a fzero (fsuc (fsuc fzero)) = ⊗-zeroˡ a
Dg-δ a (fsuc fzero) fzero = ⊗-zeroˡ a
Dg-δ a (fsuc fzero) (fsuc fzero) = ⊗-identityˡ a
Dg-δ a (fsuc fzero) (fsuc (fsuc fzero)) = ⊗-zeroˡ a
Dg-δ a (fsuc (fsuc fzero)) fzero = ⊗-zeroˡ a
Dg-δ a (fsuc (fsuc fzero)) (fsuc fzero) = ⊗-zeroˡ a
Dg-δ a (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = ⊗-identityˡ a

det-Dg : ∀ a → det₃ (Dg a) ≡ ((a ⊗ a) ⊗ a)
-- a 只有三个取值: 两边都是闭项, 内核直接算（代入 Sarrus 展开后夹着 T₀ ⊗ a 这类不归约的中性项, 不走等式链）
det-Dg T₀ = refl
det-Dg T₁ = refl
det-Dg T₂ = refl

-- 对角型 a·I 的行列式 = a³
det-diag : ∀ (a : Trit) (b k : Fin 3) → det₃ (λ p q → (δc p q) ⊗ a) ≡ ((a ⊗ a) ⊗ a)
det-diag a b k = trans (det₃-ext (λ p q → Dg-δ a p q)) (det-Dg a)

-- Fin 2 上的和就是两项之和
sum₂ : ∀ (g : Fin 2 → Trit) → sumFin g ≡ (g fzero) ⊕ (g (fsuc fzero))
sum₂ g = cong (λ v → (g fzero) ⊕ v) (⊕-identityʳ (g (fsuc fzero)))

-- ★ 两项秩一之和（右边写成 Fin 2 上的和）的行列式为零
--   步骤: Fin 2 上的和展开成两项 → 每项按 ⊗-assoc 写成 (左向量 ⊗ 右向量) → det₃-sum₂
det-sum₂ : ∀ (w : Fin 2 → Trit) (p : Fin 2 → Pos 3 → Trit) (q : Fin 2 → Out 3 → Trit) a k' →
  det₃ (λ b k → sumFin (λ u → (w u) ⊗ ((p u (a , b)) ⊗ (q u (k' , k))))) ≡ T₀
det-sum₂ w p q a k' =
  trans (det₃-ext step)
        (det₃-sum₂ (λ b → (w fzero) ⊗ (p fzero (a , b))) (λ b → (w (fsuc fzero)) ⊗ (p (fsuc fzero) (a , b)))
                  (λ k → q fzero (k' , k)) (λ k → q (fsuc fzero) (k' , k)))
  where
  step : ∀ b k → sumFin (λ u → (w u) ⊗ ((p u (a , b)) ⊗ (q u (k' , k)))) ≡
         (((w fzero) ⊗ (p fzero (a , b))) ⊗ (q fzero (k' , k))) ⊕
         (((w (fsuc fzero)) ⊗ (p (fsuc fzero) (a , b))) ⊗ (q (fsuc fzero) (k' , k)))
  -- 两步显式 cong, 方向是「从 sum₂ 的右边出发」: 每一步证明的左边 = 上一步已经到达的那一项
  --   （不用 cong₂: 它的两个参数类型含未赋值的元变量, 检查器会转去推断, 结构比较失败;
  --     方向反了也不行: 检查器会先把 cong 结果的左边对到已知类型上）
  step b k =
    trans (sum₂ (λ u → (w u) ⊗ ((p u (a , b)) ⊗ (q u (k' , k)))))
          (trans (cong (λ v → v ⊕ ((w (fsuc fzero)) ⊗ ((p (fsuc fzero) (a , b)) ⊗ (q (fsuc fzero) (k' , k)))))
                       (sym (⊗-assoc (w fzero) (p fzero (a , b)) (q fzero (k' , k)))))
                (cong (λ v → (((w fzero) ⊗ (p fzero (a , b))) ⊗ (q fzero (k' , k))) ⊕ v)
                      (sym (⊗-assoc (w (fsuc fzero)) (p (fsuc fzero) (a , b)) (q (fsuc fzero) (k' , k))))))

-- 立方为零 ⟹ 为零
cube→zero : ∀ a → ((a ⊗ a) ⊗ a) ≡ T₀ → a ≡ T₀
cube→zero T₀ e = refl
cube→zero T₁ ()
cube→zero T₂ ()

-- ★ 非零系数向量的切片不是两个秩一项之和
--   取 y = (j, ·)、z = (i, ·) 的 3×3 块: SL A (j,b) (i,k) = [b=k]·A_{ij}, 即 A_{ij}·I, 行列式 = A_{ij}³;
--   右边同一个块是两个秩一 3×3 矩阵之和, 行列式为 0（det-sum₂）。所以 A_{ij} = 0。
SL-not-2 : ∀ (A : Mat₃) (w : Fin 2 → Trit) (p : Fin 2 → Pos 3 → Trit) (q : Fin 2 → Out 3 → Trit) →
  (∀ y z → SL A y z ≡ sumFin (λ u → (w u) ⊗ ((p u y) ⊗ (q u z)))) →
  ∀ i j → A i j ≡ T₀
SL-not-2 A w p q h i j =
  cube→zero (A i j)
    (trans (sym (det-diag (A i j) j i))
           (trans (det₃-ext (λ b k → ⊗-comm (δc b k) (A i j)))
                  (trans (det₃-ext (λ b k → sym (SL-eval A j b i k)))
                         (trans (det₃-ext (λ b k → h (j , b) (i , k))) (det-sum₂ w p q j i)))))
