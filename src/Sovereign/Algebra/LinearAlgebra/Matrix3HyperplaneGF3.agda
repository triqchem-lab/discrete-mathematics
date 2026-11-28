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
--     ② HT 的任何分解至少 10 项（★★ hyp-le10）: k = j + 2 项分解给出 Φₕ : F₃⁹ → F₃^{k−1}
--        （主元坐标 + 第 2 项起的系数）。若 Φₕ(ν) = Φₕ(ν'), 差分 HT ν − HT ν' 只剩前两项, 是两个秩一项之和,
--        由 ① 投影后的差为零; 再由主元坐标相同得 ν = ν'。所以 Φₕ 单射, 3⁹ ≤ 3^{k−1}, k ≥ 10;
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
--   sumFin-add·3^-mono-<(GF3RankNullity) / sumFin-scale·rank-cong(TensorRankAlgebraGF3) /
--   fromFun·toFun·fromFun-toFun·toFun-fromFun(GF3Count) / fromFun-cong(GF3BasisCount) / inv3·p-scale-cancel(GF3RowOps) /
--   RankLE(TensorRankIndexGF3) / yesCnt·yesCnt≤·rank-drops·rank-tail·head-tail·LowerBound·inSpan(TensorRankCapacityGF3, M25) /
--   ⊖-zero→≡·neg-zero→zero(Matrix3Factor2GF3, M31) / det₃·det₃-ext·det₃-sum₂(Matrix3DetGF3, M29) / TritSolver。
--   rank-restrict（M22）是 Fin m 单重和上的同一条限制引理; 本件的 rank-slice 是位置对（双重和）版本, 证明同构。
--   预核对: engineering/oracle_matrix_hyperplane_gf3.py（切片公式 / 切片秩 = 3·rank / 投影三条性质 / Laderman 的直线数）。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 where

open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _^_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (<⇒≱; ≮⇒≥; m∸n+n≡m; +-monoʳ-≤; +-comm)
open import Data.Fin using (Fin; combine) renaming (zero to fzero; suc to fsuc)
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
open import Sovereign.Algebra.LinearAlgebra.TensorRankCapacityGF3
  using (yesCnt; yesCnt≤; rank-drops; rank-tail; firstTerm; restTerms; head-tail; LowerBound; inSpan)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3
open import Sovereign.Algebra.LinearAlgebra.Matrix3Factor2GF3 using (⊖-zero→≡; neg-zero→zero)

-- record 字段不随模块按名字导出, 本地打开泛型 record
open RankLE using (ra; rb; rc; rank-eq)

-----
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

--------------------------------------------------------------------------------
-- §3 超平面投影: prj ν = a₀(i₀ j₀)·ν − ⟨a₀, ν⟩·E(i₀ j₀)   （整体差一个非零标量, 不用除法）
--------------------------------------------------------------------------------

-- 把 Mat₃ 读成位置上的函数
at₃ : Mat₃ → Pos 3 → Trit
at₃ A (p , q) = A p q

-- 双重和的三条线性律（Flatten 的 sumX-swap 的邻居）
sumX-cong : ∀ {n} {F G : Pos n → Trit} → (∀ x → (F x) ≡ (G x)) → sumX F ≡ sumX G
sumX-cong h = sumFin-cong (λ p → sumFin-cong (λ q → h (p , q)))

-- 分量形式的外延（x 是变元时 at₃ 不归约, 用这条）
sumX-ext : ∀ {n} {F G : Pos n → Trit} → (∀ p q → (F (p , q)) ≡ (G (p , q))) → sumX F ≡ sumX G
sumX-ext h = sumFin-cong (λ p → sumFin-cong (λ q → h p q))

sumX-add : ∀ {n} (F G : Pos n → Trit) → sumX (λ x → ((F x) ⊕ (G x))) ≡ ((sumX F) ⊕ (sumX G))
sumX-add F G =
  trans (sumFin-cong (λ p → sumFin-add (λ q → F (p , q)) (λ q → G (p , q))))
        (sumFin-add (λ p → sumFin (λ q → F (p , q))) (λ p → sumFin (λ q → G (p , q))))

sumX-scale₃ : ∀ {n} (k : Trit) (u c : Pos n → Trit) →
  sumX (λ x → (k ⊗ ((u x) ⊗ (c x)))) ≡ (k ⊗ sumX (λ x → ((u x) ⊗ (c x))))
sumX-scale₃ k u c =
  trans (sumFin-cong (λ p → sumFin-scale₃ k (λ q → u (p , q)) (λ q → c (p , q))))
        (sumFin-scale k (λ p → sumFin (λ q → ((u (p , q)) ⊗ (c (p , q))))))

-- Σ_x −(s·(u x·e x)) ≡ (−s)·Σ_x u x·e x
sumX-neg : ∀ (s : Trit) (u e : Pos 3 → Trit) →
  sumX (λ x → negate (s ⊗ ((u x) ⊗ (e x)))) ≡ ((negate s) ⊗ sumX (λ x → ((u x) ⊗ (e x))))
sumX-neg s u e =
  trans (sumX-cong (λ x → TritSolver.solve 3 (λ a b c → :- (a :* (b :* c)) := (:- a) :* (b :* c)) refl s (u x) (e x)))
        (sumX-scale₃ (negate s) u e)

-- −y·x ≡ −(x·y)
neg-⊗-order : ∀ (x y : Trit) → (negate y) ⊗ x ≡ negate (x ⊗ y)
neg-⊗-order x y = TritSolver.solve 2 (λ a b → (:- b) :* a := :- (a :* b)) refl x y

-- 内积 ⟨A, B⟩ = Σ_{pq} A_{pq}·B_{pq}
dot₃ : Mat₃ → Mat₃ → Trit
dot₃ A B = sumX (λ x → ((at₃ A x) ⊗ (at₃ B x)))

dot₃-T₂ : ∀ (a₀ A B : Mat₃) →
  sumX (λ x → ((at₃ a₀ x) ⊗ ((at₃ A x) ⊕ (T₂ ⊗ (at₃ B x))))) ≡ ((dot₃ a₀ A) ⊕ (T₂ ⊗ (dot₃ a₀ B)))
dot₃-T₂ a₀ A B =
  trans (sumX-cong (λ x → TritSolver.solve 4 (λ p r t s → p :* (r :+ (t :* s)) := (p :* r) :+ (t :* (p :* s)))
                                       refl (at₃ a₀ x) (at₃ A x) T₂ (at₃ B x)))
        (trans (sumX-add (λ x → ((at₃ a₀ x) ⊗ (at₃ A x))) (λ x → (T₂ ⊗ ((at₃ a₀ x) ⊗ (at₃ B x)))))
              (cong (λ v → (dot₃ a₀ A) ⊕ v) (sumX-scale₃ T₂ (at₃ a₀) (at₃ B))))

dot₃-mix : ∀ (a₀ A B : Mat₃) →
  (dot₃ a₀ (λ p q → ((A p q) ⊕ (T₂ ⊗ (B p q))))) ≡
  sumX (λ x → ((at₃ a₀ x) ⊗ ((at₃ A x) ⊕ (T₂ ⊗ (at₃ B x)))))
-- 逐点: 对具体位置 (p, q) 两边都归约
dot₃-mix-pt : ∀ (a₀ A B : Mat₃) (p q : Fin 3) →
  ((at₃ a₀ (p , q)) ⊗ (at₃ (λ i j → ((A i j) ⊕ (T₂ ⊗ (B i j)))) (p , q))) ≡
  ((at₃ a₀ (p , q)) ⊗ ((at₃ A (p , q)) ⊕ (T₂ ⊗ (at₃ B (p , q)))))
dot₃-mix-pt a₀ A B p q = refl
dot₃-mix a₀ A B = sumX-ext (dot₃-mix-pt a₀ A B)

dot₃-T₂′ : ∀ (a₀ A B : Mat₃) →
  (dot₃ a₀ (λ p q → ((A p q) ⊕ (T₂ ⊗ (B p q))))) ≡ ((dot₃ a₀ A) ⊕ (T₂ ⊗ (dot₃ a₀ B)))
dot₃-T₂′ a₀ A B = trans (dot₃-mix a₀ A B) (dot₃-T₂ a₀ A B)

-- 沿 E(i₀ j₀) 方向把 ν 投到 ker a₀ 上
prj : Mat₃ → Fin 3 → Fin 3 → Mat₃ → Mat₃
prj a₀ i₀ j₀ ν i j = ((a₀ i₀ j₀) ⊗ (ν i j)) ⊕ negate ((dot₃ a₀ ν) ⊗ ((δc i₀ i) ⊗ (δc j₀ j)))

-- 位置上的读法（x 是变元时 at₃ 不归约, 所以单列）
at₃-prj : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) (ν : Mat₃) (x : Pos 3) →
  (at₃ (prj a₀ i₀ j₀ ν) x) ≡
  ((a₀ i₀ j₀) ⊗ (at₃ ν x)) ⊕ negate ((dot₃ a₀ ν) ⊗ ((δc i₀ (proj₁ x)) ⊗ (δc j₀ (proj₂ x))))
at₃-prj a₀ i₀ j₀ ν (p , q) = refl

-- 基矩阵: 只在 (i, j) 处为 1
basis-mat : Fin 3 → Fin 3 → Mat₃
basis-mat i j p q = (δc i p) ⊗ (δc j q)

at₃-basis : ∀ (i j : Fin 3) (x : Pos 3) → (at₃ (basis-mat i j) x) ≡ ((δc i (proj₁ x)) ⊗ (δc j (proj₂ x)))
at₃-basis i j (p , q) = refl

-- ⟨A, E(i₀ j₀)⟩ = A(i₀ j₀): 三步（换序 → 对列求和 → 对行求和）
bp₁ : ∀ (A : Mat₃) (i₀ j₀ : Fin 3) →
  sumX (λ x → ((at₃ A x) ⊗ ((δc i₀ (proj₁ x)) ⊗ (δc j₀ (proj₂ x))))) ≡
  sumX (λ x → ((δc j₀ (proj₂ x)) ⊗ ((at₃ A x) ⊗ (δc i₀ (proj₁ x)))))
bp₁ A i₀ j₀ = sumX-cong (λ x → TritSolver.solve 3 (λ a r s → a :* (r :* s) := s :* (a :* r))
                                       refl (at₃ A x) (δc i₀ (proj₁ x)) (δc j₀ (proj₂ x)))

bp₂ : ∀ (A : Mat₃) (i₀ j₀ : Fin 3) →
  sumX (λ x → ((δc j₀ (proj₂ x)) ⊗ ((at₃ A x) ⊗ (δc i₀ (proj₁ x))))) ≡
  sumFin (λ p → ((A p j₀) ⊗ (δc i₀ p)))
bp₂ A i₀ j₀ = sumFin-cong (λ p → sumFin-δ (λ q → ((A p q) ⊗ (δc i₀ p))) j₀)

bp₃ : ∀ (A : Mat₃) (i₀ j₀ : Fin 3) → sumFin (λ p → ((A p j₀) ⊗ (δc i₀ p))) ≡ (A i₀ j₀)
bp₃ A i₀ j₀ =
  trans (sumFin-cong (λ p → TritSolver.solve 2 (λ a r → a :* r := r :* a) refl (A p j₀) (δc i₀ p)))
        (sumFin-δ (λ p → A p j₀) i₀)

basis-pick : ∀ (A : Mat₃) (i₀ j₀ : Fin 3) →
  sumX (λ x → ((at₃ A x) ⊗ ((δc i₀ (proj₁ x)) ⊗ (δc j₀ (proj₂ x))))) ≡ (A i₀ j₀)
basis-pick A i₀ j₀ = trans (bp₁ A i₀ j₀) (trans (bp₂ A i₀ j₀) (bp₃ A i₀ j₀))

-- ⟨A, E(i₀ j₀)⟩ = A(i₀ j₀)
dot₃-basis : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) → (dot₃ a₀ (basis-mat i₀ j₀)) ≡ (a₀ i₀ j₀)
dot₃-basis a₀ i₀ j₀ =
  trans (sumX-cong (λ x → cong (λ v → (at₃ a₀ x) ⊗ v) (at₃-basis i₀ j₀ x))) (basis-pick a₀ i₀ j₀)

dot₃-prj : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) (ν : Mat₃) →
  (dot₃ a₀ (prj a₀ i₀ j₀ ν)) ≡
  sumX (λ x → ((at₃ a₀ x) ⊗ (((a₀ i₀ j₀) ⊗ (at₃ ν x)) ⊕
                             negate ((dot₃ a₀ ν) ⊗ ((δc i₀ (proj₁ x)) ⊗ (δc j₀ (proj₂ x)))))))
dot₃-prj a₀ i₀ j₀ ν = sumX-cong (λ x → cong (λ v → (at₃ a₀ x) ⊗ v) (at₃-prj a₀ i₀ j₀ ν x))

-- ★ 投影落在核里: ⟨a₀, prj ν⟩ = a₀(i₀ j₀)·⟨a₀,ν⟩ − ⟨a₀,ν⟩·a₀(i₀ j₀) = 0
prj-kernel : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) (ν : Mat₃) → (dot₃ a₀ (prj a₀ i₀ j₀ ν)) ≡ T₀
prj-kernel a₀ i₀ j₀ ν = trans (dot₃-prj a₀ i₀ j₀ ν) (trans k₁ k₂)
  where
  d₃ : Pos 3 → Trit
  d₃ x = (δc i₀ (proj₁ x)) ⊗ (δc j₀ (proj₂ x))
  F : Pos 3 → Trit
  F x = (a₀ i₀ j₀) ⊗ ((at₃ a₀ x) ⊗ (at₃ ν x))
  G : Pos 3 → Trit
  G x = negate ((dot₃ a₀ ν) ⊗ ((at₃ a₀ x) ⊗ (d₃ x)))
  -- 逐项重排 → 可加性拆成两块 → 第一块提出 a₀(i₀ j₀), 第二块提出 −⟨a₀,ν⟩ 并用基矩阵的内积
  k₁ : sumX (λ x → ((at₃ a₀ x) ⊗ (((a₀ i₀ j₀) ⊗ (at₃ ν x)) ⊕ negate ((dot₃ a₀ ν) ⊗ (d₃ x))))) ≡
       ((a₀ i₀ j₀) ⊗ (dot₃ a₀ ν)) ⊕ ((negate (dot₃ a₀ ν)) ⊗ (a₀ i₀ j₀))
  k₁ =
    trans (sumX-cong (λ x → TritSolver.solve 5 (λ p q r s e → p :* ((q :* r) :+ :- (s :* e)) := (q :* (p :* r)) :+ :- (s :* (p :* e)))
                                       refl (at₃ a₀ x) (a₀ i₀ j₀) (at₃ ν x) (dot₃ a₀ ν) (d₃ x)))
          (trans (sumX-add F G)
                (trans (cong (λ v → v ⊕ (sumX G)) (sumX-scale₃ (a₀ i₀ j₀) (at₃ a₀) (at₃ ν)))
                      (trans (cong (λ v → ((a₀ i₀ j₀) ⊗ (dot₃ a₀ ν)) ⊕ v) (sumX-neg (dot₃ a₀ ν) (at₃ a₀) d₃))
                            (cong (λ v → ((a₀ i₀ j₀) ⊗ (dot₃ a₀ ν)) ⊕ ((negate (dot₃ a₀ ν)) ⊗ v)) (basis-pick a₀ i₀ j₀)))))
  k₂ : ((a₀ i₀ j₀) ⊗ (dot₃ a₀ ν)) ⊕ ((negate (dot₃ a₀ ν)) ⊗ (a₀ i₀ j₀)) ≡ T₀
  k₂ = trans (cong (λ v → ((a₀ i₀ j₀) ⊗ (dot₃ a₀ ν)) ⊕ v) (neg-⊗-order (a₀ i₀ j₀) (dot₃ a₀ ν)))
             (⊕-inverse ((a₀ i₀ j₀) ⊗ (dot₃ a₀ ν)))

-- a·x ≡ 0, a ≠ 0 ⟹ x ≡ 0
⊗-zero-cancel : ∀ (a x : Trit) → a ≢ T₀ → (a ⊗ x) ≡ T₀ → x ≡ T₀
⊗-zero-cancel a x piv h =
  trans (sym (p-scale-cancel a x piv)) (trans (cong (λ v → (inv3 a) ⊗ v) h) (⊗-zeroʳ (inv3 a)))

-- 主元处的读法: prj ν (i₀ j₀) ≡ a₀(i₀ j₀)·ν(i₀ j₀) − ⟨a₀, ν⟩
prj-piv : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) (ν : Mat₃) →
  (prj a₀ i₀ j₀ ν i₀ j₀) ≡ (((a₀ i₀ j₀) ⊗ (ν i₀ j₀)) ⊕ negate (dot₃ a₀ ν))
prj-piv a₀ i₀ j₀ ν =
  trans (cong (λ v → ((a₀ i₀ j₀) ⊗ (ν i₀ j₀)) ⊕ negate ((dot₃ a₀ ν) ⊗ v)) δδ-one)
        (cong (λ v → ((a₀ i₀ j₀) ⊗ (ν i₀ j₀)) ⊕ negate v) (⊗-identityʳ (dot₃ a₀ ν)))
  where
  δδ-one : ((δc i₀ i₀) ⊗ (δc j₀ j₀)) ≡ T₁
  δδ-one = trans (cong (λ v → (δc i₀ i₀) ⊗ v) (δc-self j₀)) (trans (cong (λ v → v ⊗ T₁) (δc-self i₀)) refl)

-- ★ 主元复原: prj ν ≡ 0 且 ν 的主元为 0 ⟹ ν ≡ 0（核恰好是直线 span{E(i₀ j₀)}）
prj-inj : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) (ν : Mat₃) → ((a₀ i₀ j₀) ≢ T₀) →
  (∀ p q → (prj a₀ i₀ j₀ ν p q) ≡ T₀) → ((ν i₀ j₀) ≡ T₀) → ∀ p q → (ν p q) ≡ T₀
prj-inj a₀ i₀ j₀ ν piv h hv p q = ⊗-zero-cancel (a₀ i₀ j₀) (ν p q) piv nonpiv
  where
  -- 主元处: a₀(i₀ j₀)·ν(i₀ j₀) − ⟨a₀,ν⟩ = 0, 而 ν(i₀ j₀) = 0 ⟹ ⟨a₀,ν⟩ = 0
  d-zero : (dot₃ a₀ ν) ≡ T₀
  d-zero = neg-zero→zero (dot₃ a₀ ν) (sym zero-eq)
    where
    zero-eq : T₀ ≡ negate (dot₃ a₀ ν)
    zero-eq =
      trans (trans (sym (h i₀ j₀)) (prj-piv a₀ i₀ j₀ ν))
            (trans (cong (λ v → v ⊕ negate (dot₃ a₀ ν))
                         (trans (cong (λ v → (a₀ i₀ j₀) ⊗ v) hv) (⊗-zeroʳ (a₀ i₀ j₀))))
                  (⊕-identityˡ (negate (dot₃ a₀ ν))))
  -- 其余位置: a₀(i₀ j₀)·ν(p q) − ⟨a₀,ν⟩·δδ = 0 且 ⟨a₀,ν⟩ = 0 ⟹ a₀(i₀ j₀)·ν(p q) = 0
  nonpiv : ((a₀ i₀ j₀) ⊗ (ν p q)) ≡ T₀
  nonpiv =
    trans (sym (⊕-identityʳ ((a₀ i₀ j₀) ⊗ (ν p q))))
          (trans (cong (λ v → ((a₀ i₀ j₀) ⊗ (ν p q)) ⊕ v) zero-δδ) (h p q))
    where
    zero-δδ : T₀ ≡ negate ((dot₃ a₀ ν) ⊗ ((δc i₀ p) ⊗ (δc j₀ q)))
    zero-δδ =
      trans (sym (cong (λ v → negate v) (⊗-zeroˡ ((δc i₀ p) ⊗ (δc j₀ q)))))
            (cong (λ v → negate (v ⊗ ((δc i₀ p) ⊗ (δc j₀ q)))) (sym d-zero))

-- 线性: prj (A + 2·B) ≡ prj A + 2·prj B
prj-lin : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) (A B : Mat₃) (i j : Fin 3) →
  (prj a₀ i₀ j₀ (λ p q → ((A p q) ⊕ (T₂ ⊗ (B p q)))) i j) ≡
  ((prj a₀ i₀ j₀ A i j) ⊕ (T₂ ⊗ (prj a₀ i₀ j₀ B i j)))
prj-lin a₀ i₀ j₀ A B i j =
  trans (cong (λ v → ((a₀ i₀ j₀) ⊗ ((A i j) ⊕ (T₂ ⊗ (B i j)))) ⊕ negate (v ⊗ ((δc i₀ i) ⊗ (δc j₀ j))))
             (dot₃-T₂′ a₀ A B))
        (TritSolver.solve 7 (λ x y u v w d t → (x :* (y :+ (t :* u))) :+ :- ((v :+ (t :* w)) :* d)
                                                := ((x :* y) :+ :- (v :* d)) :+ (t :* ((x :* u) :+ :- (w :* d))))
                          refl (a₀ i₀ j₀) (A i j) (B i j) (dot₃ a₀ A) (dot₃ a₀ B) ((δc i₀ i) ⊗ (δc j₀ j)) T₂)

-- 0 ↦ 1 ↦ 2 ↦ 0（与自身永不相等）
rot₃ : Fin 3 → Fin 3
rot₃ fzero = fsuc fzero
rot₃ (fsuc fzero) = fsuc (fsuc fzero)
rot₃ (fsuc (fsuc fzero)) = fzero

rot₃≢ : ∀ i → i ≢ (rot₃ i)
rot₃≢ fzero ()
rot₃≢ (fsuc fzero) ()
rot₃≢ (fsuc (fsuc fzero)) ()

-- 非零见证: prj 把 E(rot i₀, j₀) 送到在 (rot i₀, j₀) 处取值 a₀(i₀ j₀) 的矩阵, 不是零
prj-ne : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) → (prj a₀ i₀ j₀ (basis-mat (rot₃ i₀) j₀) (rot₃ i₀) j₀) ≡ (a₀ i₀ j₀)
prj-ne a₀ i₀ j₀ =
  trans (cong (λ v → ((a₀ i₀ j₀) ⊗ v) ⊕ negate ((dot₃ a₀ (basis-mat (rot₃ i₀) j₀)) ⊗ ((δc i₀ (rot₃ i₀)) ⊗ (δc j₀ j₀))))
             δδ-one)
  (trans (cong (λ v → ((a₀ i₀ j₀) ⊗ T₁) ⊕ negate (v ⊗ ((δc i₀ (rot₃ i₀)) ⊗ (δc j₀ j₀))))
               (dot₃-basis a₀ (rot₃ i₀) j₀))
        (trans (cong (λ v → ((a₀ i₀ j₀) ⊗ T₁) ⊕ negate ((a₀ (rot₃ i₀) j₀) ⊗ v)) δδ-zero)
              (trans (cong (λ v → v ⊕ negate ((a₀ (rot₃ i₀) j₀) ⊗ T₀)) (⊗-identityʳ (a₀ i₀ j₀)))
                    (trans (cong (λ v → (a₀ i₀ j₀) ⊕ negate v) (⊗-zeroʳ (a₀ (rot₃ i₀) j₀)))
                          (⊕-identityʳ (a₀ i₀ j₀))))))
  where
  δδ-one : ((δc (rot₃ i₀) (rot₃ i₀)) ⊗ (δc j₀ j₀)) ≡ T₁
  δδ-one = trans (cong (λ v → (δc (rot₃ i₀) (rot₃ i₀)) ⊗ v) (δc-self j₀))
                 (trans (cong (λ v → v ⊗ T₁) (δc-self (rot₃ i₀))) refl)
  δδ-zero : ((δc i₀ (rot₃ i₀)) ⊗ (δc j₀ j₀)) ≡ T₀
  δδ-zero = trans (cong (λ v → v ⊗ (δc j₀ j₀)) (δc-neq i₀ (rot₃ i₀) (rot₃≢ i₀))) (⊗-zeroˡ (δc j₀ j₀))

prj-ne≢ : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) → ((a₀ i₀ j₀) ≢ T₀) → ((prj a₀ i₀ j₀ (basis-mat (rot₃ i₀) j₀) (rot₃ i₀) j₀) ≢ T₀)
prj-ne≢ a₀ i₀ j₀ piv e = piv (trans (sym (prj-ne a₀ i₀ j₀)) e)

--------------------------------------------------------------------------------
-- §4 ★ 缩合限制: 首因子向量空间上的线性映射不增加项数
--------------------------------------------------------------------------------

-- 核心等式: Σ_i (Σ_x s x ⊗ a i x) ⊗ (b i y ⊗ c i z) ≡ Σ_x s x ⊗ T x y z
--   （M22 restrict-eq 的位置对版本: 和换成双重和, 证明同构）
slice-eq : ∀ {n r} {Y Z : Set} (T : Pos n → Y → Z → Trit) (ρ : RankLE (Pos n) Y Z T r) (s : Pos n → Trit) (y : Y) (z : Z) →
  sumFin (λ i → (sumX (λ x → ((s x) ⊗ (ra ρ i x)))) ⊗ ((rb ρ i y) ⊗ (rc ρ i z))) ≡
  sumX (λ x → ((s x) ⊗ (T x y z)))
slice-eq {n} {r} {Y} {Z} T ρ s y z =
  trans (sumFin-cong stepA) (trans stepB1 (trans stepB2 (trans stepB3 (sumX-cong stepC))))
  where
  bc : Fin r → Trit
  bc i = (rb ρ i y) ⊗ (rc ρ i z)
  g : Pos n → Fin r → Trit
  g x i = (bc i) ⊗ ((s x) ⊗ (ra ρ i x))
  -- 每个项: 对调两个因子, 再把 bc 分配进对 x 的求和
  stepA : ∀ i → (sumX (λ x → ((s x) ⊗ (ra ρ i x)))) ⊗ (bc i) ≡ sumX (λ x → (g x i))
  stepA i = trans (⊗-comm (sumX (λ x → ((s x) ⊗ (ra ρ i x)))) (bc i)) (sym (sumX-scale₃ (bc i) s (ra ρ i)))
  -- 两个和交换的三步: 补单位元 T₁ → sumX-swap → 去掉单位元
  stepB1 : sumFin (λ i → sumX (λ x → (g x i))) ≡ sumFin (λ i → ((sumX (λ x → (g x i))) ⊗ T₁))
  stepB1 = sumFin-cong (λ i → sym (⊗-identityʳ (sumX (λ x → (g x i)))))
  stepB2 : sumFin (λ i → ((sumX (λ x → (g x i))) ⊗ T₁)) ≡ sumX (λ x → sumFin (λ i → ((g x i) ⊗ T₁)))
  stepB2 = sumX-swap g (λ _ → T₁)
  stepB3 : sumX (λ x → sumFin (λ i → ((g x i) ⊗ T₁))) ≡ sumX (λ x → sumFin (λ i → (g x i)))
  stepB3 = sumX-cong (λ x → sumFin-cong (λ i → ⊗-identityʳ (g x i)))
  -- 每个 x: 重排, 提公因子 s x, 再用原分解
  stepC1 : ∀ x i → ((bc i) ⊗ ((s x) ⊗ (ra ρ i x))) ≡ ((s x) ⊗ ((ra ρ i x) ⊗ (bc i)))
  stepC1 x i = trans (⊗-comm (bc i) ((s x) ⊗ (ra ρ i x))) (⊗-assoc (s x) (ra ρ i x) (bc i))
  stepC : ∀ x → sumFin (λ i → (g x i)) ≡ ((s x) ⊗ (T x y z))
  stepC x = trans (sumFin-cong (λ i → stepC1 x i))
                 (trans (sumFin-scale₃ (s x) (λ i → ra ρ i x) bc) (cong (λ v → (s x) ⊗ v) (rank-eq ρ x y z)))

-- ★ 缩合限制: 首因子与一族向量 s j 缩合后的张量 Σ_x s j x ⊗ T x y z 仍有 r 项分解
rank-slice : (X' : Set) → ∀ {n r} {Y Z : Set} (T : Pos n → Y → Z → Trit) (s : X' → Pos n → Trit) →
  RankLE (Pos n) Y Z T r → RankLE X' Y Z (λ j y z → sumX (λ x → ((s j x) ⊗ (T x y z)))) r
rank-slice X' T s ρ = record
  { ra = λ i j → sumX (λ x → ((s j x) ⊗ (ra ρ i x)))
  ; rb = rb ρ
  ; rc = rc ρ
  ; rank-eq = λ j y z → slice-eq T ρ (s j) y z
  }

-- 限制到超平面的张量: 首因子投影到 ker a₀ 之后的切片
HT : Mat₃ → Fin 3 → Fin 3 → Mat₃ → Pos 3 → Out 3 → Trit
HT a₀ i₀ j₀ ν y z = SL (prj a₀ i₀ j₀ ν) y z

-- 切片就是位置上的双重和
SL-sumX : ∀ (A : Mat₃) (y : Pos 3) (z : Out 3) → sumX (λ x → ((at₃ A x) ⊗ (mm 3 x y z))) ≡ (SL A y z)
SL-sumX A y z = refl

-- ★ ⟨3,3,3⟩ 的 r 项分解限制到超平面仍是 r 项（首因子 = 投影后的 ν 与原首因子的内积）
hyp-decomp : ∀ {r} (ρ : RankLE (Pos 3) (Pos 3) (Out 3) (mm 3) r) (a₀ : Mat₃) (i₀ j₀ : Fin 3) →
  RankLE Mat₃ (Pos 3) (Out 3) (HT a₀ i₀ j₀) r
hyp-decomp ρ a₀ i₀ j₀ =
  rank-cong (λ ν y z → SL-sumX (prj a₀ i₀ j₀ ν) y z) (rank-slice Mat₃ (mm 3) (λ ν → at₃ (prj a₀ i₀ j₀ ν)) ρ)

--------------------------------------------------------------------------------
-- §5 ★★ 限制到超平面的张量至少 10 项
--------------------------------------------------------------------------------

-- x + 2x ≡ 0
⊕T₂ : ∀ x → (x ⊕ (T₂ ⊗ x)) ≡ T₀
⊕T₂ T₀ = refl
⊕T₂ T₁ = refl
⊕T₂ T₂ = refl

-- −x ≡ 2·x
neg≡T₂⊗ : ∀ x → (negate x) ≡ (T₂ ⊗ x)
neg≡T₂⊗ T₀ = refl
neg≡T₂⊗ T₁ = refl
neg≡T₂⊗ T₂ = refl

SL-cong : ∀ (A B : Mat₃) (y : Pos 3) (z : Out 3) → (∀ i j → (A i j) ≡ (B i j)) → (SL A y z) ≡ (SL B y z)
SL-cong A B y z h = sumFin-cong (λ i → sumFin-cong (λ j → cong (λ v → v ⊗ (mm 3 (i , j) y z)) (h i j)))

-- 切片对系数向量的差分: SL (A + 2·B) ≡ SL A + 2·SL B（SL-lin 的加式换序）
SL-diff : ∀ (A B : Mat₃) (y : Pos 3) (z : Out 3) →
  (SL (λ i j → ((A i j) ⊕ (T₂ ⊗ (B i j)))) y z) ≡ ((SL A y z) ⊕ (T₂ ⊗ (SL B y z)))
SL-diff A B y z =
  trans (SL-cong (λ i j → ((A i j) ⊕ (T₂ ⊗ (B i j)))) (λ i j → ((T₂ ⊗ (B i j)) ⊕ (A i j))) y z
                 (λ i j → ⊕-comm (A i j) (T₂ ⊗ (B i j))))
        (trans (SL-lin T₂ B A y z) (⊕-comm (T₂ ⊗ (SL B y z)) (SL A y z)))

-- 0 项分解: HT ≡ 0, 切片是两个秩一项之和（权全为零）⟹ 投影恒零
hyp-zero : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) (ρ : RankLE Mat₃ (Pos 3) (Out 3) (HT a₀ i₀ j₀) zero) (ν : Mat₃) →
  ∀ i j → (prj a₀ i₀ j₀ ν i j) ≡ T₀
hyp-zero a₀ i₀ j₀ ρ ν = SL-not-2 (prj a₀ i₀ j₀ ν) w₀ p₀ q₀ h
  where
  w₀ : Fin 2 → Trit
  w₀ = λ _ → T₀
  p₀ : Fin 2 → Pos 3 → Trit
  p₀ = λ _ _ → T₁
  q₀ : Fin 2 → Out 3 → Trit
  q₀ = λ _ _ → T₁
  h : ∀ y z → (SL (prj a₀ i₀ j₀ ν) y z) ≡ sumFin (λ u → ((w₀ u) ⊗ ((p₀ u y) ⊗ (q₀ u z))))
  h y z = sym (rank-eq ρ ν y z)

-- 1 项分解: HT 是一个秩一项, 当然是两个秩一项之和 ⟹ 投影恒零
hyp-one : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) (ρ : RankLE Mat₃ (Pos 3) (Out 3) (HT a₀ i₀ j₀) (suc zero)) (ν : Mat₃) →
  ∀ i j → (prj a₀ i₀ j₀ ν i j) ≡ T₀
hyp-one a₀ i₀ j₀ ρ ν = SL-not-2 (prj a₀ i₀ j₀ ν) w₁ p₁ q₁ h
  where
  w₁ : Fin 2 → Trit
  w₁ fzero = ra ρ fzero ν
  w₁ (fsuc u) = T₀
  p₁ : Fin 2 → Pos 3 → Trit
  p₁ fzero = rb ρ fzero
  p₁ (fsuc u) = λ _ → T₁
  q₁ : Fin 2 → Out 3 → Trit
  q₁ fzero = rc ρ fzero
  q₁ (fsuc u) = λ _ → T₁
  h : ∀ y z → (SL (prj a₀ i₀ j₀ ν) y z) ≡ sumFin (λ u → ((w₁ u) ⊗ ((p₁ u y) ⊗ (q₁ u z))))
  h y z = trans (sym (rank-eq ρ ν y z)) refl

-- Φₕ: 主元坐标 + 第 2 项起（到第 j+1 项）的系数（k = j + 2 项分解里, 丢掉前两项）
Φₕ : ∀ {j} (a₀ : Mat₃) (i₀ j₀ : Fin 3) (ρ : RankLE Mat₃ (Pos 3) (Out 3) (HT a₀ i₀ j₀) (suc (suc j))) (ν : Mat₃) →
  Fin (suc j) → Trit
Φₕ a₀ i₀ j₀ ρ ν fzero = ν i₀ j₀
Φₕ a₀ i₀ j₀ ρ ν (fsuc i) = ra (rank-tail (rank-tail ρ)) i ν

-- ★ Φₕ 单射: 坐标相同的两个 ν, 差分只剩被丢掉的两项（★ SL-not-2）, 投影后的差为零; 主元坐标再把它复原
Φₕ-inj : ∀ {j} (a₀ : Mat₃) (i₀ j₀ : Fin 3) → ((a₀ i₀ j₀) ≢ T₀) →
  (ρ : RankLE Mat₃ (Pos 3) (Out 3) (HT a₀ i₀ j₀) (suc (suc j))) (ν ν' : Mat₃) →
  (∀ i → (Φₕ a₀ i₀ j₀ ρ ν i) ≡ (Φₕ a₀ i₀ j₀ ρ ν' i)) → ∀ x → (at₃ ν x) ≡ (at₃ ν' x)
Φₕ-inj {j} a₀ i₀ j₀ piv ρ ν ν' hyp (p , q) = ⊖-zero→≡ (ν p q) (ν' p q) diff
  where
  h₀ : (ν i₀ j₀) ≡ (ν' i₀ j₀)
  h₀ = hyp fzero
  -- 差分矩阵 ν − ν'
  ν₀ : Mat₃
  ν₀ i j' = (ν i j') ⊕ (T₂ ⊗ (ν' i j'))
  -- 分解在第 0、1 项处连拆两次（M25 的 rank-tail）: 第 0 项、第 1 项、其余 j 项
  ρ₁ : RankLE Mat₃ (Pos 3) (Out 3) (restTerms ρ) (suc j)
  ρ₁ = rank-tail ρ
  ρ₂ : RankLE Mat₃ (Pos 3) (Out 3) (restTerms ρ₁) j
  ρ₂ = rank-tail ρ₁
  t₀ : Mat₃ → Pos 3 → Out 3 → Trit
  t₀ u y z = firstTerm ρ u y z
  t₁ : Mat₃ → Pos 3 → Out 3 → Trit
  t₁ u y z = firstTerm ρ₁ u y z
  S : Mat₃ → Pos 3 → Out 3 → Trit
  S u y z = restTerms ρ₁ u y z
  split : ∀ u y z → (HT a₀ i₀ j₀ u y z) ≡ ((t₀ u y z) ⊕ ((t₁ u y z) ⊕ (S u y z)))
  split u y z = trans (head-tail ρ u y z) (cong (λ v → (t₀ u y z) ⊕ v) (head-tail ρ₁ u y z))
  -- 其余 j 项的读法: 第 i 个系数就是原分解的第 i+2 个首因子
  t₀-Read : ∀ u y z → (t₀ u y z) ≡ ((ra ρ fzero u) ⊗ ((rb ρ fzero y) ⊗ (rc ρ fzero z)))
  t₀-Read u y z = refl
  t₁-Read : ∀ u y z → (t₁ u y z) ≡ ((ra ρ (fsuc fzero) u) ⊗ ((rb ρ (fsuc fzero) y) ⊗ (rc ρ (fsuc fzero) z)))
  t₁-Read u y z = refl
  S-Read : ∀ u y z → (S u y z) ≡ sumFin (λ i → ((ra ρ₂ i u) ⊗ ((rb ρ₂ i y) ⊗ (rc ρ₂ i z))))
  S-Read u y z = refl
  hi : ∀ i → (ra ρ₂ i ν) ≡ (ra ρ₂ i ν')
  hi i = hyp (fsuc i)
  -- (a) 其余 j 项的差分为零
  S≡ : ∀ y z → (S ν y z) ≡ (S ν' y z)
  S≡ y z = trans (S-Read ν y z) (trans (sumFin-cong (λ i → cong (λ c → c ⊗ ((rb ρ₂ i y) ⊗ (rc ρ₂ i z))) (hi i))) (sym (S-Read ν' y z)))
  Sa : ∀ y z → ((S ν y z) ⊕ (T₂ ⊗ (S ν' y z))) ≡ T₀
  Sa y z = trans (cong (λ v → (S ν y z) ⊕ (T₂ ⊗ v)) (sym (S≡ y z))) (⊕T₂ (S ν y z))
  -- 两项的权: a ⊕ 2·a′, 左右向量不变
  ww : Fin 2 → Trit
  ww fzero = (ra ρ fzero ν) ⊕ (T₂ ⊗ (ra ρ fzero ν'))
  ww (fsuc fzero) = (ra ρ (fsuc fzero) ν) ⊕ (T₂ ⊗ (ra ρ (fsuc fzero) ν'))
  pp : Fin 2 → Pos 3 → Trit
  pp fzero = rb ρ fzero
  pp (fsuc fzero) = rb ρ (fsuc fzero)
  qq : Fin 2 → Out 3 → Trit
  qq fzero = rc ρ fzero
  qq (fsuc fzero) = rc ρ (fsuc fzero)
  -- (b) 被丢掉的一项, 差分是一个秩一项
  Db₀ : ∀ (a b : Trit) (c : Pos 3 → Trit) (d : Out 3 → Trit) y z →
    ((a ⊗ ((c y) ⊗ (d z))) ⊕ (T₂ ⊗ (b ⊗ ((c y) ⊗ (d z))))) ≡ ((a ⊕ (T₂ ⊗ b)) ⊗ ((c y) ⊗ (d z)))
  Db₀ a b c d y z =
    sym (trans (⊗-distribʳ-⊕ a (T₂ ⊗ b) ((c y) ⊗ (d z)))
              (cong (λ v → (a ⊗ ((c y) ⊗ (d z))) ⊕ v) (⊗-assoc T₂ b ((c y) ⊗ (d z)))))
  -- (c) 合起来: HT ν − HT ν' = (t₀ ν − t₀ ν') ⊕ ((t₁ ν − t₁ ν') ⊕ T₀), 是两个秩一项之和
  two : ∀ y z → ((HT a₀ i₀ j₀ ν y z) ⊕ (T₂ ⊗ (HT a₀ i₀ j₀ ν' y z))) ≡
                  sumFin (λ u → ((ww u) ⊗ ((pp u y) ⊗ (qq u z))))
  two y z =
    trans (cong (λ v → v ⊕ (T₂ ⊗ (HT a₀ i₀ j₀ ν' y z))) (split ν y z))
    (trans (cong (λ v → ((t₀ ν y z) ⊕ ((t₁ ν y z) ⊕ (S ν y z))) ⊕ (T₂ ⊗ v)) (split ν' y z))
    (trans (TritSolver.solve 7 (λ a b c a' b' c' t → (a :+ (b :+ c)) :+ (t :* (a' :+ (b' :+ c')))
                                                  := (a :+ (t :* a')) :+ ((b :+ (t :* b')) :+ (c :+ (t :* c'))))
                              refl (t₀ ν y z) (t₁ ν y z) (S ν y z) (t₀ ν' y z) (t₁ ν' y z) (S ν' y z) T₂)
    (trans (cong (λ v → ((t₀ ν y z) ⊕ (T₂ ⊗ (t₀ ν' y z))) ⊕ (((t₁ ν y z) ⊕ (T₂ ⊗ (t₁ ν' y z))) ⊕ v)) (Sa y z))
           (trans (cong (λ v → v ⊕ (((t₁ ν y z) ⊕ (T₂ ⊗ (t₁ ν' y z))) ⊕ T₀)) (Db₀ (ra ρ fzero ν) (ra ρ fzero ν') (rb ρ fzero) (rc ρ fzero) y z))
                  (trans (cong (λ v → ((ww fzero) ⊗ ((pp fzero y) ⊗ (qq fzero z))) ⊕ (v ⊕ T₀))
                                (Db₀ (ra ρ (fsuc fzero) ν) (ra ρ (fsuc fzero) ν') (rb ρ (fsuc fzero)) (rc ρ (fsuc fzero)) y z))
                         refl)))))
  -- (d) 左边又是 SL (prj ν₀): 切片对系数向量线性, 投影也线性
  lhs : ∀ y z → ((HT a₀ i₀ j₀ ν y z) ⊕ (T₂ ⊗ (HT a₀ i₀ j₀ ν' y z))) ≡ (SL (prj a₀ i₀ j₀ ν₀) y z)
  lhs y z =
    trans (sym (SL-diff (prj a₀ i₀ j₀ ν) (prj a₀ i₀ j₀ ν') y z))
          (SL-cong dν (prj a₀ i₀ j₀ ν₀) y z (λ i j' → sym (prj-lin a₀ i₀ j₀ ν ν' i j')))
    where
    dν : Mat₃
    dν i j' = (prj a₀ i₀ j₀ ν i j') ⊕ (T₂ ⊗ (prj a₀ i₀ j₀ ν' i j'))
  -- 由 ★ SL-not-2: 投影后的差为零
  h2 : ∀ y z → (SL (prj a₀ i₀ j₀ ν₀) y z) ≡ sumFin (λ u → ((ww u) ⊗ ((pp u y) ⊗ (qq u z))))
  h2 y z = trans (sym (lhs y z)) (two y z)
  zall : ∀ i j' → (prj a₀ i₀ j₀ ν₀ i j') ≡ T₀
  zall = SL-not-2 (prj a₀ i₀ j₀ ν₀) ww pp qq h2
  -- 主元坐标相同 ⟹ 差分的主元为 0
  zpiv : (ν₀ i₀ j₀) ≡ T₀
  zpiv = trans (sym (cong (λ v → (ν i₀ j₀) ⊕ (T₂ ⊗ v)) h₀)) (⊕T₂ (ν i₀ j₀))
  -- ★ prj-inj: 差分本身为零
  zν₀ : ∀ x → (at₃ ν₀ x) ≡ T₀
  zν₀ x = prj-inj a₀ i₀ j₀ ν₀ piv zall zpiv (proj₁ x) (proj₂ x)
  diff : ((ν p q) ⊕ negate (ν' p q)) ≡ T₀
  diff = trans (cong (λ s → (ν p q) ⊕ s) (neg≡T₂⊗ (ν' p q))) (zν₀ (p , q))

-- 鸽笼: Φₕ 单射 ⟹ 3⁹ ≤ 3^{j+1} ⟹ j + 1 ≥ 9
hyp-ge9 : ∀ {j} (a₀ : Mat₃) (i₀ j₀ : Fin 3) → ((a₀ i₀ j₀) ≢ T₀) →
  (ρ : RankLE Mat₃ (Pos 3) (Out 3) (HT a₀ i₀ j₀) (suc (suc j))) → 9 ≤ (suc j)
hyp-ge9 {j} a₀ i₀ j₀ piv ρ = ≮⇒≥ contra
  where
  -- 解码: Fin (3⁹) 上的系数 ↦ 矩阵（位置按 combine 编号）
  dec₉ : Fin (3 ^ 9) → Mat₃
  dec₉ κ p q = toFun 9 κ (combine p q)
  φ : Fin (3 ^ 9) → Fin (3 ^ (suc j))
  φ κ = fromFun (suc j) (Φₕ a₀ i₀ j₀ ρ (dec₉ κ))
  -- 单射: 坐标相同 ⟹（Φₕ 单射）矩阵逐点相同 ⟹ 编号全同 ⟹ 原下标相同
  φ-injective : Injective _≡_ _≡_ φ
  φ-injective {κ} {κ'} h =
    trans (sym (fromFun-toFun 9 κ))
      (trans (fromFun-cong 9 (toFun 9 κ) (toFun 9 κ') all-eq)
             (fromFun-toFun 9 κ'))
    where
    Φₕ-eq : ∀ i → (Φₕ a₀ i₀ j₀ ρ (dec₉ κ) i) ≡ (Φₕ a₀ i₀ j₀ ρ (dec₉ κ') i)
    Φₕ-eq i = trans (sym (toFun-fromFun (suc j) (Φₕ a₀ i₀ j₀ ρ (dec₉ κ)) i))
                   (trans (cong (λ z → toFun (suc j) z i) h)
                          (toFun-fromFun (suc j) (Φₕ a₀ i₀ j₀ ρ (dec₉ κ')) i))
    dec-eq : ∀ x → (at₃ (dec₉ κ) x) ≡ (at₃ (dec₉ κ') x)
    dec-eq x = Φₕ-inj a₀ i₀ j₀ piv ρ (dec₉ κ) (dec₉ κ') Φₕ-eq x
    all-eq : ∀ c → (toFun 9 κ c) ≡ (toFun 9 κ' c)
    all-eq c with combine-surjective {3} {3} c
    ... | i , l , hij = trans (sym (cong (toFun 9 κ) hij)) (trans (dec-eq (i , l)) (cong (toFun 9 κ') hij))
  count : (3 ^ 9) ≤ (3 ^ (suc j))
  count = injective⇒≤ φ-injective
  contra : (suc j) < 9 → ⊥
  contra hlt = <⇒≱ (3^-mono-< hlt) count

-- ★★ 限制到超平面的张量至少 10 项
--   0、1 项: HT 是至多一项的双线性型, 与非零见证矛盾; 2 项以上: k = j + 2 时 Φₕ 单射给出 j + 1 ≥ 9
hyp-le10 : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) → ((a₀ i₀ j₀) ≢ T₀) → LowerBound (HT a₀ i₀ j₀) 10
hyp-le10 a₀ i₀ j₀ piv zero ρ =
  ⊥-elim (prj-ne≢ a₀ i₀ j₀ piv (hyp-zero a₀ i₀ j₀ ρ (basis-mat (rot₃ i₀) j₀) (rot₃ i₀) j₀))
hyp-le10 a₀ i₀ j₀ piv (suc zero) ρ =
  ⊥-elim (prj-ne≢ a₀ i₀ j₀ piv (hyp-one a₀ i₀ j₀ ρ (basis-mat (rot₃ i₀) j₀) (rot₃ i₀) j₀))
hyp-le10 a₀ i₀ j₀ piv (suc (suc j)) ρ = s≤s (hyp-ge9 a₀ i₀ j₀ piv ρ)

--------------------------------------------------------------------------------
-- §6 ★★ 直线容量
--------------------------------------------------------------------------------

-- 可判定的全称量词
dec-∀ : ∀ {n} {Q : Fin n → Set} → (∀ i → Dec (Q i)) → Dec (∀ i → Q i)
dec-∀ {zero} d = yes (λ ())
dec-∀ {suc n} d with d fzero | dec-∀ (λ i → d (fsuc i))
... | yes p | yes q = yes (λ { fzero → p ; (fsuc i) → q i })
... | yes _ | no nq = no (λ h → nq (λ i → h (fsuc i)))
... | no np | _ = no (λ h → np (h fzero))

-- 与 a₀ 成比例: 在主元 (i₀ j₀) 处判定（对所有 pq: a(i₀ j₀)·a₀ pq ≡ a₀(i₀ j₀)·a pq）
LineProp : Mat₃ → Fin 3 → Fin 3 → (Pos 3 → Trit) → Set
LineProp a₀ i₀ j₀ a = ∀ p q → (a (i₀ , j₀)) ⊗ (a₀ p q) ≡ (a₀ i₀ j₀) ⊗ (a (p , q))

LineProp? : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) (a : Pos 3 → Trit) → Dec (LineProp a₀ i₀ j₀ a)
LineProp? a₀ i₀ j₀ a = dec-∀ (λ p → dec-∀ (λ q → (a (i₀ , j₀)) ⊗ (a₀ p q) ≟ₜ (a₀ i₀ j₀) ⊗ (a (p , q))))

-- 成比例 ⟹ a x ≡ (a(i₀ j₀)·a₀(i₀ j₀)⁻¹)·a₀ x
prop-coef : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) (a : Pos 3 → Trit) → ((a₀ i₀ j₀) ≢ T₀) → (LineProp a₀ i₀ j₀ a) →
  ∀ x → (a x) ≡ (((a (i₀ , j₀)) ⊗ (inv3 (a₀ i₀ j₀))) ⊗ (at₃ a₀ x))
prop-coef a₀ i₀ j₀ a piv pr (p , q) =
  sym (trans (TritSolver.solve 3 (λ u v b → (u :* v) :* b := v :* (u :* b))
                          refl (a (i₀ , j₀)) (inv3 (a₀ i₀ j₀)) (a₀ p q))
            (trans (cong (λ v → (inv3 (a₀ i₀ j₀)) ⊗ v) (pr p q)) (p-scale-cancel (a₀ i₀ j₀) (a (p , q)) piv)))

-- 成比例的首因子在限制张量上恒零: ⟨prj ν, a⟩ = c·⟨a₀, prj ν⟩ = 0
prop-vanish : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) (a : Pos 3 → Trit) → ((a₀ i₀ j₀) ≢ T₀) → (LineProp a₀ i₀ j₀ a) →
  ∀ (ν : Mat₃) → sumX (λ x → ((at₃ (prj a₀ i₀ j₀ ν) x) ⊗ (a x))) ≡ T₀
prop-vanish a₀ i₀ j₀ a piv pr ν =
  trans (sumX-cong (λ x → cong (λ v → (at₃ (prj a₀ i₀ j₀ ν) x) ⊗ v) (prop-coef a₀ i₀ j₀ a piv pr x)))
        (trans (sumX-cong (λ x → TritSolver.solve 3 (λ u c v → u :* (c :* v) := c :* (v :* u))
                                           refl (at₃ (prj a₀ i₀ j₀ ν) x) ((a (i₀ , j₀)) ⊗ (inv3 (a₀ i₀ j₀))) (at₃ a₀ x)))
              (trans (sumX-scale₃ ((a (i₀ , j₀)) ⊗ (inv3 (a₀ i₀ j₀))) (at₃ a₀) (at₃ (prj a₀ i₀ j₀ ν)))
                    (trans (cong (λ v → ((a (i₀ , j₀)) ⊗ (inv3 (a₀ i₀ j₀))) ⊗ v) (prj-kernel a₀ i₀ j₀ ν))
                          (⊗-zeroʳ ((a (i₀ , j₀)) ⊗ (inv3 (a₀ i₀ j₀)))))))

-- ★★ 直线容量: ⟨3,3,3⟩ 的 r 项分解里, 首因子与 a₀ 成比例的项至多 r − 10 个
--   （成比例的项在超平面上全为零 → 丢掉后仍有分解 M25 rank-drops → 至少 10 项 ★★ hyp-le10 → N + 10 ≤ r）
line-capacity : ∀ {r} (ρ : RankLE (Pos 3) (Pos 3) (Out 3) (mm 3) r) (a₀ : Mat₃) (i₀ j₀ : Fin 3) →
  ((a₀ i₀ j₀) ≢ T₀) → (yesCnt (λ t → LineProp? a₀ i₀ j₀ (ra ρ t))) + 10 ≤ r
line-capacity {r} ρ a₀ i₀ j₀ piv =
  -- 右端: N + (r ∸ N) = (r ∸ N) + N = r
  subst (λ v → (yesCnt (λ t → LineProp? a₀ i₀ j₀ (ra ρ t))) + 10 ≤ v)
        (trans (+-comm (yesCnt (λ t → LineProp? a₀ i₀ j₀ (ra ρ t))) (r ∸ yesCnt (λ t → LineProp? a₀ i₀ j₀ (ra ρ t))))
               (m∸n+n≡m (yesCnt≤ (λ t → LineProp? a₀ i₀ j₀ (ra ρ t)))))
        (+-monoʳ-≤ (yesCnt (λ t → LineProp? a₀ i₀ j₀ (ra ρ t)))
          (hyp-le10 a₀ i₀ j₀ piv _
            (rank-drops (HT a₀ i₀ j₀) (λ t → LineProp a₀ i₀ j₀ (ra ρ t)) (λ t → LineProp? a₀ i₀ j₀ (ra ρ t))
                        (hyp-decomp ρ a₀ i₀ j₀) van)))
  where
  van : ∀ t (p : LineProp a₀ i₀ j₀ (ra ρ t)) (ν : Mat₃) → (ra (hyp-decomp ρ a₀ i₀ j₀) t ν) ≡ T₀
  van t p ν = prop-vanish a₀ i₀ j₀ (ra ρ t) piv p ν

-- 与 M25 的词汇对接: 「主元处成比例」⟺「落在 span{a₀} 里」
prop→inSpan : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) (a : Pos 3 → Trit) → ((a₀ i₀ j₀) ≢ T₀) → (LineProp a₀ i₀ j₀ a) →
  inSpan (λ (_ : Fin 1) → at₃ a₀) a
prop→inSpan a₀ i₀ j₀ a piv pr =
  (λ (_ : Fin 1) → (a (i₀ , j₀)) ⊗ (inv3 (a₀ i₀ j₀))) ,
  (λ x → trans (prop-coef a₀ i₀ j₀ a piv pr x)
               (sym (⊕-identityʳ (((a (i₀ , j₀)) ⊗ (inv3 (a₀ i₀ j₀))) ⊗ (at₃ a₀ x)))))

inSpan→prop : ∀ (a₀ : Mat₃) (i₀ j₀ : Fin 3) (a : Pos 3 → Trit) → inSpan (λ (_ : Fin 1) → at₃ a₀) a → LineProp a₀ i₀ j₀ a
inSpan→prop a₀ i₀ j₀ a (c , e) p q =
  trans (cong (λ v → v ⊗ (a₀ p q)) at-piv)
        (trans (TritSolver.solve 3 (λ u x y → (u :* x) :* y := x :* (u :* y)) refl (c fzero) (a₀ i₀ j₀) (a₀ p q))
               (sym (cong (λ v → (a₀ i₀ j₀) ⊗ v) at-pq)))
  where
  -- a(i₀ j₀) ≡ c₀·a₀(i₀ j₀),  a(p q) ≡ c₀·a₀(p q)（去掉尾部的 T₀）
  at-piv : (a (i₀ , j₀)) ≡ ((c fzero) ⊗ (a₀ i₀ j₀))
  at-piv = trans (e (i₀ , j₀)) (⊕-identityʳ ((c fzero) ⊗ (a₀ i₀ j₀)))
  at-pq : (a (p , q)) ≡ ((c fzero) ⊗ (a₀ p q))
  at-pq = trans (e (p , q)) (⊕-identityʳ ((c fzero) ⊗ (a₀ p q)))
