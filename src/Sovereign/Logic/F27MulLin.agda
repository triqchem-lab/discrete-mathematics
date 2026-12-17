{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.F27MulLin
-- mm₃（3×3 矩阵乘法，TensorRankTransportGF3）的线性律：合同、数乘、加法、有限和、双线性。
--
-- 数学背景
--   mm₃ X Y i j = Σₖ X i k ⊗ Y k j（三项和）。本件只做一件事：把 sumFin 的线性律搬到 mm₃ 上。
--   库里此前没有任何 mm₃ 的引理（2026-12-16 全库查：以 mm₃ 开头的顶层签名只有定义本身）。
--   本件证的是：
--     · mm₃-cong：两个因子逐位合同 ⟹ 乘积逐位合同；
--     · mm₃-scaleˡ / mm₃-scaleʳ、mm₃-addˡ / mm₃-addʳ：对一个因子的数乘与加法；
--     · mm₃-sumˡ / mm₃-sumʳ：一个因子是有限和（对项数归纳）；
--     · ★ mm₃-lin：两个因子都是「系数 ⊗ 基」的三项和时，乘积是基元素乘积的双重和：
--       (Σₐ xₐ·Aₐ)·(Σ_b y_b·B_b) = Σₐ Σ_b (xₐ·y_b)·(Aₐ·B_b)。
--   用途见 F27Reps：一份 S(R) 对乘法封闭，只需查 9 个基元素的乘积，再由 mm₃-lin 推到任意两个成员。
--
-- 诚实边界
--   · 没有结合律、单位律、逆（库里也没有）；F27Reps 的求逆只能逐个成员枚举。
--   · 只对 TensorRankTransportGF3.mm₃ 这一个定义；库里另有两个 3×3 矩阵乘法的定义，本件不涉及。
--   · 放在 Logic 下是因为它服务 F₂₇ 这一支；就内容说属于 Algebra/LinearAlgebra，挪动时要带上重验。
--
-- 成本读数（2026-12-16，依赖的接口文件已在 _build/ 里）：编译 2 秒（带写接口；探针不带写接口 4 秒）。
--   第一稿自己写了一条 sumFin-swap₃（9 个变量的环恒等式），与库里 TensorRankFlattenGF3 的同名引理重复，删掉后
--   探针的编译从 27 秒降到 4 秒。
--
-- 复用（先查后写）：sumFin / sumFin-cong / sumFin-zero（GF3LaplacianN）、sumFin-add（GF3RankNullity）、
--   sumFin-scale（TensorRankAlgebraGF3）、sumFin-split（GF3BlockSplit）、
--   sumFin-scale₃ / sumFin-distrʳ（TensorRankFlattenGF3）、TritSolver（RingTheory/TritStdlibRing）、⊗ 的环律（Base.Trit）。
-- 0 postulate / 0 hole / 0 REWRITE 规则。
module Sovereign.Logic.F27MulLin where

open import Data.Nat using (ℕ; zero; suc)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Sovereign.Base.Trit using (Trit; _⊕_; _⊗_; ⊗-assoc; ⊗-zeroˡ; ⊗-zeroʳ; ⊗-distribˡ-⊕)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver)
open TritSolver
  using (_:=_; _:+_; _:*_)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin; sumFin-cong; sumFin-zero)
open import Sovereign.Algebra.LinearAlgebra.GF3RankNullity using (sumFin-add)
open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (sumFin-scale)
open import Sovereign.Algebra.LinearAlgebra.GF3BlockSplit using (sumFin-split)
open import Sovereign.Algebra.LinearAlgebra.TensorRankFlattenGF3 using (sumFin-distrʳ; sumFin-scale₃; ⊗-rot)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 using (mm₃)

-- 逐位合同
mm₃-cong : ∀ A A′ B B′ p q → (∀ u v → A u v ≡ A′ u v) → (∀ u v → B u v ≡ B′ u v) →
           mm₃ A B p q ≡ mm₃ A′ B′ p q
mm₃-cong A A′ B B′ p q eA eB =
  sumFin-cong (λ j → trans (cong (λ t → t ⊗ B j q) (eA p j)) (cong (λ t → A′ p j ⊗ t) (eB j q)))

-- 数乘（第一个因子 / 第二个因子）
mm₃-scaleˡ : ∀ k A B p q → mm₃ (λ u v → k ⊗ A u v) B p q ≡ k ⊗ mm₃ A B p q
mm₃-scaleˡ k A B p q =
  trans (sumFin-cong (λ j → ⊗-assoc k (A p j) (B j q))) (sumFin-scale₃ k (λ j → A p j) (λ j → B j q))

mm₃-scaleʳ : ∀ k A B p q → mm₃ A (λ u v → k ⊗ B u v) p q ≡ k ⊗ mm₃ A B p q
mm₃-scaleʳ k A B p q =
  trans (sumFin-cong (λ j → TritSolver.solve 3 (λ α β γ → α :* (γ :* β) := γ :* (α :* β))
                                       refl (A p j) (B j q) k))
        (sumFin-scale k (λ j → A p j ⊗ B j q))

-- 加法（第一个因子 / 第二个因子）
mm₃-addˡ : ∀ A A′ B p q → mm₃ (λ u v → A u v ⊕ A′ u v) B p q ≡ (mm₃ A B p q) ⊕ (mm₃ A′ B p q)
mm₃-addˡ A A′ B p q = sumFin-distrʳ (λ j → A p j) (λ j → A′ p j) (λ j → B j q)

mm₃-addʳ : ∀ A B B′ p q → mm₃ A (λ u v → B u v ⊕ B′ u v) p q ≡ (mm₃ A B p q) ⊕ (mm₃ A B′ p q)
mm₃-addʳ A B B′ p q =
  trans (sumFin-cong (λ j → ⊗-distribˡ-⊕ (A p j) (B j q) (B′ j q)))
        (sumFin-add (λ j → A p j ⊗ B j q) (λ j → A p j ⊗ B′ j q))

-- 有限和（第一个因子 / 第二个因子）
mm₃-sumˡ : ∀ n (F : Fin n → Mat₃) B p q →
           mm₃ (λ u v → sumFin {n} (λ a → F a u v)) B p q ≡ sumFin {n} (λ a → mm₃ (F a) B p q)
mm₃-sumˡ zero F B p q = trans (sumFin-cong (λ j → ⊗-zeroˡ (B j q))) (sumFin-zero {3})
mm₃-sumˡ (suc n) F B p q =
  trans (mm₃-cong (λ u v → sumFin (λ a → F a u v))
                  (λ u v → F fzero u v ⊕ sumFin (λ a → F (fsuc a) u v)) B B p q
                  (λ u v → sumFin-split (λ a → F a u v)) (λ u v → refl))
        (trans (mm₃-addˡ (F fzero) (λ u v → sumFin (λ a → F (fsuc a) u v)) B p q)
               (cong (λ t → mm₃ (F fzero) B p q ⊕ t) (mm₃-sumˡ n (λ a → F (fsuc a)) B p q)))

mm₃-sumʳ : ∀ n A (G : Fin n → Mat₃) p q →
           mm₃ A (λ u v → sumFin {n} (λ b → G b u v)) p q ≡ sumFin {n} (λ b → mm₃ A (G b) p q)
mm₃-sumʳ zero A G p q = trans (sumFin-cong (λ j → ⊗-zeroʳ (A p j))) (sumFin-zero {3})
mm₃-sumʳ (suc n) A G p q =
  trans (mm₃-cong A A (λ u v → sumFin (λ b → G b u v))
                  (λ u v → G fzero u v ⊕ sumFin (λ b → G (fsuc b) u v)) p q
                  (λ u v → refl) (λ u v → sumFin-split (λ b → G b u v)))
        (trans (mm₃-addʳ A (G fzero) (λ u v → sumFin (λ b → G (fsuc b) u v)) p q)
               (cong (λ t → mm₃ A (G fzero) p q ⊕ t) (mm₃-sumʳ n A (λ b → G (fsuc b)) p q)))

-- ★ 双线性：两个因子都是「系数 ⊗ 基」的三项和
mm₃-lin : ∀ (A B : Fin 3 → Mat₃) (x y : Fin 3 → Trit) p q →
          mm₃ (λ u v → sumFin (λ a → (x a) ⊗ A a u v)) (λ u v → sumFin (λ b → (y b) ⊗ B b u v)) p q ≡
          sumFin (λ a → sumFin (λ b → ((x a) ⊗ (y b)) ⊗ mm₃ (A a) (B b) p q))
mm₃-lin A B x y p q =
  trans (mm₃-sumˡ 3 (λ a → λ u v → (x a) ⊗ A a u v) (λ u v → sumFin (λ b → (y b) ⊗ B b u v)) p q)
        (sumFin-cong step)
  where
  step : ∀ a → mm₃ (λ u v → (x a) ⊗ A a u v) (λ u v → sumFin (λ b → (y b) ⊗ B b u v)) p q ≡
                 sumFin (λ b → ((x a) ⊗ (y b)) ⊗ mm₃ (A a) (B b) p q)
  step a =
    trans (mm₃-scaleˡ (x a) (A a) (λ u v → sumFin (λ b → (y b) ⊗ B b u v)) p q)
    (trans (cong (λ t → (x a) ⊗ t) (mm₃-sumʳ 3 (A a) (λ b → λ u v → (y b) ⊗ B b u v) p q))
           (trans (sym (sumFin-scale (x a) (λ b → mm₃ (A a) (λ u v → (y b) ⊗ B b u v) p q)))
                  (sumFin-cong (λ b → trans (cong (λ t → (x a) ⊗ t) (mm₃-scaleʳ (y b) (A a) (B b) p q))
                                            (sym (⊗-assoc (x a) (y b) (mm₃ (A a) (B b) p q)))))))
