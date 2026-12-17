{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.PlaneTransport27
-- M₃(F₃) 里全可逆平面在「可逆矩阵左乘」下的搬运。
--
-- 数学背景：设 X 可逆（det₃ X ≠ 0），U、V 线性无关。左乘 X 把线性组合 a·U + b·V 送到
--   a·(X·U) + b·(X·V)（本模块 mm₃-lin₂），所以它把平面 span{U, V} 搬到 span{X·U, X·V}，
--   逆映射是左乘 X⁻¹ = minv X（Mat3Ring.det≠0→inv 给出 X⁻¹·X = I）。
--   X·M 的行列式不为 0 当 M 的行列式不为 0 且 X 可逆（Mat3Ring.mm₃-det-closed）；
--   反过来由 X⁻¹·(X·M) = M 同理。于是「平面上只有零组合是奇异的」（PlaneCanon27.GoodPair）
--   在搬运下不变。
--
-- 本模块证明的定理（全部是逐点等式与结构证明，不枚举）：
--   mm₃-lin₂        X·(a·U + b·V) ≡ a·(X·U) + b·(X·V)
--   InPl-act        M ∈ span{U, V} ⇒ X·M ∈ span{X·U, X·V}
--   act-inv / act-invʳ    X⁻¹·(X·M) ≡ M、X·(X⁻¹·M) ≡ M（逆的两侧各一条）
--   SamePlane-act   两个平面相同 ⇒ 左乘 X 之后仍然相同
--   GoodPair-act / GoodPair-act⁻¹   全可逆在左乘下保持，两个方向都有
--   ★ through-X-ex ：全可逆平面 span{U, V} 里有可逆矩阵 X ⇒ 存在规范代表元 r，
--                 span{I, r} 全可逆，且 span{U, V} = span{X, X·r}
--   ★ through-X-uni：两个规范代表元 r、r′ 若给出同一个平面 span{X, X·r} = span{X, X·r′}，则 r ≡ r′
--   于是对可逆的 X，「规范代表元 ↔ 过 X 的全可逆平面」是单且满的对应。本件只证单与满，不计数。
--   [直觉·未验证：X = I₃ 时这两条就是 PlaneCanon27 的 plane-with-I / canon-uni（多一层 X·，
--    用 mm₃-identityˡ 去掉）；本件没有把这条推论写出来。]
--   [直觉·未验证：SamePlane-act 的前提 det₃ X ≢ T₀ 在数学上应当可以去掉——正向包含对任意线性映射都成立
--    （M = a·X·U + b·X·V = X·(a·U + b·V)），本件的证明经由「拉回再推回」，用到了逆；没有写不带前提的版本。]
--
-- 复用（不重写）：线性律取自 F27MulLin（mm₃-addʳ、mm₃-scaleʳ、mm₃-cong），
--   结合律 / 单位律 / 逆矩阵 / 行列式封闭取自 Mat3Ring，平面语言与过 I 的抽象存在性
--   （plane-with-I）取自 PlaneCanon27。

module Sovereign.Logic.PlaneTransport27 where

open import Data.Bool using (true)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym; cong; cong₂)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_)
open import Sovereign.Algebra.RingTheory.ExactSequence using (T₁≢T₀; T₂≢T₀)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; det₃; det₃-ext; I₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 using (mm₃)
open import Sovereign.Logic.F27MulLin using (mm₃-cong; mm₃-scaleʳ; mm₃-addʳ)
open import Sovereign.Logic.Mat3Ring
  using (mm₃-assoc; mm₃-identityˡ; mm₃-identityʳ; det≠0→inv; det-minv≠0; mm₃-det-closed; minv)
open import Sovereign.Logic.PlaneCanon27
  using (lin₂; InPl; InPl-eq; GoodPair; SamePlane; SamePlane-sym; SamePlane-trans; SamePlane→GoodPair;
         canonRepᵐ; canon-uni; plane-with-I)

------------------------------------------------------------------------
-- §1 左乘对第二个因子是线性的
------------------------------------------------------------------------

-- X·(a·U + b·V) = a·(X·U) + b·(X·V)
mm₃-lin₂ : ∀ X a b U V p q → mm₃ X (lin₂ a b U V) p q ≡ lin₂ a b (mm₃ X U) (mm₃ X V) p q
mm₃-lin₂ X a b U V p q =
  trans (mm₃-addʳ X (λ u v → a ⊗ (U u v)) (λ u v → b ⊗ (V u v)) p q)
       (cong₂ _⊕_ (mm₃-scaleʳ a X U p q) (mm₃-scaleʳ b X V p q))

-- 生成元逐点替换
lin₂-gen-eq : ∀ a b U V U′ V′ → (∀ p q → U p q ≡ U′ p q) → (∀ p q → V p q ≡ V′ p q) →
              ∀ p q → lin₂ a b U V p q ≡ lin₂ a b U′ V′ p q
lin₂-gen-eq a b U V U′ V′ hU hV p q =
  cong₂ _⊕_ (cong (λ z → a ⊗ z) (hU p q)) (cong (λ z → b ⊗ z) (hV p q))

-- 成员关系随生成元的逐点替换
InPl-gen-eq : ∀ U V U′ V′ M → (∀ p q → U p q ≡ U′ p q) → (∀ p q → V p q ≡ V′ p q) →
              InPl U V M → InPl U′ V′ M
InPl-gen-eq U V U′ V′ M hU hV ((a , b) , e) =
  (a , b) , (λ p q → trans (sym (lin₂-gen-eq a b U V U′ V′ hU hV p q)) (e p q))

-- 两个生成元都可以逐点替换
SamePlane-gen-eq₂ : ∀ U V U′ V′ → (∀ p q → U p q ≡ U′ p q) → (∀ p q → V p q ≡ V′ p q) →
                    SamePlane U V U′ V′
SamePlane-gen-eq₂ U V U′ V′ hU hV =
  (λ M m → InPl-gen-eq U V U′ V′ M hU hV m) ,
  (λ M m → InPl-gen-eq U′ V′ U V M (λ p q → sym (hU p q)) (λ p q → sym (hV p q)) m)

GoodPair-gen-eq : ∀ U V U′ V′ → (∀ p q → U p q ≡ U′ p q) → (∀ p q → V p q ≡ V′ p q) →
                   GoodPair U V → GoodPair U′ V′
GoodPair-gen-eq U V U′ V′ hU hV =
  SamePlane→GoodPair U V U′ V′ (SamePlane-gen-eq₂ U V U′ V′ hU hV)

------------------------------------------------------------------------
-- §2 成员关系的搬运与逆
------------------------------------------------------------------------

-- M ∈ span{U, V} ⇒ X·M ∈ span{X·U, X·V}
InPl-act : ∀ X U V M → InPl U V M → InPl (mm₃ X U) (mm₃ X V) (mm₃ X M)
InPl-act X U V M ((a , b) , e) =
  (a , b) , (λ p q → trans (sym (mm₃-lin₂ X a b U V p q))
                         (mm₃-cong X X (lin₂ a b U V) M p q (λ u v → refl) e))

-- X⁻¹·(X·M) = M
act-inv : ∀ X M → det₃ X ≢ T₀ → ∀ p q → mm₃ (minv X) (mm₃ X M) p q ≡ M p q
act-inv X M ne p q =
  trans (sym (mm₃-assoc (minv X) X M p q))
       (trans (mm₃-cong (mm₃ (minv X) X) I₃ M M p q (proj₂ (det≠0→inv X ne)) (λ u v → refl))
             (mm₃-identityˡ M p q))

-- X·(X⁻¹·M) = M（另一侧；上面那条是 X⁻¹·(X·M) = M）
act-invʳ : ∀ X M → det₃ X ≢ T₀ → ∀ p q → mm₃ X (mm₃ (minv X) M) p q ≡ M p q
act-invʳ X M ne p q =
  trans (sym (mm₃-assoc X (minv X) M p q))
       (trans (mm₃-cong (mm₃ X (minv X)) I₃ M M p q (proj₁ (det≠0→inv X ne)) (λ u v → refl))
             (mm₃-identityˡ M p q))

-- 把左乘之后的成员拉回原平面
InPl-pull : ∀ X U V M → det₃ X ≢ T₀ → InPl (mm₃ X U) (mm₃ X V) M → InPl U V (mm₃ (minv X) M)
InPl-pull X U V M ne m =
  InPl-gen-eq (mm₃ (minv X) (mm₃ X U)) (mm₃ (minv X) (mm₃ X V)) U V (mm₃ (minv X) M)
              (act-inv X U ne) (act-inv X V ne)
              (InPl-act (minv X) (mm₃ X U) (mm₃ X V) M m)

-- 再推回去
InPl-push : ∀ X U V M → det₃ X ≢ T₀ → InPl U V (mm₃ (minv X) M) → InPl (mm₃ X U) (mm₃ X V) M
InPl-push X U V M ne m =
  InPl-eq (mm₃ X U) (mm₃ X V) (mm₃ X (mm₃ (minv X) M)) M (act-invʳ X M ne)
          (InPl-act X U V (mm₃ (minv X) M) m)

------------------------------------------------------------------------
-- §3 同平面与全可逆的搬运
------------------------------------------------------------------------

-- ★ 两个平面相同 ⇒ 左乘可逆矩阵之后仍然相同
SamePlane-act : ∀ X U V U′ V′ → det₃ X ≢ T₀ → SamePlane U V U′ V′ →
                SamePlane (mm₃ X U) (mm₃ X V) (mm₃ X U′) (mm₃ X V′)
SamePlane-act X U V U′ V′ ne (f , bwd) =
  (λ M m → InPl-push X U′ V′ M ne (f (mm₃ (minv X) M) (InPl-pull X U V M ne m))) ,
  (λ M m → InPl-push X U V M ne (bwd (mm₃ (minv X) M) (InPl-pull X U′ V′ M ne m)))

-- 左乘之后的平面就是原来的平面（生成元写成 X·(X⁻¹·U)、X·(X⁻¹·V)）
SamePlane-self : ∀ X U V → det₃ X ≢ T₀ →
                 SamePlane U V (mm₃ X (mm₃ (minv X) U)) (mm₃ X (mm₃ (minv X) V))
SamePlane-self X U V ne =
  SamePlane-gen-eq₂ U V (mm₃ X (mm₃ (minv X) U)) (mm₃ X (mm₃ (minv X) V))
                     (λ p q → sym (act-invʳ X U ne p q)) (λ p q → sym (act-invʳ X V ne p q))

-- 「不等于 0」的否定推出「等于 0」
≢→≡T₀ : ∀ d → (d ≢ T₀ → ⊥) → d ≡ T₀
≢→≡T₀ T₀ h = refl
≢→≡T₀ T₁ h = ⊥-elim (h T₁≢T₀)
≢→≡T₀ T₂ h = ⊥-elim (h T₂≢T₀)

-- ★ 全可逆 ⇒ 左乘可逆矩阵之后全可逆
GoodPair-act : ∀ X U V → det₃ X ≢ T₀ → GoodPair U V → GoodPair (mm₃ X U) (mm₃ X V)
GoodPair-act X U V ne g a b d0 = g a b zero
  where
  -- 反证：若 a·U + b·V 可逆，则 X·(a·U + b·V) = a·(X·U) + b·(X·V) 可逆，与 d0 矛盾
  zero : det₃ (lin₂ a b U V) ≡ T₀
  zero =
    ≢→≡T₀ (det₃ (lin₂ a b U V))
      (λ neM → mm₃-det-closed X (lin₂ a b U V) ne neM
                 (trans (det₃-ext (mm₃-lin₂ X a b U V)) d0))

-- ★ 逆方向：左乘之后全可逆 ⇒ 原来全可逆
GoodPair-act⁻¹ : ∀ X U V → det₃ X ≢ T₀ → GoodPair (mm₃ X U) (mm₃ X V) → GoodPair U V
GoodPair-act⁻¹ X U V ne g =
  GoodPair-gen-eq (mm₃ (minv X) (mm₃ X U)) (mm₃ (minv X) (mm₃ X V)) U V
                  (act-inv X U ne) (act-inv X V ne)
                  (GoodPair-act (minv X) (mm₃ X U) (mm₃ X V) (det-minv≠0 X ne) g)

------------------------------------------------------------------------
-- §4 规范代表元在左乘下的单射
------------------------------------------------------------------------

-- ★ 单射：X 可逆，r、r′ 是规范代表元；若 span{X·I, X·r} 与 span{X·I, X·r′} 是同一个平面，
--   则 r ≡ r′（左乘 X⁻¹ 把两个平面都拉回过 I 的平面，再用 PlaneCanon27.canon-uni）
through-X-uni : ∀ r r′ X → det₃ X ≢ T₀ → canonRepᵐ r ≡ true → canonRepᵐ r′ ≡ true →
                SamePlane (mm₃ X I₃) (mm₃ X r) (mm₃ X I₃) (mm₃ X r′) → ∀ p q → r p q ≡ r′ p q
through-X-uni r r′ X ne cr cr′ sp =
  canon-uni r r′ cr cr′
    (SamePlane-trans I₃ r (mm₃ (minv X) (mm₃ X I₃)) (mm₃ (minv X) (mm₃ X r′)) I₃ r′
       (SamePlane-trans I₃ r (mm₃ (minv X) (mm₃ X I₃)) (mm₃ (minv X) (mm₃ X r))
          (mm₃ (minv X) (mm₃ X I₃)) (mm₃ (minv X) (mm₃ X r′))
          (SamePlane-sym (mm₃ (minv X) (mm₃ X I₃)) (mm₃ (minv X) (mm₃ X r)) I₃ r
             (SamePlane-gen-eq₂ (mm₃ (minv X) (mm₃ X I₃)) (mm₃ (minv X) (mm₃ X r)) I₃ r
                (act-inv X I₃ ne) (act-inv X r ne)))
          (SamePlane-act (minv X) (mm₃ X I₃) (mm₃ X r) (mm₃ X I₃) (mm₃ X r′) (det-minv≠0 X ne) sp))
       (SamePlane-gen-eq₂ (mm₃ (minv X) (mm₃ X I₃)) (mm₃ (minv X) (mm₃ X r′)) I₃ r′
          (act-inv X I₃ ne) (act-inv X r′ ne)))

------------------------------------------------------------------------
-- §5 过可逆矩阵 X 的全可逆平面 = X·span{I, r}
------------------------------------------------------------------------

-- ★ 存在性：全可逆平面 span{U, V} 里有可逆矩阵 X ⇒ 存在规范代表元 r，
--   span{U, V} = span{X, X·r}。
--   做法：左乘 X⁻¹ 把平面拉回 span{X⁻¹·U, X⁻¹·V}，它全可逆（GoodPair-act⁻¹）且含 X⁻¹·X = I，
--   用 PlaneCanon27.plane-with-I 写成 span{I, r}；再左乘 X 推回去。
through-X-ex : ∀ U V X → GoodPair U V → det₃ X ≢ T₀ → InPl U V X →
               Σ Mat₃ (λ r → canonRepᵐ r ≡ true × GoodPair I₃ r × SamePlane U V X (mm₃ X r))
through-X-ex U V X g ne mX = r , (cr , gr , out)
  where
  -- 拉回后的平面全可逆（左乘 X⁻¹ 保持全可逆）
  g′ : GoodPair (mm₃ (minv X) U) (mm₃ (minv X) V)
  g′ = GoodPair-act (minv X) U V (det-minv≠0 X ne) g

  -- 拉回后的平面里有 I（X⁻¹·X = I）
  m′ : InPl (mm₃ (minv X) U) (mm₃ (minv X) V) I₃
  m′ = InPl-eq (mm₃ (minv X) U) (mm₃ (minv X) V) (mm₃ (minv X) X) I₃
                (proj₂ (det≠0→inv X ne)) (InPl-act (minv X) U V X mX)

  ex = plane-with-I (mm₃ (minv X) U) (mm₃ (minv X) V) g′ m′

  r = proj₁ ex
  cr = proj₁ (proj₂ ex)
  gr = proj₁ (proj₂ (proj₂ ex))

  -- span{X·I, X·r} = span{X·(X⁻¹·U), X·(X⁻¹·V)}
  pushed : SamePlane (mm₃ X I₃) (mm₃ X r) (mm₃ X (mm₃ (minv X) U)) (mm₃ X (mm₃ (minv X) V))
  pushed = SamePlane-act X I₃ r (mm₃ (minv X) U) (mm₃ (minv X) V) ne
             (SamePlane-sym (mm₃ (minv X) U) (mm₃ (minv X) V) I₃ r (proj₂ (proj₂ (proj₂ ex))))

  -- 再换成 span{U, V}
  withU : SamePlane (mm₃ X I₃) (mm₃ X r) U V
  withU =
    SamePlane-trans (mm₃ X I₃) (mm₃ X r) (mm₃ X (mm₃ (minv X) U)) (mm₃ X (mm₃ (minv X) V)) U V
      pushed
      (SamePlane-sym U V (mm₃ X (mm₃ (minv X) U)) (mm₃ X (mm₃ (minv X) V)) (SamePlane-self X U V ne))

  out : SamePlane U V X (mm₃ X r)
  out =
    SamePlane-trans U V (mm₃ X I₃) (mm₃ X r) X (mm₃ X r)
      (SamePlane-sym (mm₃ X I₃) (mm₃ X r) U V withU)
      (SamePlane-gen-eq₂ (mm₃ X I₃) (mm₃ X r) X (mm₃ X r) (mm₃-identityʳ X) (λ p q → refl))
