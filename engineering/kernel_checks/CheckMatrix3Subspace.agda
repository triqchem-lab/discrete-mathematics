{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckMatrix3Subspace —— M38 独立检查件（Matrix3SubspaceGF3）, exit=0 即通过。
--   ① 主签名逐字重述;
--   ② 全空间: M37 的 11 经由 ★ sub-le 重新得到, 10 项分解导出矛盾;
--   ③ cap-sub 的一个具体实例: V = span{I₃}（秩 3）, W = 无迹超平面。
--      取 n = 8（M39 的 ★★ SL-det≥9）得「至少 9 项的首因子落在无迹超平面之外」;
--      取 n = 2（M36 的 ★ SL-not-2）得弱版本「至少 3 项」。
--      这是 M36 直线容量（首因子落在一条**直线**里）的对偶: 这里数的是落在一个**超平面**里的项。
module CheckMatrix3Subspace where

open import Data.Nat using (ℕ; zero; suc; _≤_; _+_)
open import Data.Nat.Properties using (≤-refl; ≤-step; ≤-trans; <⇒≱)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (proj₁; proj₂; _,_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym; cong)
open import Relation.Nullary using (Dec)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; ⊕-identityʳ; ⊗-comm; ⊗-zeroˡ)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out; mm)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.TensorRankCapacityGF3 using (inSpan; yesCnt; LowerBound)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; I₃; det₃; det₃-ext)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (at₃; dot₃; ⊗-zero-cancel)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLower11GF3 using (FT)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3
open import Sovereign.Algebra.LinearAlgebra.Matrix3SliceRankGF3 using (SL-det≥9)
open RankLE using (ra)

--------------------------------------------------------------------------------
-- ① 主签名逐字重述
--------------------------------------------------------------------------------

chk-sub-le : ∀ (u n : ℕ) (B : Fin (suc u) → Mat₃) →
  (∀ c → (∀ i j → (par B c) i j ≡ T₀) → ∀ k → c k ≡ T₀) →
  (∀ c m → m ≤ n → NonZero (par B c) → SliceSum (par B c) m → ⊥) →
  LowerBound (TB B) (suc u + n)
chk-sub-le = sub-le

chk-cap-sub : ∀ (d u n : ℕ) (w : Fin d → Mat₃) (B : Fin (suc u) → Mat₃) →
  (∀ t k → dot₃ (w t) (B k) ≡ T₀) →
  (∀ c → (∀ i j → (par B c) i j ≡ T₀) → ∀ k → c k ≡ T₀) →
  (∀ c m → m ≤ n → NonZero (par B c) → SliceSum (par B c) m → ⊥) →
  ∀ {r} (P : Fin r → Set) (P? : ∀ t → Dec (P t)) (ρ : RankLE (Pos 3) (Pos 3) (Out 3) (mm 3) r) →
  (∀ t (p : P t) → inSpan (λ s → at₃ (w s)) (ra ρ t)) →
  (yesCnt P?) + (suc u + n) ≤ r
chk-cap-sub = cap-sub

--------------------------------------------------------------------------------
-- ② 全空间: 11 经由 sub-le 重新得到
--------------------------------------------------------------------------------

chk-full-le11′ : LowerBound FT 11
chk-full-le11′ = full-le11′

chk-full-no-10 : RankLE Mat₃ (Pos 3) (Out 3) FT 10 → ⊥
chk-full-no-10 ρ = <⇒≱ {x = 10} {y = 11} ≤-refl (full-le11′ 10 ρ)

--------------------------------------------------------------------------------
-- ③ 具体实例: V = span{I₃}, W = 无迹超平面
--------------------------------------------------------------------------------

-- 无迹超平面的八个生成元: 非对角的六个基矩阵, 以及 E₀₀ − E₁₁、E₀₀ − E₂₂
w : Fin 8 → Mat₃
w fzero = λ i j → (δc i fzero) ⊗ (δc j (fsuc fzero))
w (fsuc fzero) = λ i j → (δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))
w (fsuc (fsuc fzero)) = λ i j → (δc i (fsuc fzero)) ⊗ (δc j fzero)
w (fsuc (fsuc (fsuc fzero))) = λ i j → (δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))
w (fsuc (fsuc (fsuc (fsuc fzero)))) = λ i j → (δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)
w (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = λ i j → (δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))
w (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) =
  λ i j → ((δc i fzero) ⊗ (δc j fzero)) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))
w (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) =
  λ i j → ((δc i fzero) ⊗ (δc j fzero)) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero)))))

-- V = span{I₃}: 一个参数
B : Fin 1 → Mat₃
B _ = I₃

-- ⟨wₜ, I₃⟩ = wₜ 的迹 = 0（八条都是全字面量的计算）
orth : ∀ t k → dot₃ (w t) (B k) ≡ T₀
orth fzero _ = refl
orth (fsuc fzero) _ = refl
orth (fsuc (fsuc fzero)) _ = refl
orth (fsuc (fsuc (fsuc fzero))) _ = refl
orth (fsuc (fsuc (fsuc (fsuc fzero)))) _ = refl
orth (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) _ = refl
orth (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) _ = refl
orth (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) _ = refl

-- 参数化单射: c₀·I₃ 的 (0, 0) 元就是 c₀
piv : (I₃ fzero fzero) ≢ T₀
piv = λ ()

inj : ∀ (c : Fin 1 → Trit) → (∀ i j → (par B c) i j ≡ T₀) → ∀ k → c k ≡ T₀
inj c z fzero =
  ⊗-zero-cancel (I₃ fzero fzero) (c fzero) piv
    (trans (⊗-comm (I₃ fzero fzero) (c fzero))
           (trans (sym (⊕-identityʳ ((c fzero) ⊗ (I₃ fzero fzero)))) (z fzero fzero)))

-- 非零的 c₀·I₃: c₀ ≠ 0
scalar≢0 : ∀ (c : Fin 1 → Trit) → NonZero (par B c) → (c fzero) ≢ T₀
scalar≢0 c ((p , q) , e) e0 =
  e (trans (cong (λ v → (v ⊗ (I₃ p q)) ⊕ T₀) e0)
           (trans (cong (λ v → v ⊕ T₀) (⊗-zeroˡ (I₃ p q))) (⊕-identityʳ T₀)))

-- 单位阵的数量倍: 行列式 = c₀³ = c₀ ≠ 0（三种字面量各一条）
det-scalar-I : ∀ x → x ≢ T₀ → det₃ (λ i j → (x ⊗ (I₃ i j)) ⊕ T₀) ≢ T₀
det-scalar-I T₀ x≢0 = ⊥-elim (x≢0 refl)
det-scalar-I T₁ _ = λ ()
det-scalar-I T₂ _ = λ ()

det≠0 : ∀ (c : Fin 1 → Trit) → NonZero (par B c) → det₃ (par B c) ≢ T₀
det≠0 c nz e = det-scalar-I (c fzero) (scalar≢0 c nz) (trans (sym (det₃-ext {A = par B c} {B = λ i j → ((c fzero) ⊗ (I₃ i j)) ⊕ T₀} (λ i j → refl))) e)

-- n = 8: 可逆矩阵的切片至少 9 项（M39）
H₈ : ∀ c m → m ≤ 8 → NonZero (par B c) → SliceSum (par B c) m → ⊥
H₈ c m le nz s = <⇒≱ {x = 8} {y = 9} ≤-refl (≤-trans (SL-det≥9 s (det≠0 c nz)) le)

-- ★★ 至少 9 项的首因子落在无迹超平面之外
chk-traceless-9 : ∀ {r} (P : Fin r → Set) (P? : ∀ t → Dec (P t)) (ρ : RankLE (Pos 3) (Pos 3) (Out 3) (mm 3) r) →
  (∀ t (p : P t) → inSpan (λ s → at₃ (w s)) (ra ρ t)) →
  (yesCnt P?) + 9 ≤ r
chk-traceless-9 = cap-sub 8 0 8 w B orth inj H₈

-- 弱版本（只用 M36 的 ★ SL-not-2）: 至少 3 项
chk-traceless-3 : ∀ {r} (P : Fin r → Set) (P? : ∀ t → Dec (P t)) (ρ : RankLE (Pos 3) (Pos 3) (Out 3) (mm 3) r) →
  (∀ t (p : P t) → inSpan (λ s → at₃ (w s)) (ra ρ t)) →
  (yesCnt P?) + 3 ≤ r
chk-traceless-3 = cap₃ 8 0 w B orth inj
