{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.PlaneSameOrbit27
-- 同轨道引理：同一份 F₂₇ 里的两个过 I 的好平面，在左乘 GL₃(F₃) 下属于同一个轨道。
--
-- 数学背景：R 是一份 F₂₇ 的代表元（无 F₃ 特征值），R³ = c₀·I + c₁·R + c₂·R²。
--   N = x·I + y·R + z·R² 是这一份里的元素；N 无特征值时 span{I, N} 是过 I 的好平面。
--   要找可逆的 Z 使 Z·span{I, R} = span{I, N}，分三种情形：
--   · x 不影响平面：span{I, N} = span{I, N₀}，N₀ = y·R + z·R²（剪切）；
--   · z ≠ 0：Z = x′·I + z·N₀，x′ = y² + y·z·c₂ − z²·c₁。PlaneOrbits27.ZR-eq 给出 Z·R = a·I + b·N₀
--     （a = z²·c₀，b = y + z·c₂），所以 Z、Z·R 都落在 span{I, N₀} 里；反过来 (I , N₀) 在基 (Z , Z·R)
--     下的坐标是显式的：α = (s·b − t·a)·d、β = (t·x′ − s·z)·d，d = x′·b − z·a（d ≠ 0 时 d² = 1）；
--   · z = 0（此时 y ≠ 0）：span{I, N₀} = span{I, R}，取 Z = I。
--   Z 可逆：它是好平面 span{I, N₀} 里的非零元。d ≠ 0 靠反证：d = 0 ⇒ Z·R = (b·z)·Z ⇒ R 是纯量 ⇒ N₀ 是纯量、
--   有特征值，与前提矛盾。
--
-- 本模块证明的定理：
--   ★ noEig-diag          对角线整体平移不改变 noEig（λ ↦ λ − s 在 F₃ 上是置换）
--   ★ no-eigᵐ-shear       加上 x·I 不改变 noEig
--   ★ no-eigᵐ→GoodPair    无特征值的 N：span{I, N} 全可逆（库里 noEig→GoodPair 只对 (0,0) 位为 T₀ 的矩阵说，
--                         经 PlaneCanon27.shrink 与上一条接上）
--   ★ d≠0                 x′·b − z·a ≠ 0
--   ★★ same-orbit-gen     一般形式（R、R² 任意，带三次方程与「纯量都有特征值」两条前提）
--   ★★ same-orbit         表上的一份：N 无特征值 ⇒ 存在可逆的 Z，SamePlane Z (Z·R) I N
--
-- 诚实边界：本模块只管「同一份里」。「任意好平面都写成 Y·span{I, N} 且 N 落在表里某一份」是满射那一步的事，
--   不在本模块 [未验证·路线推测]（核对动作：PlaneTransport27.through-X-ex 给出规范代表元 r，
--   F27Reps.copies-classify 把 r 归到某一份，再把 r 写成该份的参数——最后这一步库里还没有现成引理）。
--   恒等式先在 GF(3) 上全枚举核对：engineering/kernel_checks/probe-27-bridge/same_orbit_precheck.py（K1–K7）。
--
-- 复用（不重写）：PlaneOrbits27 的 ZR-eq / x′-of / a-of / b-of / mm₃-scalarʳ / cube-c₀₁₂、
--   PlaneCanon27 的 shrink / noEig→GoodPair / SamePlane-U+ / InPl-comb、PlaneTransport27 的 GoodPair-gen-eq /
--   SamePlane-gen-eq₂ / act-inv、Mat3Ring 的 det≠0→inv、F27Reps 的 no-eigᵐ-cong / cong₉′ / reps-scalar-eigᵖ / tb-eq。

module Sovereign.Logic.PlaneSameOrbit27 where

open import Data.Bool using (Bool; true; false; not; _∧_)
open import Data.Bool.Properties using (∧-assoc; ∧-comm)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym; cong; cong₂; subst)
open import Sovereign.Base.Trit
  using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; ⊕-comm; ⊕-identityʳ; ⊕-inverse; ⊗-zeroʳ; ⊗-identityˡ; ⊗-identityʳ; ⊗-assoc; negate)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver)
open import Sovereign.Algebra.RingTheory.ExactSequence using (T₁≢T₀)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; det₃; I₃; det₃-ext; det₃-I₃)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc-self; δc-neq)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 using (mm₃)
open import Sovereign.Logic.F27Copies using (span-par; no-eigᵐ)
open import Sovereign.Logic.F27Reps
  using (repOf; repOf²; reps-sqᵖ; tb; tb-eq; reps-scalar-eigᵖ; no-eigᵐ-cong; cong₉′)
open import Sovereign.Logic.F27Span using (mat≡ᵇ-true)
open import Sovereign.Logic.F27MulLin using (mm₃-cong; mm₃-scaleʳ)
open import Sovereign.Logic.Mat3Ring using (mm₃-identityˡ; det≠0→inv; minv)
open import Sovereign.Logic.OrbitCount27 using (noEig; nzB; mk)
open import Sovereign.Logic.PlaneCanon27
  using (lin₂; InPl; InPl-lin; InPl-eq; InPl-comb; GoodPair; SamePlane; SamePlane-sym; SamePlane-trans;
         SamePlane-scale; SamePlane-U+; SamePlane→GoodPair; shrink; shrink-00; shrink-split; noEig→GoodPair)
open import Sovereign.Logic.PlaneOrbits27
  using (x′-of; a-of; b-of; ZR-eq; trip-η; cube-c₀; cube-c₁; cube-c₂; mm₃-scalarʳ)
open import Sovereign.Logic.PlaneTransport27 using (SamePlane-gen-eq₂; GoodPair-gen-eq; act-inv)
open TritSolver
  using (_:=_; _:+_; _:*_; :-_)
  renaming (con to conₜ)

--------------------------------------------------------------------------------
-- §0 lin₂ 的第二个系数是 T₁ 时逐位展开
--   （T₁ ⊗ v 对中性项 v 不归约——_⊗_ 的匹配树要先看第二个参数——所以不能靠定义，显式用 ⊗-identityˡ）
--------------------------------------------------------------------------------

lin₂-T₁ : ∀ a U V p q → lin₂ a T₁ U V p q ≡ (a ⊗ (U p q)) ⊕ (V p q)
lin₂-T₁ a U V p q = cong (λ w → (a ⊗ (U p q)) ⊕ w) (⊗-identityˡ (V p q))

--------------------------------------------------------------------------------
-- §1 noEig 的两条不变性（对角线整体平移、加上 x·I）
--------------------------------------------------------------------------------

-- 合取的轮换：(x ∧ y) ∧ z ≡ (y ∧ z) ∧ x
∧-rot : ∀ x y z → (x ∧ y) ∧ z ≡ (y ∧ z) ∧ x
∧-rot x y z = trans (∧-assoc x y z) (∧-comm x (y ∧ z))

-- 对角线上的元平移两次
shift-1-2 : ∀ a → (a ⊕ T₁) ⊕ T₂ ≡ a
shift-1-2 a = TritSolver.solve 1 (λ α → (α :+ conₜ T₁) :+ conₜ T₂ := α) refl a

shift-1-1 : ∀ a → (a ⊕ T₁) ⊕ T₁ ≡ a ⊕ T₂
shift-1-1 a = TritSolver.solve 1 (λ α → (α :+ conₜ T₁) :+ conₜ T₁ := α :+ conₜ T₂) refl a

shift-2-2 : ∀ a → (a ⊕ T₂) ⊕ T₂ ≡ a ⊕ T₁
shift-2-2 a = TritSolver.solve 1 (λ α → (α :+ conₜ T₂) :+ conₜ T₂ := α :+ conₜ T₁) refl a

shift-2-1 : ∀ a → (a ⊕ T₂) ⊕ T₁ ≡ a
shift-2-1 a = TritSolver.solve 1 (λ α → (α :+ conₜ T₂) :+ conₜ T₁ := α) refl a

-- 换对角线上的三个元（det₃-ext 的 mk 版本）
det₃-diag : ∀ a b c d e f g h i a′ e′ i′ → a′ ≡ a → e′ ≡ e → i′ ≡ i →
            det₃ (mk a′ b c d e′ f g h i′) ≡ det₃ (mk a b c d e f g h i)
det₃-diag a b c d e f g h i a′ e′ i′ ha he hi = det₃-ext eq
  where
  eq : ∀ p q → mk a′ b c d e′ f g h i′ p q ≡ mk a b c d e f g h i p q
  eq fzero fzero = ha
  eq fzero (fsuc fzero) = refl
  eq fzero (fsuc (fsuc fzero)) = refl
  eq (fsuc fzero) fzero = refl
  eq (fsuc fzero) (fsuc fzero) = he
  eq (fsuc fzero) (fsuc (fsuc fzero)) = refl
  eq (fsuc (fsuc fzero)) fzero = refl
  eq (fsuc (fsuc fzero)) (fsuc fzero) = refl
  eq (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = hi

-- noEig 只看 9 个元：换对角线上的三个，其余六个当显式参数
--   （隐式参数必须全部显式给出：noEig 不做模式匹配、参数齐了就展开成行列式多项式，
--    refl 留下的元变量一进去，内核就转去逐项比较多项式，解不出来）
noEig-cong-diag : ∀ a b c d e f g h i a′ e′ i′ → a′ ≡ a → e′ ≡ e → i′ ≡ i →
                  noEig a′ b c d e′ f g h i′ ≡ noEig a b c d e f g h i
noEig-cong-diag a b c d e f g h i a′ e′ i′ ha he hi =
  cong₉′ noEig {p₁ = a′} {q₁ = a} {p₂ = b} {q₂ = b} {p₃ = c} {q₃ = c} {p₄ = d} {q₄ = d}
                {p₅ = e′} {q₅ = e} {p₆ = f} {q₆ = f} {p₇ = g} {q₇ = g} {p₈ = h} {q₈ = h}
                {p₉ = i′} {q₉ = i} ha refl refl refl he refl refl refl hi

-- ★ 对角线整体平移 s：noEig 不变
--   noEig = (M − I ≠ 0) ∧ (M − 2·I ≠ 0) ∧ (M ≠ 0)；M + s·I 的三项是 M 的三项的置换（s ≠ 0 时）
noEig-diag : ∀ a b c d e f g h i s →
             noEig a b c d e f g h i ≡ noEig (a ⊕ s) b c d (e ⊕ s) f g h (i ⊕ s)
noEig-diag a b c d e f g h i T₀ =
  sym (noEig-cong-diag a b c d e f g h i (a ⊕ T₀) (e ⊕ T₀) (i ⊕ T₀)
         (⊕-identityʳ a) (⊕-identityʳ e) (⊕-identityʳ i))
noEig-diag a b c d e f g h i T₁ =
  trans (sym (∧-rot A B C)) (cong₂ (λ u v → (u ∧ v) ∧ C) (sym eB) (sym eC))
  where
  A = nzB (det₃ (mk a b c d e f g h i))
  B = nzB (det₃ (mk (a ⊕ T₂) b c d (e ⊕ T₂) f g h (i ⊕ T₂)))
  C = nzB (det₃ (mk (a ⊕ T₁) b c d (e ⊕ T₁) f g h (i ⊕ T₁)))

  -- (M + I) − I = M
  eB : nzB (det₃ (mk ((a ⊕ T₁) ⊕ T₂) b c d ((e ⊕ T₁) ⊕ T₂) f g h ((i ⊕ T₁) ⊕ T₂))) ≡ A
  eB = cong nzB (det₃-diag a b c d e f g h i _ _ _ (shift-1-2 a) (shift-1-2 e) (shift-1-2 i))

  -- (M + I) − 2·I = M − I
  eC : nzB (det₃ (mk ((a ⊕ T₁) ⊕ T₁) b c d ((e ⊕ T₁) ⊕ T₁) f g h ((i ⊕ T₁) ⊕ T₁))) ≡ B
  eC = cong nzB
         (det₃-diag (a ⊕ T₂) b c d (e ⊕ T₂) f g h (i ⊕ T₂) _ _ _ (shift-1-1 a) (shift-1-1 e) (shift-1-1 i))
noEig-diag a b c d e f g h i T₂ =
  trans (∧-rot B C A) (cong₂ (λ u v → (u ∧ v) ∧ B) (sym eB) (sym eC))
  where
  A = nzB (det₃ (mk a b c d e f g h i))
  B = nzB (det₃ (mk (a ⊕ T₂) b c d (e ⊕ T₂) f g h (i ⊕ T₂)))
  C = nzB (det₃ (mk (a ⊕ T₁) b c d (e ⊕ T₁) f g h (i ⊕ T₁)))

  -- (M + 2·I) − I = M − 2·I
  eB : nzB (det₃ (mk ((a ⊕ T₂) ⊕ T₂) b c d ((e ⊕ T₂) ⊕ T₂) f g h ((i ⊕ T₂) ⊕ T₂))) ≡ C
  eB = cong nzB
         (det₃-diag (a ⊕ T₁) b c d (e ⊕ T₁) f g h (i ⊕ T₁) _ _ _ (shift-2-2 a) (shift-2-2 e) (shift-2-2 i))

  -- (M + 2·I) − 2·I = M
  eC : nzB (det₃ (mk ((a ⊕ T₂) ⊕ T₁) b c d ((e ⊕ T₂) ⊕ T₁) f g h ((i ⊕ T₂) ⊕ T₁))) ≡ A
  eC = cong nzB (det₃-diag a b c d e f g h i _ _ _ (shift-2-1 a) (shift-2-1 e) (shift-2-1 i))

-- ★ 加上 x·I 不改变 noEig（矩阵写法）
no-eigᵐ-shear : ∀ N x → no-eigᵐ (λ φ ψ → (x ⊗ (I₃ φ ψ)) ⊕ (N φ ψ)) ≡ no-eigᵐ N
no-eigᵐ-shear N x =
  trans (cong₉′ noEig (diag fzero) (off fzero (fsuc fzero) (λ ())) (off fzero (fsuc (fsuc fzero)) (λ ()))
                      (off (fsuc fzero) fzero (λ ())) (diag (fsuc fzero)) (off (fsuc fzero) (fsuc (fsuc fzero)) (λ ()))
                      (off (fsuc (fsuc fzero)) fzero (λ ())) (off (fsuc (fsuc fzero)) (fsuc fzero) (λ ()))
                      (diag (fsuc (fsuc fzero))))
        (sym (noEig-diag (N fzero fzero) (N fzero (fsuc fzero)) (N fzero (fsuc (fsuc fzero)))
                         (N (fsuc fzero) fzero) (N (fsuc fzero) (fsuc fzero)) (N (fsuc fzero) (fsuc (fsuc fzero)))
                         (N (fsuc (fsuc fzero)) fzero) (N (fsuc (fsuc fzero)) (fsuc fzero))
                         (N (fsuc (fsuc fzero)) (fsuc (fsuc fzero))) x))
  where
  -- 对角位：x·1 + n = n + x（I₃ = δc 是用 with 定义的，变元位置上要显式用 δc-self）
  diag : (p : Fin 3) → (x ⊗ (I₃ p p)) ⊕ (N p p) ≡ (N p p) ⊕ x
  diag p = trans (cong (λ w → (x ⊗ w) ⊕ (N p p)) (δc-self p))
                 (trans (cong (λ w → w ⊕ (N p p)) (⊗-identityʳ x)) (⊕-comm x (N p p)))

  -- 非对角位：x·0 + n = n（δc-neq 给出 I₃ p q ≡ T₀；变量 x ⊗ T₀ 不归约，要用 ⊗-zeroʳ）
  off : (p q : Fin 3) → p ≢ q → (x ⊗ (I₃ p q)) ⊕ (N p q) ≡ N p q
  off p q ne = trans (cong (λ w → (x ⊗ w) ⊕ (N p q)) (δc-neq p q ne))
                     (cong (λ w → w ⊕ (N p q)) (⊗-zeroʳ x))

--------------------------------------------------------------------------------
-- §2 无特征值 ⇒ span{I, N} 全可逆
--------------------------------------------------------------------------------

-- ★ 无特征值的 N：过 I 的平面 span{I, N} 全可逆
--   库里 noEig→GoodPair 只对 (0,0) 位为 T₀ 的矩阵说；shrink N = N − N₀₀·I 的 (0,0) 位是 T₀，
--   noEig 在对角线整体平移下不变（noEig-diag），span{I, shrink N} = span{I, N}（SamePlane-U+ 与 shrink-split）
no-eigᵐ→GoodPair : ∀ N → no-eigᵐ N ≡ true → GoodPair I₃ N
no-eigᵐ→GoodPair N h = SamePlane→GoodPair I₃ (shrink N) I₃ N same g₀
  where
  a = N fzero fzero
  n₀₁ = N fzero (fsuc fzero)
  n₀₂ = N fzero (fsuc (fsuc fzero))
  n₁₀ = N (fsuc fzero) fzero
  n₁₁ = N (fsuc fzero) (fsuc fzero)
  n₁₂ = N (fsuc fzero) (fsuc (fsuc fzero))
  n₂₀ = N (fsuc (fsuc fzero)) fzero
  n₂₁ = N (fsuc (fsuc fzero)) (fsuc fzero)
  n₂₂ = N (fsuc (fsuc fzero)) (fsuc (fsuc fzero))
  q = shrink N fzero (fsuc fzero)
  r = shrink N fzero (fsuc (fsuc fzero))
  s = shrink N (fsuc fzero) fzero
  t = shrink N (fsuc fzero) (fsuc fzero)
  u = shrink N (fsuc fzero) (fsuc (fsuc fzero))
  v = shrink N (fsuc (fsuc fzero)) fzero
  w = shrink N (fsuc (fsuc fzero)) (fsuc fzero)
  x = shrink N (fsuc (fsuc fzero)) (fsuc (fsuc fzero))

  -- 对角线上的三个元：Nᵢᵢ − N₀₀ 就是 shrink N 的对角元（非对角位上两者定义相同）
  d₀₀ : a ⊕ negate a ≡ shrink N fzero fzero
  d₀₀ = trans (⊕-inverse a) (sym (shrink-00 N))

  d₁₁ : N (fsuc fzero) (fsuc fzero) ⊕ negate a ≡ t
  --   （字面量位置上 I₃ p p 按定义就归约成 T₁，不必用 δc-self——在字面量上用它反而会留下
  --     Fin 字面量的隐式下标那个元变量解不出来）
  d₁₁ = trans (TritSolver.solve 2 (λ α ε → (ε :+ (:- α)) := ((:- α) :* conₜ T₁) :+ (conₜ T₁ :* ε))
                          refl a (N (fsuc fzero) (fsuc fzero)))
              refl

  d₂₂ : N (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) ⊕ negate a ≡ x
  d₂₂ = trans (TritSolver.solve 2 (λ α ε → (ε :+ (:- α)) := ((:- α) :* conₜ T₁) :+ (conₜ T₁ :* ε))
                          refl a (N (fsuc (fsuc fzero)) (fsuc (fsuc fzero))))
              refl

  -- 非对角位：shrink N 的元就是 N 的元（变量 ⊗ T₀ 不归约，要用 ⊗-zeroʳ）
  off : (p q : Fin 3) → p ≢ q → shrink N p q ≡ N p q
  off p q ne =
    trans (cong (λ w → ((negate (N fzero fzero)) ⊗ w) ⊕ (T₁ ⊗ (N p q))) (δc-neq p q ne))
          (trans (cong (λ w → w ⊕ (T₁ ⊗ (N p q))) (⊗-zeroʳ (negate (N fzero fzero))))
                (cong (λ w → T₀ ⊕ w) (⊗-identityˡ (N p q))))

  -- noEig T₀ q r s t u v w x ≡ true：先把 (0,0) 位换成 shrink N 的，再换成 Nᵢᵢ − a，再用 noEig-diag 回到 N
  -- 三步都写成带类型标注的命名步骤
  hs₁ : noEig T₀ q r s t u v w x ≡ noEig (shrink N fzero fzero) q r s t u v w x
  hs₁ = noEig-cong-diag (shrink N fzero fzero) q r s t u v w x T₀ t x (sym (shrink-00 N)) refl refl

  hs₂ : noEig (shrink N fzero fzero) q r s t u v w x ≡ noEig (a ⊕ negate a) n₀₁ n₀₂ n₁₀ (n₁₁ ⊕ negate a) n₁₂ n₂₀ n₂₁ (n₂₂ ⊕ negate a)
  -- （九条等式都有确切类型，不产生元变量，可以直接用 cong₉′）
  hs₂ = cong₉′ noEig (sym d₀₀) (off fzero (fsuc fzero) (λ ())) (off fzero (fsuc (fsuc fzero)) (λ ()))
                     (off (fsuc fzero) fzero (λ ())) (sym d₁₁) (off (fsuc fzero) (fsuc (fsuc fzero)) (λ ()))
                     (off (fsuc (fsuc fzero)) fzero (λ ())) (off (fsuc (fsuc fzero)) (fsuc fzero) (λ ()))
                     (sym d₂₂)

  hs : noEig T₀ q r s t u v w x ≡ true
  hs = trans hs₁ (trans hs₂ (trans (sym (noEig-diag a n₀₁ n₀₂ n₁₀ n₁₁ n₁₂ n₂₀ n₂₁ n₂₂ (negate a))) h))

  -- mk T₀ q r s t u v w x 与 shrink N 逐位相同
  hV : ∀ φ ψ → mk T₀ q r s t u v w x φ ψ ≡ shrink N φ ψ
  hV fzero fzero = sym (shrink-00 N)
  hV fzero (fsuc fzero) = refl
  hV fzero (fsuc (fsuc fzero)) = refl
  hV (fsuc fzero) fzero = refl
  hV (fsuc fzero) (fsuc fzero) = refl
  hV (fsuc fzero) (fsuc (fsuc fzero)) = refl
  hV (fsuc (fsuc fzero)) fzero = refl
  hV (fsuc (fsuc fzero)) (fsuc fzero) = refl
  hV (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

  g₀ : GoodPair I₃ (shrink N)
  g₀ = GoodPair-gen-eq I₃ (mk T₀ q r s t u v w x) I₃ (shrink N) (λ p q → refl) hV
         (noEig→GoodPair q r s t u v w x hs)

  -- lin₂ a T₁ I₃ (shrink N) 逐位就是 a·I + shrink N（T₁ ⊗ v 对中性项不归约，显式用 ⊗-identityˡ）
  hsplit : ∀ p q → lin₂ a T₁ I₃ (shrink N) p q ≡ N p q
  hsplit p q = trans (lin₂-T₁ a I₃ (shrink N) p q) (shrink-split N p q)

  -- span{I, shrink N} = span{I, N}：N = N₀₀·I + shrink N
  same : SamePlane I₃ (shrink N) I₃ N
  same = SamePlane-trans I₃ (shrink N) I₃ (lin₂ a T₁ I₃ (shrink N)) I₃ N
           (SamePlane-U+ I₃ (shrink N) a)
           (SamePlane-gen-eq₂ I₃ (lin₂ a T₁ I₃ (shrink N)) I₃ N (λ p q → refl) hsplit)

--------------------------------------------------------------------------------
-- §3 基变换的显式逆
--------------------------------------------------------------------------------

-- 换基行列式：d = x′·b − z·a
d-of : Trit → Trit → Trit → Trit → Trit
d-of x′ z a b = (x′ ⊗ b) ⊕ (negate (z ⊗ a))

-- (I , N) → (Z , Z·R) 的坐标，这里 Z = x′·I + z·N、Z·R = a·I + b·N
α-of : Trit → Trit → Trit → Trit → Trit → Trit → Trit
α-of s t a b x′ z = ((s ⊗ b) ⊕ (negate (t ⊗ a))) ⊗ (d-of x′ z a b)

β-of : Trit → Trit → Trit → Trit → Trit → Trit → Trit
β-of s t a b x′ z = ((t ⊗ x′) ⊕ (negate (s ⊗ z))) ⊗ (d-of x′ z a b)

-- ★ 换基的逆：α·(x′·u + z·v) + β·(a·u + b·v) = (s·d²)·u + (t·d²)·v
--   （两条多项式恒等式合写成一条；写之前按定义展开在 GF(3) 上全枚举 3⁶ 组）
basis-eq : ∀ s t a b x′ z u v →
           (α-of s t a b x′ z ⊗ ((x′ ⊗ u) ⊕ (z ⊗ v))) ⊕ (β-of s t a b x′ z ⊗ ((a ⊗ u) ⊕ (b ⊗ v))) ≡
           ((s ⊗ (d-of x′ z a b ⊗ d-of x′ z a b)) ⊗ u) ⊕ ((t ⊗ (d-of x′ z a b ⊗ d-of x′ z a b)) ⊗ v)
basis-eq s t a b x′ z u v =
  TritSolver.solve 8 (λ σ τ α β χ ζ υ θ →
      ((((σ :* β) :+ (:- (τ :* α))) :* ((χ :* β) :+ (:- (ζ :* α)))) :* ((χ :* υ) :+ (ζ :* θ))) :+
      ((((τ :* χ) :+ (:- (σ :* ζ))) :* ((χ :* β) :+ (:- (ζ :* α)))) :* ((α :* υ) :+ (β :* θ)))
      :=
      ((σ :* (((χ :* β) :+ (:- (ζ :* α))) :* ((χ :* β) :+ (:- (ζ :* α))))) :* υ) :+
      ((τ :* (((χ :* β) :+ (:- (ζ :* α))) :* ((χ :* β) :+ (:- (ζ :* α))))) :* θ))
    refl s t a b x′ z u v

-- 非零元的平方是 1
square-≢0 : ∀ d → d ≢ T₀ → d ⊗ d ≡ T₁
square-≢0 T₀ ne = ⊥-elim (ne refl)
square-≢0 T₁ ne = refl
square-≢0 T₂ ne = refl

-- d ≠ 0 时 d² 那一层可以去掉
d-square-drop : ∀ s t d u v → d ≢ T₀ →
                ((s ⊗ (d ⊗ d)) ⊗ u) ⊕ ((t ⊗ (d ⊗ d)) ⊗ v) ≡ (s ⊗ u) ⊕ (t ⊗ v)
d-square-drop s t d u v ne =
  trans (cong₂ (λ w₁ w₂ → (w₁ ⊗ u) ⊕ (w₂ ⊗ v))
               (cong (λ w → s ⊗ w) (square-≢0 d ne)) (cong (λ w → t ⊗ w) (square-≢0 d ne)))
        (cong₂ (λ w₁ w₂ → (w₁ ⊗ u) ⊕ (w₂ ⊗ v)) (⊗-identityʳ s) (⊗-identityʳ t))

-- lin₂ 的两个系数同乘 k
lin₂-coef-scale : ∀ k a b U V p q → lin₂ (k ⊗ a) (k ⊗ b) U V p q ≡ k ⊗ (lin₂ a b U V p q)
lin₂-coef-scale k a b U V p q =
  TritSolver.solve 5 (λ κ α β υ ν →
      ((κ :* α) :* υ) :+
      ((κ :* β) :* ν)
      :=
      κ :* ((α :* υ) :+ (β :* ν)))
    refl k a b (U p q) (V p q)

-- 纯量的合成：y·(k·t) + z·(k²·t) = (y·k + z·k²)·t
N-scalar : ∀ y k z t → (y ⊗ (k ⊗ t)) ⊕ (z ⊗ ((k ⊗ k) ⊗ t)) ≡ ((y ⊗ k) ⊕ (z ⊗ (k ⊗ k))) ⊗ t
N-scalar y k z t =
  TritSolver.solve 4 (λ α κ ζ υ →
      (α :* (κ :* υ)) :+
      (ζ :* ((κ :* κ) :* υ))
      :=
      ((α :* κ) :+ (ζ :* (κ :* κ))) :* υ)
    refl y k z t

-- 纯量 w·I 的 span-par 写法
span-par-scalar : ∀ R R2 w p q → span-par R R2 (w , T₀ , T₀) p q ≡ w ⊗ (I₃ p q)
span-par-scalar R R2 w p q = ⊕-identityʳ (w ⊗ (I₃ p q))

-- 布尔小引理
not-true→false : ∀ x → not x ≡ true → x ≡ false
not-true→false true ()
not-true→false false h = refl

-- b 为真而 not b 也为真：矛盾（用第一条假设把第二条改写成 not true ≡ true，即 false ≡ true；
--   不能对第一条假设做 refl 匹配——调用处它是个卡住的项。顶层不单独声明 false ≡ true → ⊥——
--   那条签名 Synthesis.Homotopy.Pi2dParity 里已有）
not≡true : ∀ {b : Bool} → b ≡ true → not b ≡ true → ⊥
not≡true h hs = aux (subst (λ t → not t ≡ true) h hs)
  where
  aux : not true ≡ true → ⊥
  aux ()

--------------------------------------------------------------------------------
-- §4 d ≠ 0
--------------------------------------------------------------------------------

-- N₀ = y·R + z·R²、Z = x′·I + z·N₀（逐位写法与 PlaneOrbits27.ZR-eq 里的一致）
N₀-of : Mat₃ → Mat₃ → Trit → Trit → Mat₃
N₀-of R R2 y z = λ φ ψ → (y ⊗ (R φ ψ)) ⊕ (z ⊗ (R2 φ ψ))

Z-of : Mat₃ → Mat₃ → Trit → Trit → Trit → Trit → Trit → Mat₃
Z-of R R2 c₀ c₁ c₂ y z = lin₂ (x′-of y z c₁ c₂) z I₃ (N₀-of R R2 y z)

-- z ≠ 0 且 d = 0 时的系数关系：b = (b·z)·z；(b·z)·x′ − z·d = a（z 取字面量，交给求解器）
d-zero-coef : ∀ c₀ c₁ c₂ y z → z ≢ T₀ →
              (b-of y z c₂ ≡ (b-of y z c₂ ⊗ z) ⊗ z) ×
              (((b-of y z c₂ ⊗ z) ⊗ (x′-of y z c₁ c₂)) ⊕ negate (z ⊗ d-of (x′-of y z c₁ c₂) z (a-of z c₀) (b-of y z c₂))) ≡
              a-of z c₀
d-zero-coef c₀ c₁ c₂ y T₀ ne = ⊥-elim (ne refl)
d-zero-coef c₀ c₁ c₂ y T₁ ne = hb , ha
  where
  hb : b-of y T₁ c₂ ≡ (b-of y T₁ c₂ ⊗ T₁) ⊗ T₁
  hb =
    TritSolver.solve 4 (λ α β γ δ →
        α :+
        (conₜ T₁ :* δ)
        :=
        ((α :+ (conₜ T₁ :* δ)) :* conₜ T₁) :* conₜ T₁)
      refl y c₀ c₁ c₂

  ha : ((b-of y T₁ c₂ ⊗ T₁) ⊗ (x′-of y T₁ c₁ c₂)) ⊕
       negate (T₁ ⊗ d-of (x′-of y T₁ c₁ c₂) T₁ (a-of T₁ c₀) (b-of y T₁ c₂)) ≡ a-of T₁ c₀
  ha =
    TritSolver.solve 4 (λ α β γ δ →
        (((α :+ (conₜ T₁ :* δ)) :* conₜ T₁) :* (((α :* α) :+ ((α :* conₜ T₁) :* δ)) :+ (:- ((conₜ T₁ :* conₜ T₁) :* γ)))) :+
        (:- (conₜ T₁ :* (((((α :* α) :+ ((α :* conₜ T₁) :* δ)) :+ (:- ((conₜ T₁ :* conₜ T₁) :* γ))) :* (α :+ (conₜ T₁ :* δ))) :+ (:- (conₜ T₁ :* ((conₜ T₁ :* conₜ T₁) :* β))))))
        :=
        (conₜ T₁ :* conₜ T₁) :* β)
      refl y c₀ c₁ c₂
d-zero-coef c₀ c₁ c₂ y T₂ ne = hb , ha
  where
  hb : b-of y T₂ c₂ ≡ (b-of y T₂ c₂ ⊗ T₂) ⊗ T₂
  hb =
    TritSolver.solve 4 (λ α β γ δ →
        α :+
        (conₜ T₂ :* δ)
        :=
        ((α :+ (conₜ T₂ :* δ)) :* conₜ T₂) :* conₜ T₂)
      refl y c₀ c₁ c₂

  ha : ((b-of y T₂ c₂ ⊗ T₂) ⊗ (x′-of y T₂ c₁ c₂)) ⊕
       negate (T₂ ⊗ d-of (x′-of y T₂ c₁ c₂) T₂ (a-of T₂ c₀) (b-of y T₂ c₂)) ≡ a-of T₂ c₀
  ha =
    TritSolver.solve 4 (λ α β γ δ →
        (((α :+ (conₜ T₂ :* δ)) :* conₜ T₂) :* (((α :* α) :+ ((α :* conₜ T₂) :* δ)) :+ (:- ((conₜ T₂ :* conₜ T₂) :* γ)))) :+
        (:- (conₜ T₂ :* (((((α :* α) :+ ((α :* conₜ T₂) :* δ)) :+ (:- ((conₜ T₂ :* conₜ T₂) :* γ))) :* (α :+ (conₜ T₂ :* δ))) :+ (:- (conₜ T₂ :* ((conₜ T₂ :* conₜ T₂) :* β))))))
        :=
        (conₜ T₂ :* conₜ T₂) :* β)
      refl y c₀ c₁ c₂

-- Z 可逆、Z·R = k·Z ⇒ R = k·I
ZR-kZ→R-scalar : ∀ Z R k → det₃ Z ≢ T₀ → (∀ p q → mm₃ Z R p q ≡ k ⊗ (Z p q)) →
                 ∀ p q → R p q ≡ k ⊗ (I₃ p q)
ZR-kZ→R-scalar Z R k ne e p q =
  trans (sym (act-inv Z R ne p q))
        (trans (mm₃-cong (minv Z) (minv Z) (mm₃ Z R) (λ u v → k ⊗ (Z u v)) p q (λ u v → refl) e)
              (trans (mm₃-scaleʳ k (minv Z) Z p q)
                     (cong (λ w → k ⊗ w) (proj₂ (det≠0→inv Z ne) p q))))

-- ★ d = x′·b − z·a ≠ 0
--   否则（d-zero-coef）Z·R = (k·x′)·I + (k·z)·N₀ = k·Z，k = b·z；Z 可逆 ⇒ R = k·I（ZR-kZ→R-scalar）⇒ R² = k²·I
--   ⇒ N₀ = (y·k + z·k²)·I 是纯量；纯量都有特征值（前提 scal），与 N₀ 无特征值矛盾
d≠0 : ∀ R R2 c₀ c₁ c₂ y z →
      (∀ p q → mm₃ R R p q ≡ R2 p q) →
      (∀ p q → mm₃ R2 R p q ≡ span-par R R2 (c₀ , c₁ , c₂) p q) →
      (∀ w → not (no-eigᵐ (span-par R R2 (w , T₀ , T₀))) ≡ true) →
      no-eigᵐ (span-par R R2 (T₀ , y , z)) ≡ true → z ≢ T₀ → det₃ (Z-of R R2 c₀ c₁ c₂ y z) ≢ T₀ →
      d-of (x′-of y z c₁ c₂) z (a-of z c₀) (b-of y z c₂) ≢ T₀
d≠0 R R2 c₀ c₁ c₂ y z sq cube scal h z≠0 Z≠0 d0 =
  not≡true h (trans (cong (λ t → not t) efalse) refl)
  where
  x′ = x′-of y z c₁ c₂
  a = a-of z c₀
  b = b-of y z c₂
  k = b ⊗ z
  d = d-of x′ z a b
  Z = Z-of R R2 c₀ c₁ c₂ y z
  N₀ = N₀-of R R2 y z

  coef = d-zero-coef c₀ c₁ c₂ y z z≠0
  -- z·d ≡ 0（变量 ⊗ T₀ 不归约，显式用 ⊗-zeroʳ），于是 k·x′ ≡ a
  zd : z ⊗ d ≡ T₀
  zd = trans (cong (λ w′ → z ⊗ w′) d0) (⊗-zeroʳ z)
  ka : k ⊗ x′ ≡ a
  ka = trans (sym (⊕-identityʳ (k ⊗ x′)))
             (trans (sym (cong (λ v → (k ⊗ x′) ⊕ (negate v)) zd)) (proj₂ coef))
  kb : b ≡ k ⊗ z
  kb = proj₁ coef
  -- Z·R = a·I + b·N₀ = (k·x′)·I + (k·z)·N₀ = k·Z
  ZRk : ∀ p q → mm₃ Z R p q ≡ k ⊗ (Z p q)
  ZRk p q =
    trans (ZR-eq R R2 c₀ c₁ c₂ y z sq cube p q)
          (trans (cong₂ (λ u v → (u ⊗ (I₃ p q)) ⊕ (v ⊗ (N₀ p q))) (sym ka) kb)
                 (lin₂-coef-scale k x′ z I₃ N₀ p q))
  Rk : ∀ p q → R p q ≡ k ⊗ (I₃ p q)
  Rk = ZR-kZ→R-scalar Z R k Z≠0 ZRk
  R2k : ∀ p q → R2 p q ≡ (k ⊗ k) ⊗ (I₃ p q)
  R2k p q =
    trans (sym (sq p q))
          (trans (mm₃-cong R (λ φ ψ → k ⊗ (I₃ φ ψ)) R (λ φ ψ → k ⊗ (I₃ φ ψ)) p q
                        Rk Rk)
                (trans (mm₃-scalarʳ (λ φ ψ → k ⊗ (I₃ φ ψ)) k p q) (sym (⊗-assoc k k (I₃ p q)))))
  w = (y ⊗ k) ⊕ (z ⊗ (k ⊗ k))
  N₀k : ∀ p q → N₀ p q ≡ w ⊗ (I₃ p q)
  N₀k p q = trans (cong₂ (λ u v → (y ⊗ u) ⊕ (z ⊗ v)) (Rk p q) (R2k p q)) (N-scalar y k z (I₃ p q))
  efalse : no-eigᵐ (span-par R R2 (T₀ , y , z)) ≡ false
  efalse = trans (no-eigᵐ-cong (span-par R R2 (T₀ , y , z)) (span-par R R2 (w , T₀ , T₀))
                                (λ p q → trans (N₀k p q) (sym (span-par-scalar R R2 w p q))))
                 (not-true→false (no-eigᵐ (span-par R R2 (w , T₀ , T₀))) (scal w))

-- I₃ 可逆
det-I₃≠0 : det₃ I₃ ≢ T₀
--   （两端先写清：T₁≢T₀ 要的是 T₁ ≡ T₀；sym det₃-I₃ : T₁ ≡ det₃ I₃，再接 e : det₃ I₃ ≡ T₀）
det-I₃≠0 e = T₁≢T₀ (trans (sym det₃-I₃) e)

--------------------------------------------------------------------------------
-- §5 同轨道引理
--------------------------------------------------------------------------------

-- ★★ 同轨道引理（一般形式）：R³ = c₀·I + c₁·R + c₂·R²，纯量都有特征值，
--   N₀ = y·R + z·R² 无特征值、z ≠ 0 ⇒ 存在可逆的 Z 使 span{Z, Z·R} = span{I, N₀}
same-orbit-gen : ∀ R R2 c₀ c₁ c₂ y z →
      (∀ p q → mm₃ R R p q ≡ R2 p q) →
      (∀ p q → mm₃ R2 R p q ≡ span-par R R2 (c₀ , c₁ , c₂) p q) →
      (∀ w → not (no-eigᵐ (span-par R R2 (w , T₀ , T₀))) ≡ true) →
      no-eigᵐ (span-par R R2 (T₀ , y , z)) ≡ true → z ≢ T₀ →
      Σ Mat₃ (λ Z → det₃ Z ≢ T₀ × SamePlane Z (mm₃ Z R) I₃ (span-par R R2 (T₀ , y , z)))
same-orbit-gen R R2 c₀ c₁ c₂ y z sq cube scal h z≠0 = Z , (Z≠0 , (fwd , bwd))
  where
  N₀ = N₀-of R R2 y z
  x′ = x′-of y z c₁ c₂
  a = a-of z c₀
  b = b-of y z c₂
  Z = Z-of R R2 c₀ c₁ c₂ y z

  -- Z 是好平面 span{I, N₀} 里的非零元（z ≠ 0），所以可逆
  g : GoodPair I₃ N₀
  g = no-eigᵐ→GoodPair N₀ h
  Z≠0 : det₃ Z ≢ T₀
  Z≠0 d0 = z≠0 (proj₂ (g x′ z d0))

  ZR : ∀ p q → mm₃ Z R p q ≡ lin₂ a b I₃ N₀ p q
  ZR = ZR-eq R R2 c₀ c₁ c₂ y z sq cube

  d≠0h : d-of x′ z a b ≢ T₀
  d≠0h = d≠0 R R2 c₀ c₁ c₂ y z sq cube scal h z≠0 Z≠0

  -- span{Z, Z·R} ⊆ span{I, N₀}：Z、Z·R 都在 span{I, N₀} 里
  fwd : ∀ M → InPl Z (mm₃ Z R) M → InPl I₃ N₀ M
  fwd M m = InPl-comb I₃ N₀ Z (mm₃ Z R) M (InPl-lin I₃ N₀ x′ z) inZR m
    where
    inZR : InPl I₃ N₀ (mm₃ Z R)
    inZR = InPl-eq I₃ N₀ (lin₂ a b I₃ N₀) (mm₃ Z R) (λ p q → sym (ZR p q)) (InPl-lin I₃ N₀ a b)

  -- span{I, N₀} ⊆ span{Z, Z·R}：s·I + t·N₀ = α·Z + β·Z·R
  eM : ∀ s t p q → lin₂ (α-of s t a b x′ z) (β-of s t a b x′ z) Z (mm₃ Z R) p q ≡ lin₂ s t I₃ N₀ p q
  eM s t p q =
    trans (cong (λ w → ((α-of s t a b x′ z) ⊗ ((x′ ⊗ (I₃ p q)) ⊕ (z ⊗ (N₀ p q)))) ⊕ ((β-of s t a b x′ z) ⊗ w))
                  (ZR p q))
          (trans (basis-eq s t a b x′ z (I₃ p q) (N₀ p q))
                 (d-square-drop s t (d-of x′ z a b) (I₃ p q) (N₀ p q) d≠0h))

  bwd : ∀ M → InPl I₃ N₀ M → InPl Z (mm₃ Z R) M
  bwd M ((s , t) , e) =
    InPl-eq Z (mm₃ Z R) (lin₂ (α-of s t a b x′ z) (β-of s t a b x′ z) Z (mm₃ Z R)) M
            (λ p q → trans (eM s t p q) (e p q))
            (InPl-lin Z (mm₃ Z R) (α-of s t a b x′ z) (β-of s t a b x′ z))

-- 表里的一份：R²·R 的参数取自结构常数 tb k 2 1（同 PlaneOrbits27.copy-ZR 里的拼法）
copy-cube : ∀ k → ∀ p q →
            mm₃ (repOf² k) (repOf k) p q ≡
            span-par (repOf k) (repOf² k) (cube-c₀ k , cube-c₁ k , cube-c₂ k) p q
copy-cube k p q =
  trans (sym (tb-eq k (fsuc (fsuc fzero)) (fsuc fzero) p q))
        (cong (λ s → span-par (repOf k) (repOf² k) s p q)
              (sym (trip-η (tb k (fsuc (fsuc fzero)) (fsuc fzero)))))

-- z ≠ 0 的情形
same-orbit-z≠0 : ∀ k x y z → no-eigᵐ (span-par (repOf k) (repOf² k) (x , y , z)) ≡ true → z ≢ T₀ →
      Σ Mat₃ (λ Z → det₃ Z ≢ T₀ × SamePlane Z (mm₃ Z (repOf k)) I₃ (span-par (repOf k) (repOf² k) (x , y , z)))
same-orbit-z≠0 k x y z h z≠0 = Z , (Z≠0 , SamePlane-trans Z (mm₃ Z R) I₃ N₀ I₃ N same shear)
  where
  R = repOf k
  R2 = repOf² k
  N = span-par R R2 (x , y , z)
  N₀ = span-par R R2 (T₀ , y , z)

  -- x 不影响 noEig
  h₀ : no-eigᵐ N₀ ≡ true
  h₀ = trans (sym (no-eigᵐ-shear N₀ x)) h
  sq : ∀ p q → mm₃ R R p q ≡ R2 p q
  sq = mat≡ᵇ-true (mm₃ R R) R2 (reps-sqᵖ k)
  ex = same-orbit-gen R R2 (cube-c₀ k) (cube-c₁ k) (cube-c₂ k) y z sq (copy-cube k) (reps-scalar-eigᵖ k) h₀ z≠0
  Z = proj₁ ex
  Z≠0 = proj₁ (proj₂ ex)
  same = proj₂ (proj₂ ex)

  -- x 不影响平面：N = x·I + N₀
  shear : SamePlane I₃ N₀ I₃ N
  shear = SamePlane-trans I₃ N₀ I₃ (lin₂ x T₁ I₃ N₀) I₃ N
            (SamePlane-U+ I₃ N₀ x)
            (SamePlane-gen-eq₂ I₃ (lin₂ x T₁ I₃ N₀) I₃ N (λ p q → refl)
               (λ p q → trans (lin₂-T₁ x I₃ N₀ p q) refl))

-- z = T₀（此时 y ≠ 0）的情形：span{I, N} = span{I, x·I + y·R} = span{I, y·R} = span{I, R}，取 Z = I
same-orbit-z=0 : ∀ k x y → no-eigᵐ (span-par (repOf k) (repOf² k) (x , y , T₀)) ≡ true → y ≢ T₀ →
      Σ Mat₃ (λ Z → det₃ Z ≢ T₀ × SamePlane Z (mm₃ Z (repOf k)) I₃ (span-par (repOf k) (repOf² k) (x , y , T₀)))
same-orbit-z=0 k x y h y≠0 = I₃ , (det-I₃≠0 , same)
  where
  R = repOf k
  R2 = repOf² k
  N = span-par R R2 (x , y , T₀)
  Y = λ φ ψ → y ⊗ (R φ ψ)

  -- N = x·I + y·R，逐位
  hV : ∀ p q → lin₂ x T₁ I₃ Y p q ≡ N p q
  hV p q = trans (lin₂-T₁ x I₃ Y p q)
                 (cong (λ v → (x ⊗ (I₃ p q)) ⊕ v) (sym (⊕-identityʳ (y ⊗ (R p q)))))

  -- I·R 逐位就是 R
  step1 : SamePlane I₃ R I₃ (mm₃ I₃ R)
  step1 = SamePlane-gen-eq₂ I₃ R I₃ (mm₃ I₃ R) (λ p q → refl) (λ p q → sym (mm₃-identityˡ R p q))

  -- span{I·R} = span{R} = span{y·R} = span{x·I + y·R} = span{N}
  same : SamePlane I₃ (mm₃ I₃ R) I₃ N
  same = SamePlane-trans I₃ (mm₃ I₃ R) I₃ R I₃ N
           (SamePlane-sym I₃ R I₃ (mm₃ I₃ R) step1)
           (SamePlane-trans I₃ R I₃ Y I₃ N (SamePlane-scale I₃ R y y≠0)
              (SamePlane-trans I₃ Y I₃ (lin₂ x T₁ I₃ Y) I₃ N (SamePlane-U+ I₃ Y x)
                 (SamePlane-gen-eq₂ I₃ (lin₂ x T₁ I₃ Y) I₃ N (λ p q → refl) hV)))

-- ★★ 同轨道引理（表上的一份）：N = span-par R R² (x , y , z) 无特征值 ⇒
--   存在可逆的 Z 使 span{Z, Z·R} = span{I, N}。N 无特征值 ⇒ (y , z) ≠ (0 , 0)（纯量都有特征值）
same-orbit : ∀ k x y z → no-eigᵐ (span-par (repOf k) (repOf² k) (x , y , z)) ≡ true →
      Σ Mat₃ (λ Z → det₃ Z ≢ T₀ × SamePlane Z (mm₃ Z (repOf k)) I₃ (span-par (repOf k) (repOf² k) (x , y , z)))
--   （直接按 z、y 的取值分情形，不用判定：Trit 的可判等式不在本模块的依赖里）
same-orbit k x y T₁ h = same-orbit-z≠0 k x y T₁ h (λ ())
same-orbit k x y T₂ h = same-orbit-z≠0 k x y T₂ h (λ ())
same-orbit k x T₁ T₀ h = same-orbit-z=0 k x T₁ h (λ ())
same-orbit k x T₂ T₀ h = same-orbit-z=0 k x T₂ h (λ ())
same-orbit k x T₀ T₀ h = ⊥-elim (not≡true h (reps-scalar-eigᵖ k x))
