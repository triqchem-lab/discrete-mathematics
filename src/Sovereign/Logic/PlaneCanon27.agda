{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.PlaneCanon27
-- M₃(F₃) 里过单位阵的全可逆平面的规范形：存在性与唯一性。
--
-- 数学背景
--   二维张成 span{U, V} = {a·U + b·V}。「全可逆」指张成里唯一的奇异元是零（GoodPair）；
--   过 I 的平面写成 span{I, N}。补空间 C = {N : N₁₁ = 0} 与 F₃·I 直和，取
--   「N₁₁ = 0，其余 8 个坐标里首个非零分量为 1」的 N 作规范代表元（Logic.MatrixEnum27.canonRep）。
--   本件证：
--   ★ canon-ex  ：N − N₁₁·I ≠ 0 且 span{I, N} 全可逆 ⇒ 存在规范代表元 r，
--                 span{I, r} 全可逆且 span{I, N} = span{I, r}（同一平面）。
--   ★ canon-uni ：两个规范代表元张成同一过 I 的平面 ⇒ 逐位相等。
--   ★ plane-with-I（§6）：span{U, V} 全可逆且 I ∈ span{U, V} ⇒ 存在规范代表元 r，
--                 span{I, r} 全可逆且 span{U, V} = span{I, r}。即存在性对抽象的生成对成立，
--                 不要求平面事先写成 span{I, N}。
--   ★ good-shrink≠0（§6）：span{I, N} 全可逆 ⇒ N − N₁₁·I ≠ 0。canon-ex 的前提可由 GoodPair 推出。
--   ★ allInv→GoodPair / GoodPair→allInv / noEig→GoodPair / GoodPair→noEig：
--                 N₁₁ = 0 时矩阵判据 GoodPair 与坐标判据 allInv-IN、noEig 等价。
--   ★ canon-uni-coords / canon-ex-coords：同一件事写成 MatrixEnum27 的坐标形式。
--   于是「goodRep 的坐标 ↔ 过 I 的全可逆平面」是一一对应。本件只证单与满，不计数；
--   MatrixEnum27.planeRepCount ≡ 576 数的是 goodRep 的坐标个数。
--
-- 做法（全部是结构证明，没有枚举）
--   · 线性无关（LinIndep₂）与全可逆（GoodPair）都只看平面不看生成元：SamePlane→LinIndep₂、
--     SamePlane→GoodPair。前者的核心是 2×2 的换基（LinIndep₂-rep）：U′、V′ 由 U、V 表出，
--     U、V 又由 U′、V′ 表出；用 U、V 的线性无关得到四个系数恒等式（S′·P = I，P 是换基矩阵）。
--     注意单侧逆不够：这里走行列式——2×2 行列式乘法恒等式（det₂-ring）给出 E·D = 1，
--     再由 (au₁ + bv₁)u₂ − (au₂ + bv₂)u₁ = −b·D、(au₁ + bv₁)v₂ − (au₂ + bv₂)v₁ = a·D
--     得 a·D = b·D = 0，乘 E 得 a = b = 0。（第一版写成「把两边代入直接解出」，
--     对应的环恒等式是假的，被 TritSolver 的 refl 拦下。）
--   · 存在性：N ↦ N − N₁₁·I（第二个生成元加第一个的倍数，SamePlane-U+），
--     再乘首个非零分量的逆（SamePlane-scale）。
--   · 唯一性：r′ = a·I + b·r，看 (1 , 1) 位得 a = 0；看首个非零分量（fnz⊗）得 b = 1。
--   · 坐标桥：allInv-IN 的 8 个参数对做成表 pairs₈，allInv-IN 就是判据的折叠（只差末尾 ∧ true），
--     取、造合取项各用一条对表归纳（foldr-∧-∈、foldr-∧-all）。
--   · §6 的换基（抽象的生成对）：设 I = s·U + t·V。s ≠ 0 时用带假设的消元 solve₁
--     （c·s = 1 且 s·u + t·v = i ⇒ u = c·i − (c·t)·v；纯恒等式步骤交给 TritSolver，假设用 cong + subst 接入）
--     得 U = s⁻¹·I − (s⁻¹·t)·V，平面 = span{I, V}；s = 0 时 I = t·V 且 t ≠ 0，V = t⁻¹·I，平面 = span{I, U}。
--     留下的生成元 W 再换成 shrink W（span{I, W} = span{I, shrink W}：W = W₁₁·I + shrink W），
--     就落到 canon-ex 的形式上。
--     good-shrink≠0：若 shrink N 的 8 个坐标全是 0，则 shrink N 是零矩阵（它的 (1 , 1) 位本来就是 0），
--     行列式为 0，而 1·N + (−N₁₁)·I = shrink N 的第二个系数是 1，与 GoodPair 矛盾。
--
-- 诚实边界
--   · 等式都是逐位等式（∀ p q → … ≡ …），不是 Mat₃ 上的 ≡；Mat₃ 是函数类型，逐位相等足够用。
--   · 计数（576、808,704）不在本件：本件只给「单」与「满」。
--   · GoodPair 与 MatrixEnum27.allInv-IN、OrbitCount27.noEig 的等价只对 N₁₁ = 0 的 N 陈述
--     （allInv-IN 的定义域），其中 allInv-IN ⟺ noEig 是 PlaneEig27 的全枚举。
--   · canon-ex 的前提写成 firstNonZero (coords₈ (shrink N)) ≢ T₀，即「N − N₁₁·I ≠ 0」。
--     §6 的 good-shrink≠0 证了它可由 GoodPair I₃ N 推出，所以抽象形式的存在性 plane-with-I 不需要另加前提
--     （canon-ex 自己的陈述仍带着它，没有改成由 GoodPair 推出的版本）。
--
-- 复用（先查后写）：TritSolver（RingTheory/TritStdlibRing）；T₁≢T₀ / T₂≢T₀（RingTheory/ExactSequence）；
--   ⊕-negate≡0→≡（Algebra/Analytic/DiscreteDE）；det₃ / det₃-ext / I₃（Matrix3DetGF3）；
--   mk / nzB / noEig（OrbitCount27）；allInv-IN / span-IN / firstNonZero / isOne / canonRep / goodRep
--   （MatrixEnum27）；allInv-IN≡noEig（PlaneEig27）；trit-inv / trit-inv-cancel / ∧-keepˡ / ∧-keepʳ
--   （Mat3Ring）；≡ₜᵇ（F27Copies）；≡ₜᵇ-true / ≡→≡ₜᵇ（F27Span）。
-- 0 postulate / 0 hole / 0 REWRITE 规则。
-- §6 另复用：TritSolver、trit-inv / trit-inv-cancel（Mat3Ring）、stdlib 的 here / there / _∈_、subst。
module Sovereign.Logic.PlaneCanon27 where

open import Data.Bool using (Bool; true; false; _∧_)
open import Data.Bool.Properties using (∧-identityʳ)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.List using (List; []; _∷_; map; foldr)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym; cong; cong₂; subst)

open import Sovereign.Base.Trit using
  (Trit; T₀; T₁; T₂; _⊕_; _⊗_; negate; negate²; ⊕-comm; ⊕-identityˡ; ⊕-identityʳ; ⊕-inverse;
   ⊗-comm; ⊗-assoc; ⊗-identityˡ; ⊗-identityʳ; ⊗-zeroˡ; ⊗-zeroʳ)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver)
open import Sovereign.Algebra.RingTheory.ExactSequence using (T₁≢T₀; T₂≢T₀)
open TritSolver
  using (_:=_; _:+_; _:*_; :-_)
  renaming (con to conₜ)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; det₃; det₃-ext; I₃)
open import Sovereign.Algebra.Analytic.DiscreteDE using (⊕-negate≡0→≡)
open import Sovereign.Logic.OrbitCount27 using (mk; nzB; noEig)
open import Sovereign.Logic.MatrixEnum27
  using (span-IN; allInv-IN; firstNonZero; isOne; canonRep; goodRep)
open import Sovereign.Logic.PlaneEig27 using (allInv-IN≡noEig)
open import Sovereign.Logic.Mat3Ring using (trit-inv; trit-inv-cancel; ∧-keepˡ; ∧-keepʳ)
open import Sovereign.Logic.F27Copies using (_≡ₜᵇ_)
open import Sovereign.Logic.F27Span using (≡ₜᵇ-true; ≡→≡ₜᵇ)

--------------------------------------------------------------------------------
-- 1. 二维张成：成员关系、线性无关、全可逆、同一平面
--------------------------------------------------------------------------------

-- a·U + b·V（点式）
lin₂ : Trit → Trit → Mat₃ → Mat₃ → Mat₃
lin₂ a b U V p q = (a ⊗ (U p q)) ⊕ (b ⊗ (V p q))

-- M ∈ span{U, V}：有参数 (a , b)
InPl : Mat₃ → Mat₃ → Mat₃ → Set
InPl U V M = Σ (Trit × Trit) (λ (a , b) → ∀ p q → lin₂ a b U V p q ≡ M p q)

-- 自己的线性组合在自己的张成里
InPl-lin : ∀ U V a b → InPl U V (lin₂ a b U V)
InPl-lin U V a b = (a , b) , (λ p q → refl)

-- 成员关系只看逐位取值
InPl-eq : ∀ U V M N → (∀ p q → M p q ≡ N p q) → InPl U V M → InPl U V N
InPl-eq U V M N h (ab , e) = ab , (λ p q → trans (e p q) (h p q))

-- 第一个、第二个生成元自己的参数
lin₂-self₁ : ∀ U V p q → lin₂ T₁ T₀ U V p q ≡ U p q
lin₂-self₁ U V p q =
  TritSolver.solve 2 (λ ω θ → (conₜ T₁ :* ω) :+ (conₜ T₀ :* θ) := ω) refl (U p q) (V p q)

lin₂-self₂ : ∀ U V p q → lin₂ T₀ T₁ U V p q ≡ V p q
lin₂-self₂ U V p q =
  TritSolver.solve 2 (λ ω θ → (conₜ T₀ :* ω) :+ (conₜ T₁ :* θ) := θ) refl (U p q) (V p q)

-- 两个生成元都在自己的张成里
InPl-U : ∀ U V → InPl U V U
InPl-U U V = InPl-eq U V (lin₂ T₁ T₀ U V) U (lin₂-self₁ U V) (InPl-lin U V T₁ T₀)

InPl-V : ∀ U V → InPl U V V
InPl-V U V = InPl-eq U V (lin₂ T₀ T₁ U V) V (lin₂-self₂ U V) (InPl-lin U V T₀ T₁)

-- 换参数的逐位等式：U′、V′ 各由 U、V 的参数 (u₁ , u₂)、(v₁ , v₂) 表出时，
-- x·U′ + y·V′ = (x·u₁ + y·v₁)·U + (x·u₂ + y·v₂)·V（整系数环恒等式，8 个变量）
lin₂-comb : ∀ x y u₁ u₂ v₁ v₂ U V U′ V′ p q →
            (∀ φ ψ → lin₂ u₁ u₂ U V φ ψ ≡ U′ φ ψ) → (∀ φ ψ → lin₂ v₁ v₂ U V φ ψ ≡ V′ φ ψ) →
            lin₂ ((x ⊗ u₁) ⊕ (y ⊗ v₁)) ((x ⊗ u₂) ⊕ (y ⊗ v₂)) U V p q ≡ lin₂ x y U′ V′ p q
lin₂-comb x y u₁ u₂ v₁ v₂ U V U′ V′ p q eu ev =
  trans (TritSolver.solve 8 (λ χ ψ υ₁ υ₂ ν₁ ν₂ ω θ →
          (((χ :* υ₁) :+ (ψ :* ν₁)) :* ω) :+ (((χ :* υ₂) :+ (ψ :* ν₂)) :* θ) :=
          (χ :* ((υ₁ :* ω) :+ (υ₂ :* θ))) :+ (ψ :* ((ν₁ :* ω) :+ (ν₂ :* θ))))
        refl x y u₁ u₂ v₁ v₂ (U p q) (V p q))
       (cong₂ _⊕_ (cong (λ z → x ⊗ z) (eu p q)) (cong (λ z → y ⊗ z) (ev p q)))

-- 张成对线性组合封闭：U′、V′ ∈ span{U, V} 且 M ∈ span{U′, V′} ⇒ M ∈ span{U, V}
InPl-comb : ∀ U V U′ V′ M → InPl U V U′ → InPl U V V′ → InPl U′ V′ M → InPl U V M
InPl-comb U V U′ V′ M ((u₁ , u₂) , eu) ((v₁ , v₂) , ev) ((x , y) , e) =
  ((x ⊗ u₁) ⊕ (y ⊗ v₁) , (x ⊗ u₂) ⊕ (y ⊗ v₂)) ,
  (λ p q → trans (lin₂-comb x y u₁ u₂ v₁ v₂ U V U′ V′ p q eu ev) (e p q))

-- U、V 线性无关：a·U + b·V = 0 只有零解
LinIndep₂ : Mat₃ → Mat₃ → Set
LinIndep₂ U V = ∀ a b → (∀ p q → lin₂ a b U V p q ≡ T₀) → a ≡ T₀ × b ≡ T₀

-- 线性无关 ⇒ 参数唯一
lin₂-indep : ∀ U V → LinIndep₂ U V → ∀ a a′ b b′ →
              (∀ p q → lin₂ a b U V p q ≡ lin₂ a′ b′ U V p q) → a ≡ a′ × b ≡ b′
lin₂-indep U V ind a a′ b b′ h =
  ( ⊕-negate≡0→≡ a a′ (proj₁ d)) , (⊕-negate≡0→≡ b b′ (proj₂ d))
  where
  -- 差是零：(a − a′)·U + (b − b′)·V = (a·U + b·V) − (a′·U + b′·V) = 0
  diff : ∀ p q → lin₂ (a ⊕ negate a′) (b ⊕ negate b′) U V p q ≡ T₀
  diff p q =
    trans (TritSolver.solve 6 (λ α β γ δ ω θ →
            ((α :+ :- β) :* ω) :+ ((γ :+ :- δ) :* θ) :=
            (α :* ω :+ γ :* θ) :+ :- (β :* ω :+ δ :* θ))
          refl a a′ b b′ (U p q) (V p q))
         (trans (cong₂ _⊕_ (h p q) refl) (⊕-inverse (lin₂ a′ b′ U V p q)))

  d : (a ⊕ negate a′) ≡ T₀ × (b ⊕ negate b′) ≡ T₀
  d = ind (a ⊕ negate a′) (b ⊕ negate b′) diff

-- 零矩阵的行列式为零
det₃-zero : ∀ M → (∀ p q → M p q ≡ T₀) → det₃ M ≡ T₀
det₃-zero M h = det₃-ext h

-- 全可逆的生成对：张成里唯一的奇异元是零
GoodPair : Mat₃ → Mat₃ → Set
GoodPair U V = ∀ a b → det₃ (lin₂ a b U V) ≡ T₀ → a ≡ T₀ × b ≡ T₀

GoodPair→LinIndep₂ : ∀ U V → GoodPair U V → LinIndep₂ U V
GoodPair→LinIndep₂ U V g a b h = g a b (det₃-zero (lin₂ a b U V) h)

-- 同一平面：两个张成互相包含
SamePlane : Mat₃ → Mat₃ → Mat₃ → Mat₃ → Set
SamePlane U V U′ V′ =
  (∀ M → InPl U V M → InPl U′ V′ M) × (∀ M → InPl U′ V′ M → InPl U V M)

SamePlane-sym : ∀ U V U′ V′ → SamePlane U V U′ V′ → SamePlane U′ V′ U V
SamePlane-sym U V U′ V′ (f , b) = b , f

SamePlane-trans : ∀ U V A B U′ V′ → SamePlane U V A B → SamePlane A B U′ V′ → SamePlane U V U′ V′
SamePlane-trans U V A B U′ V′ (f₁ , b₁) (f₂ , b₂) =
  (λ M m → f₂ M (f₁ M m)) , (λ M m → b₁ M (b₂ M m))

-- 2×2 行列式的乘法（整系数环恒等式，8 个变量）：
--   (s₁t₂ − s₂t₁)·(u₁v₂ − u₂v₁) = (s₁u₁ + s₂v₁)(t₁u₂ + t₂v₂) − (s₁u₂ + s₂v₂)(t₁u₁ + t₂v₁)
det₂-ring : ∀ σ₁ σ₂ τ₁ τ₂ υ₁ υ₂ ν₁ ν₂ →
            (((σ₁ ⊗ τ₂) ⊕ negate (σ₂ ⊗ τ₁)) ⊗ ((υ₁ ⊗ ν₂) ⊕ negate (υ₂ ⊗ ν₁))) ≡
            ((((σ₁ ⊗ υ₁) ⊕ (σ₂ ⊗ ν₁)) ⊗ ((τ₁ ⊗ υ₂) ⊕ (τ₂ ⊗ ν₂))) ⊕
             negate (((σ₁ ⊗ υ₂) ⊕ (σ₂ ⊗ ν₂)) ⊗ ((τ₁ ⊗ υ₁) ⊕ (τ₂ ⊗ ν₁))))
det₂-ring σ₁ σ₂ τ₁ τ₂ υ₁ υ₂ ν₁ ν₂ =
  TritSolver.solve 8 (λ a′ b′ c′ d′ e′ f′ g′ h′ →
    ((a′ :* d′) :+ :- (b′ :* c′)) :* ((e′ :* h′) :+ :- (f′ :* g′)) :=
    (((a′ :* e′) :+ (b′ :* g′)) :* ((c′ :* f′) :+ (d′ :* h′))) :+
    :- (((a′ :* f′) :+ (b′ :* h′)) :* ((c′ :* e′) :+ (d′ :* g′))))
    refl σ₁ σ₂ τ₁ τ₂ υ₁ υ₂ ν₁ ν₂

-- −(b·D) = (a·u₁ + b·v₁)·u₂ − (a·u₂ + b·v₂)·u₁，D = u₁v₂ − u₂v₁（整系数环恒等式，6 个变量）
bD-ring : ∀ α β υ₁ υ₂ ν₁ ν₂ →
          negate (β ⊗ ((υ₁ ⊗ ν₂) ⊕ negate (υ₂ ⊗ ν₁))) ≡
          (((α ⊗ υ₁) ⊕ (β ⊗ ν₁)) ⊗ υ₂) ⊕ negate (((α ⊗ υ₂) ⊕ (β ⊗ ν₂)) ⊗ υ₁)
bD-ring α β υ₁ υ₂ ν₁ ν₂ =
  TritSolver.solve 6 (λ a′ b′ e′ f′ g′ h′ →
    :- (b′ :* ((e′ :* h′) :+ :- (f′ :* g′))) :=
    ((a′ :* e′) :+ (b′ :* g′)) :* f′ :+ :- (((a′ :* f′) :+ (b′ :* h′)) :* e′))
    refl α β υ₁ υ₂ ν₁ ν₂

-- a·D = (a·u₁ + b·v₁)·v₂ − (a·u₂ + b·v₂)·v₁
aD-ring : ∀ α β υ₁ υ₂ ν₁ ν₂ →
          (α ⊗ ((υ₁ ⊗ ν₂) ⊕ negate (υ₂ ⊗ ν₁))) ≡
          (((α ⊗ υ₁) ⊕ (β ⊗ ν₁)) ⊗ ν₂) ⊕ negate (((α ⊗ υ₂) ⊕ (β ⊗ ν₂)) ⊗ ν₁)
aD-ring α β υ₁ υ₂ ν₁ ν₂ =
  TritSolver.solve 6 (λ a′ b′ e′ f′ g′ h′ →
    a′ :* ((e′ :* h′) :+ :- (f′ :* g′)) :=
    ((a′ :* e′) :+ (b′ :* g′)) :* h′ :+ :- (((a′ :* f′) :+ (b′ :* h′)) :* g′))
    refl α β υ₁ υ₂ ν₁ ν₂

-- 换基下的线性无关（参数全部显式）：
--   U′ = u₁U + u₂V，V′ = v₁U + v₂V，U = s₁U′ + s₂V′，V = t₁U′ + t₂V′；U、V 线性无关 ⇒
--   a·U′ + b·V′ = 0 只有零解。
-- 证：U = (s₁u₁ + s₂v₁)U + (s₁u₂ + s₂v₂)V 与 U = 1·U + 0·V 比较（参数唯一），V 同理，
--     得四个系数恒等式。令 D = u₁v₂ − u₂v₁、E = s₁t₂ − s₂t₁，行列式乘法给出 E·D = 1·1 − 0·0 = 1。
--     (au₁ + bv₁)u₂ − (au₂ + bv₂)u₁ = −b·D、(au₁ + bv₁)v₂ − (au₂ + bv₂)v₁ = a·D，左边都是零，
--     所以 a·D = b·D = 0；再乘 E 得 a = b = 0。
LinIndep₂-rep : ∀ U V U′ V′ → LinIndep₂ U V →
                ∀ u₁ u₂ v₁ v₂ → (∀ p q → lin₂ u₁ u₂ U V p q ≡ U′ p q) →
                                (∀ p q → lin₂ v₁ v₂ U V p q ≡ V′ p q) →
                ∀ s₁ s₂ t₁ t₂ → (∀ p q → lin₂ s₁ s₂ U′ V′ p q ≡ U p q) →
                                (∀ p q → lin₂ t₁ t₂ U′ V′ p q ≡ V p q) →
                ∀ a b → (∀ p q → lin₂ a b U′ V′ p q ≡ T₀) → a ≡ T₀ × b ≡ T₀
LinIndep₂-rep U V U′ V′ ind u₁ u₂ v₁ v₂ eu ev s₁ s₂ t₁ t₂ es et a b h = a0 , b0
  where
  -- a·U′ + b·V′ 换成 U、V 的参数 (a·u₁ + b·v₁ , a·u₂ + b·v₂)，两个参数都是零
  cd0 : ((a ⊗ u₁) ⊕ (b ⊗ v₁)) ≡ T₀ × ((a ⊗ u₂) ⊕ (b ⊗ v₂)) ≡ T₀
  cd0 = ind _ _ (λ p q → trans (lin₂-comb a b u₁ u₂ v₁ v₂ U V U′ V′ p q eu ev) (h p q))

  Ueq : ∀ p q → lin₂ T₁ T₀ U V p q ≡
                    lin₂ ((s₁ ⊗ u₁) ⊕ (s₂ ⊗ v₁)) ((s₁ ⊗ u₂) ⊕ (s₂ ⊗ v₂)) U V p q
  Ueq p q =
    trans (lin₂-self₁ U V p q)
          (trans (sym (es p q))
                 (sym (lin₂-comb s₁ s₂ u₁ u₂ v₁ v₂ U V U′ V′ p q eu ev)))

  Veq : ∀ p q → lin₂ T₀ T₁ U V p q ≡
                    lin₂ ((t₁ ⊗ u₁) ⊕ (t₂ ⊗ v₁)) ((t₁ ⊗ u₂) ⊕ (t₂ ⊗ v₂)) U V p q
  Veq p q =
    trans (lin₂-self₂ U V p q)
          (trans (sym (et p q))
                 (sym (lin₂-comb t₁ t₂ u₁ u₂ v₁ v₂ U V U′ V′ p q eu ev)))

  -- 四个系数恒等式
  SP1 : T₁ ≡ ((s₁ ⊗ u₁) ⊕ (s₂ ⊗ v₁)) × T₀ ≡ ((s₁ ⊗ u₂) ⊕ (s₂ ⊗ v₂))
  SP1 = lin₂-indep U V ind T₁ ((s₁ ⊗ u₁) ⊕ (s₂ ⊗ v₁)) T₀ ((s₁ ⊗ u₂) ⊕ (s₂ ⊗ v₂)) Ueq

  SP2 : T₀ ≡ ((t₁ ⊗ u₁) ⊕ (t₂ ⊗ v₁)) × T₁ ≡ ((t₁ ⊗ u₂) ⊕ (t₂ ⊗ v₂))
  SP2 = lin₂-indep U V ind T₀ ((t₁ ⊗ u₁) ⊕ (t₂ ⊗ v₁)) T₁ ((t₁ ⊗ u₂) ⊕ (t₂ ⊗ v₂)) Veq

  -- 换基矩阵的行列式 D，以及它的左逆的行列式 E
  D : Trit
  D = (u₁ ⊗ v₂) ⊕ negate (u₂ ⊗ v₁)

  E : Trit
  E = (s₁ ⊗ t₂) ⊕ negate (s₂ ⊗ t₁)

  -- E·D = 1·1 − 0·0 = 1
  ED : (E ⊗ D) ≡ T₁
  ED =
    trans (det₂-ring s₁ s₂ t₁ t₂ u₁ u₂ v₁ v₂)
         (trans (cong₂ _⊕_ (cong₂ (λ x y → x ⊗ y) (sym (proj₁ SP1)) (sym (proj₂ SP2)))
                           (cong (λ z → negate z)
                                 (cong₂ (λ x y → x ⊗ y) (sym (proj₂ SP1)) (sym (proj₁ SP2)))))
               refl)

  -- a·D = 0
  aD : (a ⊗ D) ≡ T₀
  aD =
    trans (aD-ring a b u₁ u₂ v₁ v₂)
         (trans (cong₂ _⊕_ (cong (λ z → z ⊗ v₂) (proj₁ cd0))
                           (cong (λ z → negate (z ⊗ v₁)) (proj₂ cd0)))
               refl)

  -- b·D = 0
  bD : (b ⊗ D) ≡ T₀
  bD =
    trans (sym (negate² (b ⊗ D)))
          (trans (cong (λ z → negate z) (bD-ring a b u₁ u₂ v₁ v₂))
                (cong (λ z → negate z)
                      (cong₂ _⊕_ (cong (λ z → z ⊗ u₂) (proj₁ cd0))
                                (cong (λ z → negate (z ⊗ u₁)) (proj₂ cd0)))))

  -- a = a·1 = a·(E·D) = E·(a·D) = E·0 = 0
  a0 : a ≡ T₀
  a0 =
    trans (sym (⊗-identityʳ a))
         (trans (cong (λ z → a ⊗ z) (sym ED))
               (trans (TritSolver.solve 3 (λ a′ e′ d′ → a′ :* (e′ :* d′) := e′ :* (a′ :* d′)) refl a E D)
                     (trans (cong (λ z → E ⊗ z) aD) (⊗-zeroʳ E))))

  -- b = b·1 = … = 0
  b0 : b ≡ T₀
  b0 =
    trans (sym (⊗-identityʳ b))
         (trans (cong (λ z → b ⊗ z) (sym ED))
               (trans (TritSolver.solve 3 (λ a′ e′ d′ → a′ :* (e′ :* d′) := e′ :* (a′ :* d′)) refl b E D)
                     (trans (cong (λ z → E ⊗ z) bD) (⊗-zeroʳ E))))


-- 线性无关只看平面
SamePlane→LinIndep₂ : ∀ U V U′ V′ → SamePlane U V U′ V′ → LinIndep₂ U V → LinIndep₂ U′ V′
SamePlane→LinIndep₂ U V U′ V′ (f , bwd) ind a b h =
  LinIndep₂-rep U V U′ V′ ind
    (proj₁ (proj₁ U′-in)) (proj₂ (proj₁ U′-in)) (proj₁ (proj₁ V′-in)) (proj₂ (proj₁ V′-in))
    (proj₂ U′-in) (proj₂ V′-in)
    (proj₁ (proj₁ U-in)) (proj₂ (proj₁ U-in)) (proj₁ (proj₁ V-in)) (proj₂ (proj₁ V-in))
    (proj₂ U-in) (proj₂ V-in) a b h
  where
  -- U′、V′ 由 U、V 表出；U、V 由 U′、V′ 表出
  U′-in : InPl U V U′
  U′-in = bwd U′ (InPl-U U′ V′)

  V′-in : InPl U V V′
  V′-in = bwd V′ (InPl-V U′ V′)

  U-in : InPl U′ V′ U
  U-in = f U (InPl-U U V)

  V-in : InPl U′ V′ V
  V-in = f V (InPl-V U V)
-- 全可逆也只看平面
SamePlane→GoodPair : ∀ U V U′ V′ → SamePlane U V U′ V′ → GoodPair U V → GoodPair U′ V′
SamePlane→GoodPair U V U′ V′ (f , bwd) g a b d0 = ind′ a b zero
  where
  ind′ = SamePlane→LinIndep₂ U V U′ V′ (f , bwd) (GoodPair→LinIndep₂ U V g)

  -- a·U′ + b·V′ 换成 U、V 的参数 (c , d)
  rep : InPl U V (lin₂ a b U′ V′)
  rep = InPl-comb U V U′ V′ (lin₂ a b U′ V′)
           (bwd U′ (InPl-U U′ V′)) (bwd V′ (InPl-V U′ V′)) (InPl-lin U′ V′ a b)

  -- 参数的行列式为零 ⇒ 参数为零
  cd0 : proj₁ (proj₁ rep) ≡ T₀ × proj₂ (proj₁ rep) ≡ T₀
  cd0 = g (proj₁ (proj₁ rep)) (proj₂ (proj₁ rep))
           (trans (det₃-ext (λ φ ψ → proj₂ rep φ ψ)) d0)

  eqz : ∀ p q → lin₂ (proj₁ (proj₁ rep)) (proj₂ (proj₁ rep)) U V p q ≡ lin₂ T₀ T₀ U V p q
  eqz p q = cong₂ (λ x y → lin₂ x y U V p q) (proj₁ cd0) (proj₂ cd0)

  lin₂-zero : ∀ p q → lin₂ T₀ T₀ U V p q ≡ T₀
  lin₂-zero p q = trans (cong₂ _⊕_ (⊗-zeroˡ (U p q)) (⊗-zeroˡ (V p q))) refl

  -- 所以 a·U′ + b·V′ = 0，再由线性无关得 a = b = 0
  zero : ∀ p q → lin₂ a b U′ V′ p q ≡ T₀
  zero p q = trans (sym (proj₂ rep p q)) (trans (eqz p q) (lin₂-zero p q))

--------------------------------------------------------------------------------
-- 2. 生成元的替换：数乘、加第一个的倍数、逐位相等
--------------------------------------------------------------------------------

-- b·(k·V) = (b·k)·V：span{U, k·V} 的成员都在 span{U, V} 里（k 任意）
lin₂-kV : ∀ a b k U V p q → lin₂ a b U (λ φ ψ → k ⊗ (V φ ψ)) p q ≡ lin₂ a (b ⊗ k) U V p q
lin₂-kV a b k U V p q =
  cong (λ z → (a ⊗ (U p q)) ⊕ z) (sym (⊗-assoc b k (V p q)))

-- k ≠ 0：span{U, V} 的成员都在 span{U, k·V} 里（b·V = (b·k⁻¹)·(k·V)）
lin₂-Vk : ∀ a b k U V p q → k ≢ T₀ →
          lin₂ a b U V p q ≡ lin₂ a (b ⊗ trit-inv k) U (λ φ ψ → k ⊗ (V φ ψ)) p q
lin₂-Vk a b k U V p q ne =
  cong (λ z → (a ⊗ (U p q)) ⊕ z) step
  where
  step : (b ⊗ (V p q)) ≡ ((b ⊗ trit-inv k) ⊗ (k ⊗ (V p q)))
  step =
    trans (cong (λ z → z ⊗ (V p q)) (sym (⊗-identityʳ b)))
          (trans (cong (λ z → ((b ⊗ z)) ⊗ (V p q)) (sym (trit-inv-cancel k ne)))
                (TritSolver.solve 4 (λ β γ κ ω → (β :* (γ :* κ)) :* ω := (β :* γ) :* (κ :* ω))
                   refl b (trit-inv k) k (V p q)))

-- 数乘第二个生成元（k ≠ 0）：同一个平面
SamePlane-scale : ∀ U V k → k ≢ T₀ → SamePlane U V U (λ φ ψ → k ⊗ (V φ ψ))
SamePlane-scale U V k ne = fwd , bwd
  where
  fwd : ∀ M → InPl U V M → InPl U (λ φ ψ → k ⊗ (V φ ψ)) M
  fwd M ((a , b) , e) =
    (a , b ⊗ trit-inv k) , (λ p q → trans (sym (lin₂-Vk a b k U V p q ne)) (e p q))

  bwd : ∀ M → InPl U (λ φ ψ → k ⊗ (V φ ψ)) M → InPl U V M
  bwd M ((a , b) , e) =
    (a , b ⊗ k) , (λ p q → trans (sym (lin₂-kV a b k U V p q)) (e p q))

-- (a − b·x)·u + b·(x·u + v) = a·u + b·v（整系数环恒等式，5 个变量）
U+-ring-fwd : ∀ a b x u v →
              ((a ⊕ negate (b ⊗ x)) ⊗ u) ⊕ (b ⊗ ((x ⊗ u) ⊕ (T₁ ⊗ v))) ≡ (a ⊗ u) ⊕ (b ⊗ v)
U+-ring-fwd a b x u v =
  TritSolver.solve 5 (λ α β χ ω θ →
    ((α :+ :- (β :* χ)) :* ω) :+ (β :* ((χ :* ω) :+ (conₜ T₁ :* θ))) := (α :* ω) :+ (β :* θ))
    refl a b x u v

-- a·u + b·(x·u + v) = (a + b·x)·u + b·v
U+-ring-bwd : ∀ a b x u v →
              (a ⊗ u) ⊕ (b ⊗ ((x ⊗ u) ⊕ (T₁ ⊗ v))) ≡ ((a ⊕ (b ⊗ x)) ⊗ u) ⊕ (b ⊗ v)
U+-ring-bwd a b x u v =
  TritSolver.solve 5 (λ α β χ ω θ →
    (α :* ω) :+ (β :* ((χ :* ω) :+ (conₜ T₁ :* θ))) := ((α :+ (β :* χ)) :* ω) :+ (β :* θ))
    refl a b x u v

-- 第二个生成元加上第一个的倍数：同一个平面（x 任意）
SamePlane-U+ : ∀ U V x → SamePlane U V U (lin₂ x T₁ U V)
SamePlane-U+ U V x = fwd , bwd
  where
  -- M = a·U + b·V = (a − b·x)·U + b·(x·U + V)
  fwd : ∀ M → InPl U V M → InPl U (lin₂ x T₁ U V) M
  fwd M ((a , b) , e) =
    ((a ⊕ negate (b ⊗ x)) , b) ,
    (λ p q → trans (U+-ring-fwd a b x (U p q) (V p q)) (e p q))

  -- M = a·U + b·(x·U + V) = (a + b·x)·U + b·V
  bwd : ∀ M → InPl U (lin₂ x T₁ U V) M → InPl U V M
  bwd M ((a , b) , e) =
    ((a ⊕ (b ⊗ x)) , b) , (λ p q → trans (sym (U+-ring-bwd a b x (U p q) (V p q))) (e p q))

-- 生成元逐位相等：同一个平面
SamePlane-gen-eq : ∀ U V V′ → (∀ p q → V p q ≡ V′ p q) → SamePlane U V U V′
SamePlane-gen-eq U V V′ h = fwd , bwd
  where
  fwd : ∀ M → InPl U V M → InPl U V′ M
  fwd M ((a , b) , e) =
    (a , b) , (λ p q → trans (cong (λ z → (a ⊗ (U p q)) ⊕ z)
                                    (cong (λ z → b ⊗ z) (sym (h p q))))
                              (e p q))

  bwd : ∀ M → InPl U V′ M → InPl U V M
  bwd M ((a , b) , e) =
    (a , b) , (λ p q → trans (cong (λ z → (a ⊗ (U p q)) ⊕ z)
                                    (cong (λ z → b ⊗ z) (h p q)))
                              (e p q))

--------------------------------------------------------------------------------
-- 3. 首个非零分量（List Trit 上的函数，MatrixEnum27.firstNonZero）的引理
--------------------------------------------------------------------------------

-- 头是零：首个非零分量与去掉头的表相同
fnz-0head : ∀ x l → x ≡ T₀ → firstNonZero (x ∷ l) ≡ firstNonZero l
fnz-0head T₀ l refl = refl

-- 全是「零乘以 x」的表：首个非零分量是零
fnz-0map : ∀ l → firstNonZero (map (λ x → T₀ ⊗ x) l) ≡ T₀
fnz-0map [] = refl
fnz-0map (T₀ ∷ l) = fnz-0map l
fnz-0map (T₁ ∷ l) = fnz-0map l
fnz-0map (T₂ ∷ l) = fnz-0map l

-- 数乘不改变「首个非零分量」的位置：firstNonZero (map (b ⊗_) l) = b ⊗ firstNonZero l
--   b = 0 时左边是「零乘」的表（fnz-0map），右边是 0 ⊗ firstNonZero l = 0
fnz⊗ : ∀ b l → firstNonZero (map (λ x → b ⊗ x) l) ≡ b ⊗ firstNonZero l
fnz⊗ b [] = sym (⊗-zeroʳ b)
fnz⊗ b (T₀ ∷ l) =
  trans (fnz-0head (b ⊗ T₀) (map (λ x → b ⊗ x) l) (⊗-zeroʳ b)) (fnz⊗ b l)
fnz⊗ T₀ (T₁ ∷ l) = fnz-0map l
fnz⊗ T₁ (T₁ ∷ l) = refl
fnz⊗ T₂ (T₁ ∷ l) = refl
fnz⊗ T₀ (T₂ ∷ l) = fnz-0map l
fnz⊗ T₁ (T₂ ∷ l) = refl
fnz⊗ T₂ (T₂ ∷ l) = refl

-- isOne 为 true 的只有 T₁
isOne→T₁ : ∀ x → isOne x ≡ true → x ≡ T₁
isOne→T₁ T₀ ()
isOne→T₁ T₁ h = refl
isOne→T₁ T₂ ()

--------------------------------------------------------------------------------
-- 4. 规范代表元（矩阵写法）
--------------------------------------------------------------------------------

-- 8 个坐标：去掉 (1 , 1) 位，按行读（与 MatrixEnum27.canonRep 的参数次序相同）
coords₈ : Mat₃ → List Trit
coords₈ N =
  (N fzero (fsuc fzero)) ∷ (N fzero (fsuc (fsuc fzero))) ∷
  (N (fsuc fzero) fzero) ∷ (N (fsuc fzero) (fsuc fzero)) ∷ (N (fsuc fzero) (fsuc (fsuc fzero))) ∷
  (N (fsuc (fsuc fzero)) fzero) ∷ (N (fsuc (fsuc fzero)) (fsuc fzero)) ∷
  (N (fsuc (fsuc fzero)) (fsuc (fsuc fzero))) ∷ []

-- 矩阵写法的规范代表元判据：N₁₁ = 0，且 8 个坐标里首个非零分量为 1
canonRepᵐ : Mat₃ → Bool
canonRepᵐ N = (N fzero fzero ≡ₜᵇ T₀) ∧ isOne (firstNonZero (coords₈ N))

canonRepᵐ-00 : ∀ N → canonRepᵐ N ≡ true → N fzero fzero ≡ T₀
canonRepᵐ-00 N h = ≡ₜᵇ-true _ _ (∧-keepˡ _ _ h)

canonRepᵐ-fnz : ∀ N → canonRepᵐ N ≡ true → firstNonZero (coords₈ N) ≡ T₁
canonRepᵐ-fnz N h = isOne→T₁ (firstNonZero (coords₈ N)) (∧-keepʳ _ _ h)

-- 逐位是 b 倍：8 个坐标是逐个数乘 b
coords-scale : ∀ s t b → (∀ p q → s p q ≡ b ⊗ (t p q)) →
               coords₈ s ≡ map (λ x → b ⊗ x) (coords₈ t)
coords-scale s t b h =
  cong₂ _∷_ (h fzero (fsuc fzero))
  (cong₂ _∷_ (h fzero (fsuc (fsuc fzero)))
  (cong₂ _∷_ (h (fsuc fzero) fzero)
  (cong₂ _∷_ (h (fsuc fzero) (fsuc fzero))
  (cong₂ _∷_ (h (fsuc fzero) (fsuc (fsuc fzero)))
  (cong₂ _∷_ (h (fsuc (fsuc fzero)) fzero)
  (cong₂ _∷_ (h (fsuc (fsuc fzero)) (fsuc fzero))
  (cong₂ _∷_ (h (fsuc (fsuc fzero)) (fsuc (fsuc fzero))) refl)))))))

-- 把 N 的 (1 , 1) 元化成零：N − N₁₁·I
shrink : Mat₃ → Mat₃
shrink N = lin₂ (negate (N fzero fzero)) T₁ I₃ N

shrink-00 : ∀ N → shrink N fzero fzero ≡ T₀
shrink-00 N =
  TritSolver.solve 1 (λ α → ((:- α) :* conₜ T₁) :+ (conₜ T₁ :* α) := conₜ T₀)
    refl (N fzero fzero)

-- ★ 存在性：N − N₁₁·I ≠ 0 且 span{I, N} 全可逆 ⇒ 存在规范代表元 r，
--   span{I, r} 全可逆，且 span{I, N} 与 span{I, r} 是同一平面
canon-ex : ∀ N → firstNonZero (coords₈ (shrink N)) ≢ T₀ → GoodPair I₃ N →
           Σ Mat₃ (λ r → canonRepᵐ r ≡ true × GoodPair I₃ r × SamePlane I₃ N I₃ r)
canon-ex N c≠0 g = r , (cr , gr , sp)
  where
  N′ = shrink N
  c = firstNonZero (coords₈ N′)

  -- r = c⁻¹·N′
  r : Mat₃
  r p q = trit-inv c ⊗ (N′ p q)

  -- N′ = c·r
  cr-eq : ∀ p q → c ⊗ (r p q) ≡ N′ p q
  cr-eq p q =
    trans (sym (⊗-assoc c (trit-inv c) (N′ p q)))
          (trans (cong (λ z → z ⊗ (N′ p q)) (⊗-comm c (trit-inv c)))
                 (trans (cong (λ z → z ⊗ (N′ p q)) (trit-inv-cancel c c≠0))
                        (⊗-identityˡ (N′ p q))))

  -- span{I, N} = span{I, N′} = span{I, r}
  sp : SamePlane I₃ N I₃ r
  sp =
    SamePlane-trans I₃ N I₃ N′ I₃ r
      (SamePlane-U+ I₃ N (negate (N fzero fzero)))
      (SamePlane-sym I₃ r I₃ N′
        (SamePlane-trans I₃ r I₃ (λ φ ψ → c ⊗ (r φ ψ)) I₃ N′
          (SamePlane-scale I₃ r c c≠0)
          (SamePlane-gen-eq I₃ (λ φ ψ → c ⊗ (r φ ψ)) N′ cr-eq)))

  -- 全可逆是平面的性质
  gr : GoodPair I₃ r
  gr = SamePlane→GoodPair I₃ N I₃ r sp g

  -- (1 , 1) 位是零
  r-00 : r fzero fzero ≡ T₀
  r-00 = trans (cong (λ z → trit-inv c ⊗ z) (shrink-00 N)) (⊗-zeroʳ (trit-inv c))

  -- 首个非零分量是 c⁻¹·c = 1
  fnz-r : firstNonZero (coords₈ r) ≡ T₁
  fnz-r =
    trans (cong firstNonZero (coords-scale r N′ (trit-inv c) (λ p q → refl)))
          (trans (fnz⊗ (trit-inv c) (coords₈ N′)) (trit-inv-cancel c c≠0))

  cr : canonRepᵐ r ≡ true
  cr = cong₂ _∧_ (≡→≡ₜᵇ (r fzero fzero) T₀ r-00) (cong isOne fnz-r)

-- a·1 + b·0 = a（整系数环恒等式，2 个变量）
lin₂-00-ring : ∀ a b → (a ⊗ T₁) ⊕ (b ⊗ T₀) ≡ a
lin₂-00-ring a b =
  TritSolver.solve 2 (λ α β → (α :* conₜ T₁) :+ (β :* conₜ T₀) := α) refl a b

-- 0·u + b·v = b·v
lin₂-0-ring : ∀ b v u → (T₀ ⊗ u) ⊕ (b ⊗ v) ≡ b ⊗ v
lin₂-0-ring b v u =
  TritSolver.solve 3 (λ β ω θ → (conₜ T₀ :* θ) :+ (β :* ω) := β :* ω) refl b v u

-- ★ 唯一性：两个规范代表元张成同一过 I 的平面 ⇒ 逐位相等
--   r′ = a·I + b·r；看 (1 , 1) 位：0 = a；看 8 个坐标的首个非零分量：1 = b·1
canon-uni : ∀ r r′ → canonRepᵐ r ≡ true → canonRepᵐ r′ ≡ true →
            SamePlane I₃ r I₃ r′ → ∀ p q → r p q ≡ r′ p q
canon-uni r r′ cr cr′ (_ , bwd) = out
  where
  -- r′ = a·I + b·r
  r′-in : InPl I₃ r r′
  r′-in = bwd r′ (InPl-V I₃ r′)

  a = proj₁ (proj₁ r′-in)
  b = proj₂ (proj₁ r′-in)
  e = proj₂ r′-in

  r-00 : r fzero fzero ≡ T₀
  r-00 = canonRepᵐ-00 r cr

  r′-00 : r′ fzero fzero ≡ T₀
  r′-00 = canonRepᵐ-00 r′ cr′

  -- (1 , 1) 位：a = a·1 + b·0 = a·I₀₀ + b·r₀₀ = r′₀₀ = 0
  a0 : a ≡ T₀
  a0 =
    trans (sym (lin₂-00-ring a b))
          (trans (cong (λ z → (a ⊗ (I₃ fzero fzero)) ⊕ z) (cong (λ z → b ⊗ z) (sym r-00)))
                (trans (e fzero fzero) r′-00))

  -- 其余位置：r′ = a·I + b·r = 0·I + b·r = b·r
  scale : ∀ p q → r′ p q ≡ b ⊗ (r p q)
  scale p q =
    trans (sym (e p q))
          (trans (cong (λ z → lin₂ z b I₃ r p q) a0)
                 (lin₂-0-ring b (r p q) (I₃ p q)))

  -- 首个非零分量：1 = b·1
  b1 : b ≡ T₁
  b1 =
    trans (sym (⊗-identityʳ b))
          (trans (cong (λ z → b ⊗ z) (sym (canonRepᵐ-fnz r cr)))
                 (trans (sym (fnz⊗ b (coords₈ r)))
                        (trans (cong firstNonZero (sym (coords-scale r′ r b scale)))
                               (canonRepᵐ-fnz r′ cr′))))

  out : ∀ p q → r p q ≡ r′ p q
  out p q =
    trans (sym (⊗-identityˡ (r p q))) (trans (cong (λ z → z ⊗ (r p q)) (sym b1)) (sym (scale p q)))

--------------------------------------------------------------------------------
-- 5. 与坐标判据的桥（MatrixEnum27 的 mk 写法）
--------------------------------------------------------------------------------

-- nzB 的读法
nzB-true→≢0 : ∀ d → nzB d ≡ true → d ≢ T₀
nzB-true→≢0 T₀ ()
nzB-true→≢0 T₁ h = λ ()
nzB-true→≢0 T₂ h = λ ()

≢0→nzB-true : ∀ d → d ≢ T₀ → nzB d ≡ true
≢0→nzB-true T₀ ne = ⊥-elim (ne refl)
≢0→nzB-true T₁ ne = refl
≢0→nzB-true T₂ ne = refl

-- lin₂ a b I₃ (mk T₀ q r s t u v w x) 与 MatrixEnum27.span-IN a b q r s t u v w x 逐位相同
--   （9 个位置各一条整系数环恒等式）
lin₂-I-mk : ∀ a b q r s t u v w x φ ψ →
            lin₂ a b I₃ (mk T₀ q r s t u v w x) φ ψ ≡ span-IN a b q r s t u v w x φ ψ
lin₂-I-mk a b q r s t u v w x fzero fzero =
  TritSolver.solve 2 (λ α β → (α :* conₜ T₁) :+ (β :* conₜ T₀) := α :+ (β :* conₜ T₀)) refl a b
lin₂-I-mk a b q r s t u v w x fzero (fsuc fzero) =
  TritSolver.solve 3 (λ α β ϱ → (α :* conₜ T₀) :+ (β :* ϱ) := β :* ϱ) refl a b q
lin₂-I-mk a b q r s t u v w x fzero (fsuc (fsuc fzero)) =
  TritSolver.solve 3 (λ α β ϱ → (α :* conₜ T₀) :+ (β :* ϱ) := β :* ϱ) refl a b r
lin₂-I-mk a b q r s t u v w x (fsuc fzero) fzero =
  TritSolver.solve 3 (λ α β ϱ → (α :* conₜ T₀) :+ (β :* ϱ) := β :* ϱ) refl a b s
lin₂-I-mk a b q r s t u v w x (fsuc fzero) (fsuc fzero) =
  TritSolver.solve 3 (λ α β ϱ → (α :* conₜ T₁) :+ (β :* ϱ) := α :+ (β :* ϱ)) refl a b t
lin₂-I-mk a b q r s t u v w x (fsuc fzero) (fsuc (fsuc fzero)) =
  TritSolver.solve 3 (λ α β ϱ → (α :* conₜ T₀) :+ (β :* ϱ) := β :* ϱ) refl a b u
lin₂-I-mk a b q r s t u v w x (fsuc (fsuc fzero)) fzero =
  TritSolver.solve 3 (λ α β ϱ → (α :* conₜ T₀) :+ (β :* ϱ) := β :* ϱ) refl a b v
lin₂-I-mk a b q r s t u v w x (fsuc (fsuc fzero)) (fsuc fzero) =
  TritSolver.solve 3 (λ α β ϱ → (α :* conₜ T₀) :+ (β :* ϱ) := β :* ϱ) refl a b w
lin₂-I-mk a b q r s t u v w x (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) =
  TritSolver.solve 3 (λ α β ϱ → (α :* conₜ T₁) :+ (β :* ϱ) := α :+ (β :* ϱ)) refl a b x

-- 两种写法的行列式相同
det-I-mk : ∀ a b q r s t u v w x →
           det₃ (lin₂ a b I₃ (mk T₀ q r s t u v w x)) ≡ det₃ (span-IN a b q r s t u v w x)
det-I-mk a b q r s t u v w x = det₃-ext (lin₂-I-mk a b q r s t u v w x)

-- allInv-IN 的 8 个参数对，按它定义里的次序
pairs₈ : List (Trit × Trit)
pairs₈ = (T₁ , T₀) ∷ (T₁ , T₁) ∷ (T₁ , T₂) ∷ (T₂ , T₀) ∷ (T₂ , T₁) ∷ (T₂ , T₂) ∷ (T₀ , T₁) ∷ ((T₀ , T₂) ∷ [])

-- 参数 (a , b) 的行列式判据
allInv-at : Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Bool
allInv-at q r s t u v w x a b = nzB (det₃ (span-IN a b q r s t u v w x))

-- allInv-IN 就是「表里每个参数的判据 ∧ true」的折叠（只差末尾的「∧ true」）
allInv-fold : ∀ q r s t u v w x →
              foldr (λ ab acc → (allInv-at q r s t u v w x (proj₁ ab) (proj₂ ab)) ∧ acc) true pairs₈ ≡
              allInv-IN q r s t u v w x
allInv-fold q r s t u v w x =
  cong (λ z → (allInv-at q r s t u v w x T₁ T₀) ∧ z)
    (cong (λ z → (allInv-at q r s t u v w x T₁ T₁) ∧ z)
      (cong (λ z → (allInv-at q r s t u v w x T₁ T₂) ∧ z)
        (cong (λ z → (allInv-at q r s t u v w x T₂ T₀) ∧ z)
          (cong (λ z → (allInv-at q r s t u v w x T₂ T₁) ∧ z)
            (cong (λ z → (allInv-at q r s t u v w x T₂ T₂) ∧ z)
              (cong (λ z → (allInv-at q r s t u v w x T₀ T₁) ∧ z)
                (∧-identityʳ (allInv-at q r s t u v w x T₀ T₂))))))))

-- 折叠式为 true ⇒ 表里每个元素的判据为 true（对表归纳）
foldr-∧-∈ : ∀ {A : Set} (f : A → Bool) (l : List A) (z : A) →
            z ∈ l → foldr (λ y acc → f y ∧ acc) true l ≡ true → f z ≡ true
foldr-∧-∈ f [] z ()
foldr-∧-∈ f (y ∷ l) z (here refl) h = ∧-keepˡ _ _ h
foldr-∧-∈ f (y ∷ l) z (there m) h = foldr-∧-∈ f l z m (∧-keepʳ _ _ h)

-- 表里每个元素的判据为 true ⇒ 折叠式为 true（对表归纳）
foldr-∧-all : ∀ {A : Set} (f : A → Bool) (l : List A) → (∀ z → z ∈ l → f z ≡ true) →
              foldr (λ y acc → f y ∧ acc) true l ≡ true
foldr-∧-all f [] all = refl
foldr-∧-all f (y ∷ l) all =
  cong₂ _∧_ (all y (here refl)) (foldr-∧-all f l (λ z m → all z (there m)))

-- 坐标判据说某个 (a , b) 的行列式非零，而矩阵判据说它为零：矛盾
allInv-kill : ∀ q r s t u v w x a b → nzB (det₃ (span-IN a b q r s t u v w x)) ≡ true →
              det₃ (lin₂ a b I₃ (mk T₀ q r s t u v w x)) ≡ T₀ → a ≡ T₀ × b ≡ T₀
allInv-kill q r s t u v w x a b c d0 =
  ⊥-elim (nzB-true→≢0 (det₃ (span-IN a b q r s t u v w x)) c
                       (trans (sym (det-I-mk a b q r s t u v w x)) d0))

-- ★ allInv-IN ⇒ GoodPair：表里 8 个非零参数 (a , b) 的行列式都非零，
--   所以行列式为零时参数只能是 (0 , 0)
allInv→GoodPair : ∀ q r s t u v w x → allInv-IN q r s t u v w x ≡ true →
                  GoodPair I₃ (mk T₀ q r s t u v w x)
allInv→GoodPair q r s t u v w x h T₀ T₀ d0 = refl , refl
allInv→GoodPair q r s t u v w x h T₁ T₀ d0 =
  allInv-kill q r s t u v w x T₁ T₀
    (foldr-∧-∈ (λ ab → allInv-at q r s t u v w x (proj₁ ab) (proj₂ ab)) pairs₈ (T₁ , T₀) (here refl)
      (trans (allInv-fold q r s t u v w x) h)) d0
allInv→GoodPair q r s t u v w x h T₁ T₁ d0 =
  allInv-kill q r s t u v w x T₁ T₁
    (foldr-∧-∈ (λ ab → allInv-at q r s t u v w x (proj₁ ab) (proj₂ ab)) pairs₈ (T₁ , T₁) (there (here refl))
      (trans (allInv-fold q r s t u v w x) h)) d0
allInv→GoodPair q r s t u v w x h T₁ T₂ d0 =
  allInv-kill q r s t u v w x T₁ T₂
    (foldr-∧-∈ (λ ab → allInv-at q r s t u v w x (proj₁ ab) (proj₂ ab)) pairs₈ (T₁ , T₂) (there (there (here refl)))
      (trans (allInv-fold q r s t u v w x) h)) d0
allInv→GoodPair q r s t u v w x h T₂ T₀ d0 =
  allInv-kill q r s t u v w x T₂ T₀
    (foldr-∧-∈ (λ ab → allInv-at q r s t u v w x (proj₁ ab) (proj₂ ab)) pairs₈ (T₂ , T₀) (there (there (there (here refl))))
      (trans (allInv-fold q r s t u v w x) h)) d0
allInv→GoodPair q r s t u v w x h T₂ T₁ d0 =
  allInv-kill q r s t u v w x T₂ T₁
    (foldr-∧-∈ (λ ab → allInv-at q r s t u v w x (proj₁ ab) (proj₂ ab)) pairs₈ (T₂ , T₁) (there (there (there (there (here refl)))))
      (trans (allInv-fold q r s t u v w x) h)) d0
allInv→GoodPair q r s t u v w x h T₂ T₂ d0 =
  allInv-kill q r s t u v w x T₂ T₂
    (foldr-∧-∈ (λ ab → allInv-at q r s t u v w x (proj₁ ab) (proj₂ ab)) pairs₈ (T₂ , T₂) (there (there (there (there (there (here refl))))))
      (trans (allInv-fold q r s t u v w x) h)) d0
allInv→GoodPair q r s t u v w x h T₀ T₁ d0 =
  allInv-kill q r s t u v w x T₀ T₁
    (foldr-∧-∈ (λ ab → allInv-at q r s t u v w x (proj₁ ab) (proj₂ ab)) pairs₈ (T₀ , T₁) (there (there (there (there (there (there (here refl)))))))
      (trans (allInv-fold q r s t u v w x) h)) d0
allInv→GoodPair q r s t u v w x h T₀ T₂ d0 =
  allInv-kill q r s t u v w x T₀ T₂
    (foldr-∧-∈ (λ ab → allInv-at q r s t u v w x (proj₁ ab) (proj₂ ab)) pairs₈ (T₀ , T₂) (there (there (there (there (there (there (there (here refl))))))))
      (trans (allInv-fold q r s t u v w x) h)) d0

-- 表里的参数有一个分量非零 ⇒ 它的行列式非零
allInv-nz : ∀ q r s t u v w x → GoodPair I₃ (mk T₀ q r s t u v w x) →
            ∀ z → z ∈ pairs₈ → allInv-at q r s t u v w x (proj₁ z) (proj₂ z) ≡ true
allInv-nz q r s t u v w x g .(T₁ , T₀) (here refl) =
  ≢0→nzB-true (det₃ (span-IN T₁ T₀ q r s t u v w x))
    (λ z → T₁≢T₀ (proj₁ (g T₁ T₀ (trans (det-I-mk T₁ T₀ q r s t u v w x) z))))
allInv-nz q r s t u v w x g .(T₁ , T₁) (there (here refl)) =
  ≢0→nzB-true (det₃ (span-IN T₁ T₁ q r s t u v w x))
    (λ z → T₁≢T₀ (proj₁ (g T₁ T₁ (trans (det-I-mk T₁ T₁ q r s t u v w x) z))))
allInv-nz q r s t u v w x g .(T₁ , T₂) (there (there (here refl))) =
  ≢0→nzB-true (det₃ (span-IN T₁ T₂ q r s t u v w x))
    (λ z → T₁≢T₀ (proj₁ (g T₁ T₂ (trans (det-I-mk T₁ T₂ q r s t u v w x) z))))
allInv-nz q r s t u v w x g .(T₂ , T₀) (there (there (there (here refl)))) =
  ≢0→nzB-true (det₃ (span-IN T₂ T₀ q r s t u v w x))
    (λ z → T₂≢T₀ (proj₁ (g T₂ T₀ (trans (det-I-mk T₂ T₀ q r s t u v w x) z))))
allInv-nz q r s t u v w x g .(T₂ , T₁) (there (there (there (there (here refl))))) =
  ≢0→nzB-true (det₃ (span-IN T₂ T₁ q r s t u v w x))
    (λ z → T₂≢T₀ (proj₁ (g T₂ T₁ (trans (det-I-mk T₂ T₁ q r s t u v w x) z))))
allInv-nz q r s t u v w x g .(T₂ , T₂) (there (there (there (there (there (here refl)))))) =
  ≢0→nzB-true (det₃ (span-IN T₂ T₂ q r s t u v w x))
    (λ z → T₂≢T₀ (proj₁ (g T₂ T₂ (trans (det-I-mk T₂ T₂ q r s t u v w x) z))))
allInv-nz q r s t u v w x g .(T₀ , T₁) (there (there (there (there (there (there (here refl))))))) =
  ≢0→nzB-true (det₃ (span-IN T₀ T₁ q r s t u v w x))
    (λ z → T₁≢T₀ (proj₂ (g T₀ T₁ (trans (det-I-mk T₀ T₁ q r s t u v w x) z))))
allInv-nz q r s t u v w x g .(T₀ , T₂) (there (there (there (there (there (there (there (here refl)))))))) =
  ≢0→nzB-true (det₃ (span-IN T₀ T₂ q r s t u v w x))
    (λ z → T₂≢T₀ (proj₂ (g T₀ T₂ (trans (det-I-mk T₀ T₂ q r s t u v w x) z))))

-- ★ GoodPair ⇒ allInv-IN：8 个非零参数 (a , b) 的行列式都非零
GoodPair→allInv : ∀ q r s t u v w x → GoodPair I₃ (mk T₀ q r s t u v w x) →
                  allInv-IN q r s t u v w x ≡ true
GoodPair→allInv q r s t u v w x g =
  trans (sym (allInv-fold q r s t u v w x))
        (foldr-∧-all (λ ab → allInv-at q r s t u v w x (proj₁ ab) (proj₂ ab)) pairs₈
                     (allInv-nz q r s t u v w x g))

-- ★ 无特征值 ⇒ GoodPair（中间经过 PlaneEig27.allInv-IN≡noEig 的全枚举）
noEig→GoodPair : ∀ q r s t u v w x → noEig T₀ q r s t u v w x ≡ true →
                 GoodPair I₃ (mk T₀ q r s t u v w x)
noEig→GoodPair q r s t u v w x h =
  allInv→GoodPair q r s t u v w x (trans (allInv-IN≡noEig q r s t u v w x) h)

GoodPair→noEig : ∀ q r s t u v w x → GoodPair I₃ (mk T₀ q r s t u v w x) →
                 noEig T₀ q r s t u v w x ≡ true
GoodPair→noEig q r s t u v w x g =
  trans (sym (allInv-IN≡noEig q r s t u v w x)) (GoodPair→allInv q r s t u v w x g)

-- mk T₀ q r s t u v w x 的 8 个坐标正是 q r s t u v w x
coords₈-mk : ∀ q r s t u v w x →
             coords₈ (mk T₀ q r s t u v w x) ≡ (q ∷ r ∷ s ∷ t ∷ u ∷ v ∷ w ∷ x ∷ [])
coords₈-mk q r s t u v w x = refl

-- 矩阵写法的判据在 mk T₀ 上就是 MatrixEnum27 的坐标判据
canonRepᵐ-mk : ∀ q r s t u v w x →
               canonRepᵐ (mk T₀ q r s t u v w x) ≡ canonRep q r s t u v w x
canonRepᵐ-mk q r s t u v w x =
  trans (cong (λ l → (T₀ ≡ₜᵇ T₀) ∧ isOne (firstNonZero l)) (coords₈-mk q r s t u v w x)) refl

-- ★ goodRep 的坐标给出规范代表元：canonRepᵐ 为 true 且过 I 的平面全可逆
goodRep→canonᵐ : ∀ q r s t u v w x → goodRep q r s t u v w x ≡ true →
                 (canonRepᵐ (mk T₀ q r s t u v w x) ≡ true) ×
                 GoodPair I₃ (mk T₀ q r s t u v w x)
goodRep→canonᵐ q r s t u v w x h =
  (trans (canonRepᵐ-mk q r s t u v w x) (∧-keepˡ (canonRep q r s t u v w x) (allInv-IN q r s t u v w x) h)) ,
  (allInv→GoodPair q r s t u v w x (∧-keepʳ (canonRep q r s t u v w x) (allInv-IN q r s t u v w x) h))

-- r₁₁ = 0 时，mk T₀ (r 的 8 个坐标) 与 r 逐位相同
mk-coords : ∀ (r : Mat₃) → r fzero fzero ≡ T₀ → ∀ φ ψ →
            (mk T₀ (r fzero (fsuc fzero)) (r fzero (fsuc (fsuc fzero))) (r (fsuc fzero) fzero)
                  (r (fsuc fzero) (fsuc fzero)) (r (fsuc fzero) (fsuc (fsuc fzero)))
                  (r (fsuc (fsuc fzero)) fzero) (r (fsuc (fsuc fzero)) (fsuc fzero))
                  (r (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))) φ ψ ≡ r φ ψ
mk-coords r h fzero fzero = sym h
mk-coords r h fzero (fsuc fzero) = refl
mk-coords r h fzero (fsuc (fsuc fzero)) = refl
mk-coords r h (fsuc fzero) fzero = refl
mk-coords r h (fsuc fzero) (fsuc fzero) = refl
mk-coords r h (fsuc fzero) (fsuc (fsuc fzero)) = refl
mk-coords r h (fsuc (fsuc fzero)) fzero = refl
mk-coords r h (fsuc (fsuc fzero)) (fsuc fzero) = refl
mk-coords r h (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- ★ 规范代表元（矩阵写法）的 8 个坐标满足坐标判据 goodRep
goodRepᵐ-of : ∀ r → canonRepᵐ r ≡ true → GoodPair I₃ r →
              goodRep (r fzero (fsuc fzero)) (r fzero (fsuc (fsuc fzero))) (r (fsuc fzero) fzero)
                      (r (fsuc fzero) (fsuc fzero)) (r (fsuc fzero) (fsuc (fsuc fzero)))
                      (r (fsuc (fsuc fzero)) fzero) (r (fsuc (fsuc fzero)) (fsuc fzero))
                      (r (fsuc (fsuc fzero)) (fsuc (fsuc fzero))) ≡ true
goodRepᵐ-of r cr g =
  trans (cong₂ _∧_ (∧-keepʳ (r fzero fzero ≡ₜᵇ T₀) (isOne (firstNonZero (coords₈ r))) cr)
                   (GoodPair→allInv (r fzero (fsuc fzero)) (r fzero (fsuc (fsuc fzero)))
                     (r (fsuc fzero) fzero) (r (fsuc fzero) (fsuc fzero))
                     (r (fsuc fzero) (fsuc (fsuc fzero))) (r (fsuc (fsuc fzero)) fzero)
                     (r (fsuc (fsuc fzero)) (fsuc fzero)) (r (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))
                     g′))
        refl
  where
  r-00 : r fzero fzero ≡ T₀
  r-00 = canonRepᵐ-00 r cr

  -- span{I, r} = span{I, mk T₀ (坐标)}，全可逆随之过去
  g′ : GoodPair I₃ (mk T₀ (r fzero (fsuc fzero)) (r fzero (fsuc (fsuc fzero))) (r (fsuc fzero) fzero)
                         (r (fsuc fzero) (fsuc fzero)) (r (fsuc fzero) (fsuc (fsuc fzero)))
                         (r (fsuc (fsuc fzero)) fzero) (r (fsuc (fsuc fzero)) (fsuc fzero))
                         (r (fsuc (fsuc fzero)) (fsuc (fsuc fzero))))
  g′ = SamePlane→GoodPair I₃ r I₃
         (mk T₀ (r fzero (fsuc fzero)) (r fzero (fsuc (fsuc fzero))) (r (fsuc fzero) fzero)
               (r (fsuc fzero) (fsuc fzero)) (r (fsuc fzero) (fsuc (fsuc fzero)))
               (r (fsuc (fsuc fzero)) fzero) (r (fsuc (fsuc fzero)) (fsuc fzero))
               (r (fsuc (fsuc fzero)) (fsuc (fsuc fzero))))
         (SamePlane-gen-eq I₃ r
            (mk T₀ (r fzero (fsuc fzero)) (r fzero (fsuc (fsuc fzero))) (r (fsuc fzero) fzero)
                  (r (fsuc fzero) (fsuc fzero)) (r (fsuc fzero) (fsuc (fsuc fzero)))
                  (r (fsuc (fsuc fzero)) fzero) (r (fsuc (fsuc fzero)) (fsuc fzero))
                  (r (fsuc (fsuc fzero)) (fsuc (fsuc fzero))))
            (λ φ ψ → sym (mk-coords r r-00 φ ψ)))
         g

-- ★ 坐标写法的唯一性：两个 goodRep 的坐标张成同一过 I 的平面 ⇒ 8 个坐标逐个相等
canon-uni-coords : ∀ q r s t u v w x q′ r′ s′ t′ u′ v′ w′ x′ →
                   goodRep q r s t u v w x ≡ true → goodRep q′ r′ s′ t′ u′ v′ w′ x′ ≡ true →
                   SamePlane I₃ (mk T₀ q r s t u v w x) I₃ (mk T₀ q′ r′ s′ t′ u′ v′ w′ x′) →
                   ((q ≡ q′) × (r ≡ r′) × (s ≡ s′) × (t ≡ t′) × (u ≡ u′) × (v ≡ v′) × (w ≡ w′) × x ≡ x′)
canon-uni-coords q r s t u v w x q′ r′ s′ t′ u′ v′ w′ x′ h h′ sp = out
  where
  e : ∀ φ ψ → mk T₀ q r s t u v w x φ ψ ≡ mk T₀ q′ r′ s′ t′ u′ v′ w′ x′ φ ψ
  e = canon-uni (mk T₀ q r s t u v w x) (mk T₀ q′ r′ s′ t′ u′ v′ w′ x′)
        (proj₁ (goodRep→canonᵐ q r s t u v w x h))
        (proj₁ (goodRep→canonᵐ q′ r′ s′ t′ u′ v′ w′ x′ h′)) sp

  out : ((q ≡ q′) × (r ≡ r′) × (s ≡ s′) × (t ≡ t′) × (u ≡ u′) × (v ≡ v′) × (w ≡ w′) × x ≡ x′)
  out =
    ((e fzero (fsuc fzero)) ,
      ((e fzero (fsuc (fsuc fzero))) ,
        ((e (fsuc fzero) fzero) ,
          ((e (fsuc fzero) (fsuc fzero)) ,
            ((e (fsuc fzero) (fsuc (fsuc fzero))) ,
              ((e (fsuc (fsuc fzero)) fzero) ,
                ((e (fsuc (fsuc fzero)) (fsuc fzero)) ,
                  (e (fsuc (fsuc fzero)) (fsuc (fsuc fzero)))
                )
              )
            )
          )
        )
      )
    )

-- ★ 坐标写法的存在性：N − N₁₁·I ≠ 0 且 span{I, N} 全可逆 ⇒
--   有 8 个坐标满足 goodRep，且它们张成的过 I 平面与 span{I, N} 是同一平面
canon-ex-coords : ∀ N → firstNonZero (coords₈ (shrink N)) ≢ T₀ → GoodPair I₃ N →
                  Σ Trit (λ q → Σ Trit (λ r → Σ Trit (λ s → Σ Trit (λ t → Σ Trit (λ u → Σ Trit (λ v → Σ Trit (λ w → Σ Trit (λ x → goodRep q r s t u v w x ≡ true × SamePlane I₃ N I₃ (mk T₀ q r s t u v w x)))))))))
canon-ex-coords N c≠0 g = (c₁ , c₂ , c₃ , c₄ , c₅ , c₆ , c₇ , c₈ , (hgood , hs))
  where
  ex = canon-ex N c≠0 g
  r = proj₁ ex
  r-00 : r fzero fzero ≡ T₀
  r-00 = canonRepᵐ-00 r (proj₁ (proj₂ ex))

  c₁ = r fzero (fsuc fzero)
  c₂ = r fzero (fsuc (fsuc fzero))
  c₃ = r (fsuc fzero) fzero
  c₄ = r (fsuc fzero) (fsuc fzero)
  c₅ = r (fsuc fzero) (fsuc (fsuc fzero))
  c₆ = r (fsuc (fsuc fzero)) fzero
  c₇ = r (fsuc (fsuc fzero)) (fsuc fzero)
  c₈ = r (fsuc (fsuc fzero)) (fsuc (fsuc fzero))

  hgood = goodRepᵐ-of r (proj₁ (proj₂ ex)) (proj₁ (proj₂ (proj₂ ex)))

  -- span{I, N} = span{I, r} = span{I, mk T₀ (坐标)}
  hs : SamePlane I₃ N I₃ (mk T₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈)
  hs = SamePlane-trans I₃ N I₃ r I₃ (mk T₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈)
         (proj₂ (proj₂ (proj₂ ex)))
         (SamePlane-gen-eq I₃ r (mk T₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈) (λ φ ψ → sym (mk-coords r r-00 φ ψ)))

------------------------------------------------------------------------
-- 6. 过 I 的平面（抽象形式）：span{U, V} 里有 I 且全可逆 ⇒ 是 span{I, r}
------------------------------------------------------------------------

-- 下面三条是纯环恒等式（写之前先在 GF(3) 上全枚举核过：3⁵ 与 3³ 组）
solve-ring₁ : ∀ c s t u v → c ⊗ ((s ⊗ u) ⊕ (t ⊗ v)) ≡ ((c ⊗ s) ⊗ u) ⊕ ((c ⊗ t) ⊗ v)
solve-ring₁ c s t u v =
  TritSolver.solve 5 (λ γ σ τ υ φ → γ :* ((σ :* υ) :+ (τ :* φ)) := ((γ :* σ) :* υ) :+ ((γ :* τ) :* φ))
    refl c s t u v

solve-ring₃ : ∀ w u v → (T₁ ⊗ u) ⊕ (w ⊗ v) ≡ u ⊕ (w ⊗ v)
solve-ring₃ w u v =
  TritSolver.solve 3 (λ ω υ φ → (conₜ T₁ :* υ) :+ (ω :* φ) := υ :+ (ω :* φ)) refl w u v

solve-ring₄ : ∀ w u v → (u ⊕ (w ⊗ v)) ⊕ (negate w ⊗ v) ≡ u
solve-ring₄ w u v =
  TritSolver.solve 3 (λ ω υ φ → (υ :+ (ω :* φ)) :+ ((:- ω) :* φ) := υ) refl w u v

-- ★ 消元（带假设，不是恒等式）：c·s = 1 且 s·u + t·v = i ⇒ u = c·i − (c·t)·v
--   两边乘 c，把 c·s 换成 1，再把 (c·t)·v 挪到右边
solve₁ : ∀ s t u v i c → c ⊗ s ≡ T₁ → (s ⊗ u) ⊕ (t ⊗ v) ≡ i →
         u ≡ (c ⊗ i) ⊕ (negate (c ⊗ t) ⊗ v)
solve₁ s t u v i c k h =
  trans (sym (solve-ring₄ (c ⊗ t) u v))
       (cong (λ z → z ⊕ (negate (c ⊗ t) ⊗ v)) stepC)
  where
  stepA : ((c ⊗ s) ⊗ u) ⊕ ((c ⊗ t) ⊗ v) ≡ c ⊗ i
  stepA = trans (sym (solve-ring₁ c s t u v)) (cong (λ z → c ⊗ z) h)

  stepB : (T₁ ⊗ u) ⊕ ((c ⊗ t) ⊗ v) ≡ c ⊗ i
  stepB = subst (λ z → (z ⊗ u) ⊕ ((c ⊗ t) ⊗ v) ≡ c ⊗ i) k stepA

  stepC : u ⊕ ((c ⊗ t) ⊗ v) ≡ c ⊗ i
  stepC = trans (sym (solve-ring₃ (c ⊗ t) u v)) stepB

-- 对调两个未知元：c·t = 1 且 s·u + t·v = i ⇒ v = c·i − (c·s)·u
solve₂ : ∀ s t u v i c → c ⊗ t ≡ T₁ → (s ⊗ u) ⊕ (t ⊗ v) ≡ i →
         v ≡ (c ⊗ i) ⊕ (negate (c ⊗ s) ⊗ u)
solve₂ s t u v i c k h = solve₁ t s v u i c k (trans (sym (⊕-comm (s ⊗ u) (t ⊗ v))) h)

-- N = N₁₁·I + shrink N
shrink-split : ∀ N p q → ((N fzero fzero) ⊗ (I₃ p q)) ⊕ (shrink N p q) ≡ N p q
shrink-split N p q =
  TritSolver.solve 3 (λ ν χ υ → (ν :* χ) :+ (((:- ν) :* χ) :+ (conₜ T₁ :* υ)) := υ)
    refl (N fzero fzero) (I₃ p q) (N p q)

-- 8 个坐标各自在表里
coords₈-in₀ : ∀ N → N fzero (fsuc fzero) ∈ coords₈ N
coords₈-in₀ N = here refl

coords₈-in₁ : ∀ N → N fzero (fsuc (fsuc fzero)) ∈ coords₈ N
coords₈-in₁ N = there (here refl)

coords₈-in₂ : ∀ N → N (fsuc fzero) fzero ∈ coords₈ N
coords₈-in₂ N = there (there (here refl))

coords₈-in₃ : ∀ N → N (fsuc fzero) (fsuc fzero) ∈ coords₈ N
coords₈-in₃ N = there (there (there (here refl)))

coords₈-in₄ : ∀ N → N (fsuc fzero) (fsuc (fsuc fzero)) ∈ coords₈ N
coords₈-in₄ N = there (there (there (there (here refl))))

coords₈-in₅ : ∀ N → N (fsuc (fsuc fzero)) fzero ∈ coords₈ N
coords₈-in₅ N = there (there (there (there (there (here refl)))))

coords₈-in₆ : ∀ N → N (fsuc (fsuc fzero)) (fsuc fzero) ∈ coords₈ N
coords₈-in₆ N = there (there (there (there (there (there (here refl))))))

coords₈-in₇ : ∀ N → N (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) ∈ coords₈ N
coords₈-in₇ N = there (there (there (there (there (there (there (here refl)))))))

-- 首个非零分量为 0 ⇒ 表里每个元素都是 0
fnz∈ : ∀ (l : List Trit) x → firstNonZero l ≡ T₀ → x ∈ l → x ≡ T₀
fnz∈ [] x h ()
fnz∈ (T₀ ∷ l) x h (here refl) = refl
fnz∈ (T₀ ∷ l) x h (there m) = fnz∈ l x h m
fnz∈ (T₁ ∷ l) x h m = ⊥-elim (T₁≢T₀ h)
fnz∈ (T₂ ∷ l) x h m = ⊥-elim (T₂≢T₀ h)

-- 8 个坐标全是 0、(1 , 1) 位也是 0 ⇒ 零矩阵
coords₈-all0 : ∀ M → firstNonZero (coords₈ M) ≡ T₀ → M fzero fzero ≡ T₀ → ∀ p q → M p q ≡ T₀
coords₈-all0 M h h00 fzero fzero = h00
coords₈-all0 M h h00 fzero (fsuc fzero) = fnz∈ (coords₈ M) _ h (coords₈-in₀ M)
coords₈-all0 M h h00 fzero (fsuc (fsuc fzero)) = fnz∈ (coords₈ M) _ h (coords₈-in₁ M)
coords₈-all0 M h h00 (fsuc fzero) fzero = fnz∈ (coords₈ M) _ h (coords₈-in₂ M)
coords₈-all0 M h h00 (fsuc fzero) (fsuc fzero) = fnz∈ (coords₈ M) _ h (coords₈-in₃ M)
coords₈-all0 M h h00 (fsuc fzero) (fsuc (fsuc fzero)) = fnz∈ (coords₈ M) _ h (coords₈-in₄ M)
coords₈-all0 M h h00 (fsuc (fsuc fzero)) fzero = fnz∈ (coords₈ M) _ h (coords₈-in₅ M)
coords₈-all0 M h h00 (fsuc (fsuc fzero)) (fsuc fzero) = fnz∈ (coords₈ M) _ h (coords₈-in₆ M)
coords₈-all0 M h h00 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = fnz∈ (coords₈ M) _ h (coords₈-in₇ M)

-- ★ 过 I 的全可逆平面里，N − N₁₁·I 不为零：于是 canon-ex 的前提可以由 GoodPair 推出
good-shrink≠0 : ∀ N → GoodPair I₃ N → firstNonZero (coords₈ (shrink N)) ≢ T₀
good-shrink≠0 N g h = T₁≢T₀ (proj₂ (g (negate (N fzero fzero)) T₁ d0))
  where
  -- 若 8 个坐标全为 0，shrink N（它的 (1 , 1) 位本来就是 0）就是零矩阵，行列式为 0，
  -- 而 1·N + (−N₁₁)·I = shrink N 这个组合的第二个系数是 1，不是 0
  d0 : det₃ (shrink N) ≡ T₀
  d0 = det₃-zero (shrink N) (coords₈-all0 (shrink N) h (shrink-00 N))

-- 平面 = span{I, W}（W 是留下来的生成元）⇒ 平面 = span{I, shrink W}，
-- 再取规范代表元 r ⇒ 平面 = span{I, r}
plane-tail : ∀ U V W → GoodPair U V → SamePlane U V I₃ W →
             Σ Mat₃ (λ r → canonRepᵐ r ≡ true × GoodPair I₃ r × SamePlane U V I₃ r)
plane-tail U V W g same = r , (cr , gr , sp)
  where
  -- W = W₁₁·I + shrink W（T₁ ⊗ (shrink W p q) 卡住，不能靠归约，显式用 ⊗-identityˡ）
  W-in : InPl I₃ (shrink W) W
  W-in = (W fzero fzero , T₁) ,
         (λ p q → trans (cong (λ z → ((W fzero fzero) ⊗ (I₃ p q)) ⊕ z) (⊗-identityˡ (shrink W p q)))
                       (shrink-split W p q))

  -- span{I, W} = span{I, shrink W}
  same′ : SamePlane I₃ W I₃ (shrink W)
  same′ = (λ M m → InPl-comb I₃ (shrink W) I₃ W M (InPl-U I₃ (shrink W)) W-in m) ,
          (λ M m → InPl-comb I₃ W I₃ (shrink W) M (InPl-U I₃ W)
                     (InPl-lin I₃ W (negate (W fzero fzero)) T₁) m)

  sp′ : SamePlane U V I₃ (shrink W)
  sp′ = SamePlane-trans U V I₃ W I₃ (shrink W) same same′

  g′ : GoodPair I₃ (shrink W)
  g′ = SamePlane→GoodPair U V I₃ (shrink W) sp′ g

  -- canon-ex 的前提：shrink (shrink W) 的首个非零分量不为 0（把 good-shrink≠0 用在 shrink W 上）
  c≠0 = good-shrink≠0 (shrink W) g′

  ex = canon-ex (shrink W) c≠0 g′

  r = proj₁ ex
  cr = proj₁ (proj₂ ex)
  gr = proj₁ (proj₂ (proj₂ ex))

  sp = SamePlane-trans U V I₃ (shrink W) I₃ r sp′ (proj₂ (proj₂ (proj₂ ex)))

-- 分支 A：I = s·U + t·V 且 s ≠ 0 ⇒ U = s⁻¹·I − (s⁻¹·t)·V，所以平面 = span{I, V}（留下 V）
plane-with-I-A : ∀ U V s t → s ≢ T₀ → GoodPair U V →
                 (∀ p q → (s ⊗ (U p q)) ⊕ (t ⊗ (V p q)) ≡ I₃ p q) →
                 Σ Mat₃ (λ r → canonRepᵐ r ≡ true × GoodPair I₃ r × SamePlane U V I₃ r)
plane-with-I-A U V s t s≠0 g e = plane-tail U V V g same
  where
  U-in : InPl I₃ V U
  U-in = (trit-inv s , negate (trit-inv s ⊗ t)) ,
         (λ p q → sym (solve₁ s t (U p q) (V p q) (I₃ p q) (trit-inv s)
                              (trit-inv-cancel s s≠0) (e p q)))

  same : SamePlane U V I₃ V
  same = (λ M m → InPl-comb I₃ V U V M U-in (InPl-V I₃ V) m) ,
         (λ M m → InPl-comb U V I₃ V M ((s , t) , e) (InPl-V U V) m)

-- 分支 B：I = t·V 且 t ≠ 0 ⇒ V = t⁻¹·I，所以平面 = span{I, U}（留下 U）
plane-with-I-B : ∀ U V t → t ≢ T₀ → GoodPair U V → (∀ p q → t ⊗ (V p q) ≡ I₃ p q) →
                 Σ Mat₃ (λ r → canonRepᵐ r ≡ true × GoodPair I₃ r × SamePlane U V I₃ r)
plane-with-I-B U V t t≠0 g e = plane-tail U V U g same
  where
  -- I = 0·U + t·V
  mI : InPl U V I₃
  mI = (T₀ , t) , (λ p q → e p q)

  -- V = t⁻¹·I
  V-in : InPl I₃ U V
  V-in = (trit-inv t , negate (trit-inv t ⊗ T₀)) ,
         (λ p q → sym (solve₂ T₀ t (U p q) (V p q) (I₃ p q) (trit-inv t)
                              (trit-inv-cancel t t≠0) (e p q)))

  same : SamePlane U V I₃ U
  same = (λ M m → InPl-comb I₃ U U V M (InPl-V I₃ U) V-in m) ,
         (λ M m → InPl-comb U V I₃ U M mI (InPl-U U V) m)

-- ★ 存在性（抽象形式）：全可逆平面 span{U, V} 里有 I ⇒ 存在规范代表元 r，span{U, V} = span{I, r}
--   I = s·U + t·V：s ≠ 0 走分支 A，s = 0（此时 t ≠ 0）走分支 B
plane-with-I : ∀ U V → GoodPair U V → InPl U V I₃ →
               Σ Mat₃ (λ r → canonRepᵐ r ≡ true × GoodPair I₃ r × SamePlane U V I₃ r)
plane-with-I U V g ((T₀ , t) , e) = plane-with-I-B U V t t≠0 g e
  where
  -- t = 0 会让 I = 0
  t≠0 : t ≢ T₀
  t≠0 refl = T₁≢T₀ (sym (e fzero fzero))

plane-with-I U V g ((T₁ , t) , e) = plane-with-I-A U V T₁ t T₁≢T₀ g e

plane-with-I U V g ((T₂ , t) , e) = plane-with-I-A U V T₂ t T₂≢T₀ g e
