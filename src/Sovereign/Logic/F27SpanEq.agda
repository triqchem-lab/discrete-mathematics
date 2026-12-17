{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.F27SpanEq
-- S(N) = S(rep N)（命题层）与 S(N) 的参数化单射（第②步的 ②-2）。
--
-- 数学背景
--   对没有 F₃ 特征值的 N，F27Gen 给出三条命题层的事实：N 与 N² 落在 S(rep N) 里（N-in-S-rep / N²-in-S-rep），
--   (rep N)² 落在 S(N) 里（R²-in-S-N）；另有一条布尔事实：F27Copies 的判据 span-distinct? N N² 为 true（gen-part2）。
--   本件只用线性，把它们变成两条集合层的命题：
--     · ★★ S⊆rep / rep⊆S：对任意矩阵 M，M 落在 S(N) 里当且仅当 M 落在 S(rep N) 里（库里的 inSpan，M25 的口径）；
--     · ★★ span-inj：S(N) 的参数化是单射——两个参数给出同一个矩阵（9 个位置逐位相等）时，两个参数相同
--       （于是 27 个参数给出 27 个两两不同的成员）。
--   做法：
--     · span-par 对参数是线性的：数乘 span-par-scale、加法 span-par-add、单位参数 span-par-one，
--       三条都是整系数环恒等式，走库里的 TritSolver（RingTheory/TritStdlibRing）；
--     · 嵌套引理 span-par-nest：N、N² 都由 S(R) 的参数给出时，S(N) 的每个成员都由 S(R) 的一个显式参数给出
--       （x·I + y·N + z·N² ↔ x·e + y·s₁ + z·s₂，e = (1,0,0)），六步等式链；
--     · sep-sound：F27Copies 的分桶判据 sep-distinct 为 true 时，被这串取值分开的两个元素相等——对取值串归纳，
--       不靠计算；再用它从 span-distinct? 读出参数化单射。
--   [直觉·未进内核：144 是互不相同的 S(N) 的个数、每份恰含 24 个无特征值元——要等代表元表（②-3）。]
--
-- 诚实边界
--   · 两条 ★★ 都只在「N 无特征值」的前提下成立，前提来自 F27Gen 的全枚举：S⊆rep 用到 N、N² ∈ S(rep N)，
--     rep⊆S 用到 (rep N)² ∈ S(N)，span-inj 用到 span-distinct? N N² ≡ true。
--   · S⊆rep / rep⊆S 说的相等是「对任意 M，落在两边等价」；本件没有把它们打包成等价记录。
--   · 没有用到矩阵乘法的结合律 / 分配律，也没有证明任何一份 S(N) 对乘法封闭。
--
-- 成本读数（2026-12-16，依赖的接口文件已在 _build/ 里）：编译 3 秒（含写接口）。证明全是符号推演，不含枚举；
--   F27Gen 的全枚举只在它自己的模块里算一次，这里只引用。
--
-- 复用（先查后写）：span-par / span-rep-param / all-trit / all-trip / all-pos / _≡ₜᵇ_ / at-most-1 / sep-distinct /
--   span-distinct?（F27Copies）；span-par-read / par-coef / F27-basis / InSpan / InSpan-par / in-span?→InSpan-at /
--   mat≡ᵇ-true / ≡→≡ₜᵇ / T→≡true / ∈-filterᵇ⁺ / lookup-all / all-trit-∈（F27Span）；genN / genN² / genR / genR² /
--   gen-part2 / N-in-S-rep / N²-in-S-rep / R²-in-S-N（F27Gen）；TritSolver（RingTheory/TritStdlibRing）；
--   bool-false-true（TransTable27）；par（Matrix3SubspaceGF3，M38）；∈-map⁻（stdlib Data.List.Membership.Propositional.Properties）。
--   库里另有 sumFin-add / sumFin-scale / sumFin-comb / par-lin（M38）：本件用不到——span-par 是三项显式式子，
--   不是 sumFin。库里没有 sep-distinct 的可靠性引理（sep-sound / span-inj 等名字全库 0 命中）。
-- 0 postulate / 0 hole / 0 REWRITE 规则。
module Sovereign.Logic.F27SpanEq where

open import Data.Bool using (Bool; true; false; if_then_else_; T)
open import Data.List using (List; []; _∷_; map; filterᵇ)
open import Data.Bool.ListAction using (all)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁻)
open import Data.List.Relation.Unary.Any as Any using (Any; here; there)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; _⊕_; _⊗_)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver)
open TritSolver
  using (_:=_; _:+_; _:*_; :-_)
  renaming (con to conₜ)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; I₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (par)
open import Sovereign.Logic.OrbitCount27 using (noEig)
open import Sovereign.Logic.TransTable27 using (bool-false-true)
open import Sovereign.Logic.F27Copies
  using (Trip3; all-trit; all-trip; all-pos; _≡ₜᵇ_; mat≡ᵇ; span-par; span-rep-param;
         at-most-1; sep-distinct; span-distinct?)
open import Sovereign.Logic.F27Span
  using (span-par-read; par-coef; F27-basis; InSpan; InSpan-par; in-span?→InSpan-at; mat≡ᵇ-true;
         ≡→≡ₜᵇ; T→≡true; ∈-filterᵇ⁺; lookup-all; all-trit-∈)
open import Sovereign.Logic.F27Gen
  using (genN; genN²; genR; genR²; gen-part2; N-in-S-rep; N²-in-S-rep; R²-in-S-N)

--------------------------------------------------------------------------------
-- 1. 参数上的坐标运算；span-par 的线性
--------------------------------------------------------------------------------

-- 参数的逐坐标加法与数乘
_⊕ₜ_ : Trip3 → Trip3 → Trip3
(x , y , z) ⊕ₜ (x′ , y′ , z′) = (x ⊕ x′) , (y ⊕ y′) , (z ⊕ z′)

_⊗ₜ_ : Trit → Trip3 → Trip3
k ⊗ₜ (x , y , z) = (k ⊗ x) , (k ⊗ y) , (k ⊗ z)

-- 数乘（整系数环恒等式，7 个变量）
span-par-scale : ∀ N N2 k x y z p q →
                 span-par N N2 (k ⊗ₜ (x , y , z)) p q ≡ k ⊗ (span-par N N2 (x , y , z) p q)
span-par-scale N N2 k x y z p q =
  TritSolver.solve 7 (λ α β γ δ ζ η θ →
      ((α :* β) :* ζ) :+ (((α :* γ) :* η) :+ ((α :* δ) :* θ)) :=
      α :* ((β :* ζ) :+ ((γ :* η) :+ (δ :* θ))))
    refl k x y z (I₃ p q) (N p q) (N2 p q)

-- 加法（9 个变量）
span-par-add : ∀ N N2 x y z x′ y′ z′ p q →
               span-par N N2 ((x , y , z) ⊕ₜ (x′ , y′ , z′)) p q ≡
               (span-par N N2 (x , y , z) p q) ⊕ (span-par N N2 (x′ , y′ , z′) p q)
span-par-add N N2 x y z x′ y′ z′ p q =
  TritSolver.solve 9 (λ α β γ δ ε ζ η θ ι →
      ((α :+ δ) :* η) :+ (((β :+ ε) :* θ) :+ ((γ :+ ζ) :* ι)) :=
      ((α :* η) :+ ((β :* θ) :+ (γ :* ι))) :+ ((δ :* η) :+ ((ε :* θ) :+ (ζ :* ι))))
    refl x y z x′ y′ z′ (I₃ p q) (N p q) (N2 p q)

-- 单位参数给出 I
span-par-one : ∀ N N2 p q → span-par N N2 (T₁ , T₀ , T₀) p q ≡ I₃ p q
span-par-one N N2 p q =
  TritSolver.solve 3 (λ α β γ → (conₜ T₁ :* α) :+ ((conₜ T₀ :* β) :+ (conₜ T₀ :* γ)) := α)
    refl (I₃ p q) (N p q) (N2 p q)

-- 参数是抽象变量时的读法
span-par-scale′ : ∀ N N2 k (s : Trip3) p q →
                  span-par N N2 (k ⊗ₜ s) p q ≡ k ⊗ (span-par N N2 s p q)
span-par-scale′ N N2 k (x , y , z) p q = span-par-scale N N2 k x y z p q

span-par-add′ : ∀ N N2 (s s′ : Trip3) p q →
                span-par N N2 (s ⊕ₜ s′) p q ≡ (span-par N N2 s p q) ⊕ (span-par N N2 s′ p q)
span-par-add′ N N2 (x , y , z) (x′ , y′ , z′) p q = span-par-add N N2 x y z x′ y′ z′ p q

-- ★ 嵌套：N、N² 都由 S(R) 的参数给出 ⟹ S(N) 的每个成员都由 S(R) 的一个显式参数给出
span-par-nest : ∀ N N2 R R2 (s₁ s₂ : Trip3) x y z p q →
                (∀ u v → N u v ≡ span-par R R2 s₁ u v) →
                (∀ u v → N2 u v ≡ span-par R R2 s₂ u v) →
                span-par N N2 (x , y , z) p q ≡
                span-par R R2 ((x ⊗ₜ (T₁ , T₀ , T₀)) ⊕ₜ ((y ⊗ₜ s₁) ⊕ₜ (z ⊗ₜ s₂))) p q
span-par-nest N N2 R R2 s₁ s₂ x y z p q e1 e2 =
  trans step1 (trans step2 (trans step3 (trans step4 (trans step5 step6))))
  where
  e : Trip3
  e = T₁ , T₀ , T₀
  t : Trip3
  t = (y ⊗ₜ s₁) ⊕ₜ (z ⊗ₜ s₂)
  S : Trip3 → Trit
  S s = span-par R R2 s p q
  step1 : (x ⊗ I₃ p q) ⊕ ((y ⊗ N p q) ⊕ (z ⊗ N2 p q)) ≡ (x ⊗ S e) ⊕ ((y ⊗ N p q) ⊕ (z ⊗ N2 p q))
  step1 = cong (λ v → (x ⊗ v) ⊕ ((y ⊗ N p q) ⊕ (z ⊗ N2 p q))) (sym (span-par-one R R2 p q))
  step2 : (x ⊗ S e) ⊕ ((y ⊗ N p q) ⊕ (z ⊗ N2 p q)) ≡ (x ⊗ S e) ⊕ ((y ⊗ S s₁) ⊕ (z ⊗ S s₂))
  step2 = cong (λ v → (x ⊗ S e) ⊕ v) (cong₂ (λ u v → (y ⊗ u) ⊕ (z ⊗ v)) (e1 p q) (e2 p q))
  step3 : (x ⊗ S e) ⊕ ((y ⊗ S s₁) ⊕ (z ⊗ S s₂)) ≡ (x ⊗ S e) ⊕ (S (y ⊗ₜ s₁) ⊕ S (z ⊗ₜ s₂))
  step3 = cong (λ v → (x ⊗ S e) ⊕ v)
            (cong₂ (λ u v → u ⊕ v) (sym (span-par-scale′ R R2 y s₁ p q)) (sym (span-par-scale′ R R2 z s₂ p q)))
  step4 : (x ⊗ S e) ⊕ (S (y ⊗ₜ s₁) ⊕ S (z ⊗ₜ s₂)) ≡ (x ⊗ S e) ⊕ S t
  step4 = cong (λ v → (x ⊗ S e) ⊕ v) (sym (span-par-add′ R R2 (y ⊗ₜ s₁) (z ⊗ₜ s₂) p q))
  step5 : (x ⊗ S e) ⊕ S t ≡ S (x ⊗ₜ e) ⊕ S t
  step5 = cong (λ v → v ⊕ S t) (sym (span-par-scale′ R R2 x e p q))
  step6 : S (x ⊗ₜ e) ⊕ S t ≡ S ((x ⊗ₜ e) ⊕ₜ t)
  step6 = sym (span-par-add′ R R2 (x ⊗ₜ e) t p q)

--------------------------------------------------------------------------------
-- 2. 参数形式的成员；与库里 inSpan 的桥；嵌套
--------------------------------------------------------------------------------

-- M 由 S(N) 的某个参数给出（逐位）
In-S : Mat₃ → Mat₃ → Mat₃ → Set
In-S N N2 M = Σ Trip3 (λ s → ∀ p q → span-par N N2 s p q ≡ M p q)

InSpan→In-S-at : ∀ N N2 M (c : Fin 3 → Trit) →
                 (∀ p q → M p q ≡ par (F27-basis N N2) c p q) → In-S N N2 M
InSpan→In-S-at N N2 M c e =
  (c fzero , c (fsuc fzero) , c (fsuc (fsuc fzero))) ,
  λ p q → trans (span-par-read N N2 (c fzero) (c (fsuc fzero)) (c (fsuc (fsuc fzero))) p q)
                (trans (par-coef N N2 c p q) (sym (e p q)))

InSpan→In-S : ∀ N N2 M → InSpan N N2 M → In-S N N2 M
InSpan→In-S N N2 M m = InSpan→In-S-at N N2 M (proj₁ w) (proj₂ w)
  where
  w = InSpan-par N N2 M m

In-S→InSpan : ∀ N N2 M → In-S N N2 M → InSpan N N2 M
In-S→InSpan N N2 M ((x , y , z) , e) = in-span?→InSpan-at N N2 M x y z e

-- 嵌套（参数形式）
nest : ∀ N N2 R R2 → In-S R R2 N → In-S R R2 N2 → ∀ M → In-S N N2 M → In-S R R2 M
nest N N2 R R2 (s₁ , e₁) (s₂ , e₂) M ((x , y , z) , e) =
  ((x ⊗ₜ (T₁ , T₀ , T₀)) ⊕ₜ ((y ⊗ₜ s₁) ⊕ₜ (z ⊗ₜ s₂))) ,
  λ p q → trans (sym (span-par-nest N N2 R R2 s₁ s₂ x y z p q
                                   (λ u v → sym (e₁ u v)) (λ u v → sym (e₂ u v)))) (e p q)

-- ★ 嵌套（库里 inSpan 的说法）：R 的张成里有 N 与 N² ⟹ S(N) ⊆ S(R)
InSpan-nest : ∀ N N2 R R2 → InSpan R R2 N → InSpan R R2 N2 → ∀ M → InSpan N N2 M → InSpan R R2 M
InSpan-nest N N2 R R2 n n2 M m =
  In-S→InSpan R R2 M
    (nest N N2 R R2 (InSpan→In-S R R2 N n) (InSpan→In-S R R2 N2 n2) M (InSpan→In-S N N2 M m))

--------------------------------------------------------------------------------
-- 3. 对全部无特征值的 N：S(N) = S(rep N)
--------------------------------------------------------------------------------

-- rep N 自己是 S(N) 的成员（按定义）
rep-in-S : ∀ a b c d e f g h i →
           In-S (genN a b c d e f g h i) (genN² a b c d e f g h i) (genR a b c d e f g h i)
rep-in-S a b c d e f g h i =
  (span-rep-param (genN a b c d e f g h i) (genN² a b c d e f g h i)) , (λ p q → refl)

-- ★★ S(N) ⊆ S(rep N)
S⊆rep : ∀ a b c d e f g h i → noEig a b c d e f g h i ≡ true →
        ∀ M → InSpan (genN a b c d e f g h i) (genN² a b c d e f g h i) M →
        InSpan (genR a b c d e f g h i) (genR² a b c d e f g h i) M
S⊆rep a b c d e f g h i nxe M m =
  InSpan-nest (genN a b c d e f g h i) (genN² a b c d e f g h i)
              (genR a b c d e f g h i) (genR² a b c d e f g h i)
              (N-in-S-rep a b c d e f g h i nxe) (N²-in-S-rep a b c d e f g h i nxe) M m

-- ★★ S(rep N) ⊆ S(N)
rep⊆S : ∀ a b c d e f g h i → noEig a b c d e f g h i ≡ true →
        ∀ M → InSpan (genR a b c d e f g h i) (genR² a b c d e f g h i) M →
        InSpan (genN a b c d e f g h i) (genN² a b c d e f g h i) M
rep⊆S a b c d e f g h i nxe M m =
  InSpan-nest (genR a b c d e f g h i) (genR² a b c d e f g h i)
              (genN a b c d e f g h i) (genN² a b c d e f g h i)
              (In-S→InSpan (genN a b c d e f g h i) (genN² a b c d e f g h i)
                           (genR a b c d e f g h i) (rep-in-S a b c d e f g h i))
              (R²-in-S-N a b c d e f g h i nxe) M m

--------------------------------------------------------------------------------
-- 4. sep-distinct 的可靠性；参数化单射
--------------------------------------------------------------------------------

∉[] : {A : Set} → {x : A} → x ∈ [] → ⊥
∉[] ()

-- 桶里至多一个元素：两个成员相等
at-most-1-eq : {A : Set} → (l : List A) → at-most-1 l ≡ true → ∀ x y → x ∈ l → y ∈ l → x ≡ y
at-most-1-eq [] h x y x∈ y∈ = ⊥-elim (∉[] x∈)
at-most-1-eq (x₀ ∷ []) h .x₀ .x₀ (here refl) (here refl) = refl
at-most-1-eq (x₀ ∷ []) h x y (there x∈) y∈ = ⊥-elim (∉[] x∈)
at-most-1-eq (x₀ ∷ []) h x y x∈ (there y∈) = ⊥-elim (∉[] y∈)
at-most-1-eq (x₀ ∷ y₀ ∷ l) h x y x∈ y∈ = ⊥-elim (bool-false-true h)

-- 表头一个取值函数的情形（递归假设以参数传入）
sep-sound-cons : {A : Set} → (k : A → Trit) (ks : List (A → Trit)) (l : List A) (b : Bool) →
                 at-most-1 l ≡ b →
                 (if b then true else all (λ v → sep-distinct ks (filterᵇ (λ s → k s ≡ₜᵇ v) l)) all-trit) ≡ true →
                 (∀ l′ → sep-distinct ks l′ ≡ true →
                  ∀ x y → x ∈ l′ → y ∈ l′ → (∀ k′ → k′ ∈ ks → k′ x ≡ k′ y) → x ≡ y) →
                 ∀ x y → x ∈ l → y ∈ l → (∀ k′ → k′ ∈ k ∷ ks → k′ x ≡ k′ y) → x ≡ y
sep-sound-cons k ks l true eq h rec x y x∈ y∈ hyp = at-most-1-eq l eq x y x∈ y∈
sep-sound-cons k ks l false eq h rec x y x∈ y∈ hyp =
  rec (filterᵇ (λ s → k s ≡ₜᵇ k x) l)
      (T→≡true (lookup-all (λ v → sep-distinct ks (filterᵇ (λ s → k s ≡ₜᵇ v) l)) all-trit h (k x) (all-trit-∈ (k x))))
      x y
      (∈-filterᵇ⁺ (λ s → k s ≡ₜᵇ k x) l (≡→≡ₜᵇ (k x) (k x) refl) x∈)
      (∈-filterᵇ⁺ (λ s → k s ≡ₜᵇ k x) l (≡→≡ₜᵇ (k y) (k x) (sym (hyp k (here refl)))) y∈)
      (λ k′ k′∈ → hyp k′ (there k′∈))

-- ★ sep-distinct 为 true ⟹ 被这串取值分开的两个元素相等（对取值串归纳）
sep-sound : {A : Set} → (ks : List (A → Trit)) (l : List A) → sep-distinct ks l ≡ true →
            ∀ x y → x ∈ l → y ∈ l → (∀ k → k ∈ ks → k x ≡ k y) → x ≡ y
sep-sound [] l h x y x∈ y∈ hyp = at-most-1-eq l h x y x∈ y∈
sep-sound (k ∷ ks) l h x y x∈ y∈ hyp =
  sep-sound-cons k ks l (at-most-1 l) refl h (sep-sound ks) x y x∈ y∈ hyp

-- 取值串里的一个成员是某个位置上的读数
key-pos : ∀ N N2 (k : Trip3 → Trit) →
          k ∈ map (λ p s → span-par N N2 s (proj₁ p) (proj₂ p)) all-pos →
          Σ (Fin 3 × Fin 3) (λ p → p ∈ all-pos × (∀ s → k s ≡ span-par N N2 s (proj₁ p) (proj₂ p)))
key-pos N N2 k k∈ = proj₁ w , proj₁ (proj₂ w) , (λ s → cong (λ u → u s) (proj₂ (proj₂ w)))
  where
  w = ∈-map⁻ (λ p s → span-par N N2 s (proj₁ p) (proj₂ p)) k∈

-- 任一取值（某个位置上的读数）在逐位相等的两个参数上取值相同
key-eq : ∀ N N2 (k : Trip3 → Trit) →
         k ∈ map (λ p s → span-par N N2 s (proj₁ p) (proj₂ p)) all-pos →
         ∀ s s′ → (∀ p q → span-par N N2 s p q ≡ span-par N N2 s′ p q) → k s ≡ k s′
key-eq N N2 k k∈ s s′ e = trans (keq s) (trans (e (proj₁ pos) (proj₂ pos)) (sym (keq s′)))
  where
  pos = proj₁ (key-pos N N2 k k∈)
  keq = proj₂ (proj₂ (key-pos N N2 k k∈))

-- ★ span-distinct? 为 true ⟹ 参数化单射
span-par-inj : ∀ N N2 → span-distinct? N N2 ≡ true →
               ∀ s s′ → s ∈ all-trip → s′ ∈ all-trip →
               (∀ p q → span-par N N2 s p q ≡ span-par N N2 s′ p q) → s ≡ s′
span-par-inj N N2 h s s′ s∈ s′∈ e =
  sep-sound (map (λ p s₀ → span-par N N2 s₀ (proj₁ p) (proj₂ p)) all-pos) all-trip h s s′ s∈ s′∈
    (λ k k∈ → key-eq N N2 k k∈ s s′ e)

-- ★★ 对全部无特征值的 N：参数化单射
span-inj : ∀ a b c d e f g h i → noEig a b c d e f g h i ≡ true →
           ∀ s s′ → s ∈ all-trip → s′ ∈ all-trip →
           (∀ p q → span-par (genN a b c d e f g h i) (genN² a b c d e f g h i) s p q ≡
                    span-par (genN a b c d e f g h i) (genN² a b c d e f g h i) s′ p q) →
           s ≡ s′
span-inj a b c d e f g h i nxe s s′ s∈ s′∈ eq =
  span-par-inj (genN a b c d e f g h i) (genN² a b c d e f g h i)
               (gen-part2 a b c d e f g h i nxe) s s′ s∈ s′∈ eq

--------------------------------------------------------------------------------
-- 5. 判据形式的读法
--------------------------------------------------------------------------------

-- 整矩阵判据 mat≡ᵇ 为 true 时同样得到参数相同
span-injᵇ : ∀ a b c d e f g h i → noEig a b c d e f g h i ≡ true →
            ∀ s s′ → s ∈ all-trip → s′ ∈ all-trip →
            mat≡ᵇ (span-par (genN a b c d e f g h i) (genN² a b c d e f g h i) s)
                  (span-par (genN a b c d e f g h i) (genN² a b c d e f g h i) s′) ≡ true →
            s ≡ s′
span-injᵇ a b c d e f g h i nxe s s′ s∈ s′∈ eq =
  span-inj a b c d e f g h i nxe s s′ s∈ s′∈
    (mat≡ᵇ-true _ _ eq)
