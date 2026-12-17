{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.F27Span
-- F27Copies 的命题层（第一步）：把布尔判据接到库里的通用件上，再把 M40 那一份的乘法封闭、
-- 交换、求逆从布尔等式读成命题。
--
-- 数学背景
--   S(N) = { x·I + y·N + z·N² } 是 M₃(F₃) 的 3 维子空间。F27Copies 用布尔判据 in-span? 判「M ∈ S(N)」。
--   库里已经有同一件事的两种写法：参数组合 par B c = Σₖ cₖ·Bₖ（M38）与张成成员 inSpan g a（M25）。
--   本件在内核里给出的是：
--     · span-par-read：F27Copies 的 span-par 就是库里的 par（与 M40 的 par-read 同一做法，走 par-pick）；
--     · ★★ in-span?→InSpan / InSpan→in-span?：布尔判据与库里的 inSpan 等价（两个方向）；
--     · ★ F27-closedᵖ / F27-commᵖ / F27-invᵖ：对 M40 那一份（基 {I, N₃, N₃²}）的任意两个成员，
--       乘积仍在其中、乘法逐位交换、非零元在其中有逆；
--     · tr₃-N₃∉：N₃ 的转置不在那一份里（完备方向 + 内核算出的 false）。
--   [直觉·未进内核：一般 N 的 S(N) = S(rep N)、144 = 互不相同的 S(N) 的个数、每份是 27 元域。
--    缺的是 sep-distinct 的可靠性、par 的三项线性组合引理，以及一般 N 的逐生成元事实（见诚实边界第二条）。]
--
-- 诚实边界
--   · 本件只做「桥」：不新增任何全枚举，所有布尔事实都是 F27Copies 已验过的闭等式；
--     ★ F27-*ᵖ 三条说的是 M40 那一份，不是全部 144 份。
--   · 一般 N 的逐生成元事实还没有接到命题层。F27Copies 的 ok-gen-all 是 Bool 等式
--     ok-gen N N² ≡ true；本件不从它读出合取项。2026-12-16 的探针：把第三个合取项写成
--     in-span? (span-rep N N²) (…) N ≡ true、再从 ok-gen-all 去证，留下的是解不开的元变量。
--     （我的判断，未单独验证：_∧_ 对第一个参数严格，而第一个合取项对变元 N 是卡住的，
--       所以 ok-gen N N² 归约不出「a ∧ b」的形状。）
--     [未验证·路线推测：把要用到的合取项用 span-rep 显式写成单独的 Bool 定理、各自全枚举一遍，
--       再用本件的 in-span?→InSpan 读成命题；核对动作 = 先写一条
--       「in-span? (span-rep N N²) (…) N ≡ true 对全部无特征值 N」的探针量时间。]
--   · 矩阵相等一律写成逐位相等（Mat₃ 是函数类型，不写整矩阵的 ≡）；不等同理。
--
-- 复用（先查后写）：par（M38）、par-pick（M40，去掉 sumFin 的零尾）、inSpan（M25，命名沿用 M36 的
--   prop→inSpan / inSpan→prop）、sumFin-cong（GF3LaplacianN）、bool-false-true / bool-true-false（TransTable27）；
--   stdlib：any⁻ / any⁺（Any.Properties）、all⁺ / all⁻（All.Properties）、All.lookup、
--   ∈-allFin / ∈-map⁺ / ∈-concatMap⁺ / ∈-concatMap⁻（Membership.Propositional.Properties）、T、does / T?。
--   stdlib 没有 filterᵇ 的引理（全库检索过，只有定义）；Data.Bool.Properties 在这个版本里也不导出 true≢false。
--   在这里写的小引理：∈-concatMap-all / ∈-∷-drop / ∈-filterᵇ⁺ / any-filterᵇ⁻ / sieve-in / sieve-out。
-- 0 postulate / 0 hole / 0 REWRITE 规则。
module Sovereign.Logic.F27Span where

open import Data.Bool using (Bool; true; false; _∧_; not; if_then_else_; T)
open import Data.List using (List; []; _∷_; map; foldr; concatMap; allFin; filterᵇ)
open import Data.Bool.ListAction using (all; any)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.List.Relation.Unary.Any as Any using (Any; here; there)
open import Data.List.Relation.Unary.Any.Properties using (any⁻; any⁺)
open import Data.List.Relation.Unary.All as All using (All; lookup)
open import Data.List.Relation.Unary.All.Properties using (all⁺; all⁻)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties
  using (∈-allFin; ∈-map⁺; ∈-concatMap⁺; ∈-concatMap⁻)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym; cong; subst)
open import Relation.Nullary using (Dec; yes; no; does; T?)
open import Function.Base using (_∘_)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (_≟ₜ_)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin; sumFin-cong)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; I₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (par)
open import Sovereign.Algebra.LinearAlgebra.Matrix3F27GF3 using (N₃; N²₃; par-pick)
open import Sovereign.Algebra.LinearAlgebra.TensorRankCapacityGF3 using (inSpan)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 using (mm₃; tr₃)
open import Sovereign.Logic.F27Copies
  using (Trip3; all-trit; all-trip; all-pos; _≡ₜᵇ_; mat≡ᵇ; span-par; in-span?; F27-members
        ; F27-closed; F27-comm; F27-inv)
-- stdlib 的 Data.Bool.Properties 在这个版本里不导出 true≢false；Logic 这一支已有 bool-false-true
open import Sovereign.Logic.TransTable27 using (bool-false-true; bool-true-false)

--------------------------------------------------------------------------------
-- 1. 列表：几条小引理（stdlib 没有的）
--------------------------------------------------------------------------------

-- 已知 x ∈ xs、y ∈ f x，则 y ∈ concatMap f xs（stdlib 的 ∈-concatMap⁺ 要的是 Any 形式；
-- 隐参数 xs 要显式给，否则内核去反演 foldr，报 InversionDepthReached）
∈-concatMap-all : ∀ {A B : Set} (f : A → List B) (xs : List A) {x y} →
                  x ∈ xs → y ∈ f x → y ∈ concatMap f xs
∈-concatMap-all f (x ∷ xs) (here refl) hy = ∈-concatMap⁺ f {xs = x ∷ xs} (here hy)
∈-concatMap-all f (x ∷ xs) (there hx) hy =
  ∈-concatMap⁺ f {xs = x ∷ xs}
    (there (∈-concatMap⁻ f {xs = xs} (∈-concatMap-all f xs hx hy)))

all-trit-∈ : ∀ t → t ∈ all-trit
all-trit-∈ T₀ = here refl
all-trit-∈ T₁ = there (here refl)
all-trit-∈ T₂ = there (there (here refl))

all-trip-∈ : ∀ x y z → (x , y , z) ∈ all-trip
all-trip-∈ x y z =
  ∈-concatMap-all (λ x′ → concatMap (λ y′ → map (λ z′ → x′ , y′ , z′) all-trit) all-trit)
    all-trit (all-trit-∈ x)
    (∈-concatMap-all (λ y′ → map (λ z′ → x , y′ , z′) all-trit) all-trit (all-trit-∈ y)
      (∈-map⁺ (λ z′ → x , y , z′) (all-trit-∈ z)))

all-pos-∈ : ∀ i j → (i , j) ∈ all-pos
all-pos-∈ i j =
  ∈-concatMap-all (λ i′ → map (λ j′ → i′ , j′) (allFin 3)) (allFin 3) (∈-allFin i)
    (∈-map⁺ (λ j′ → i , j′) (∈-allFin j))

-- 9 个位置上处处成立 ⟹ All P all-pos（all-pos 归约成 9 个字面位置）
all-pos-all : (P : Fin 3 × Fin 3 → Set) → (∀ i j → P (i , j)) → All P all-pos
all-pos-all P h =
  h fzero fzero All.∷ h fzero (fsuc fzero) All.∷ h fzero (fsuc (fsuc fzero)) All.∷
  h (fsuc fzero) fzero All.∷ h (fsuc fzero) (fsuc fzero) All.∷ h (fsuc fzero) (fsuc (fsuc fzero)) All.∷
  h (fsuc (fsuc fzero)) fzero All.∷ h (fsuc (fsuc fzero)) (fsuc fzero) All.∷
  h (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) All.∷ All.[]

-- 见证连同它的位置往表头外面挪一格
there-Σ : ∀ {A : Set} {Q : A → Set} y {l : List A} →
          Σ A (λ x → Q x × x ∈ l) → Σ A (λ x → Q x × x ∈ y ∷ l)
there-Σ _ (x , q , x∈) = x , q , there x∈

-- does (T? b) 就是 b
does-T? : ∀ b → does (T? b) ≡ b
does-T? true  = refl
does-T? false = refl

-- 从 Any 的证据里取出见证与它的位置
any-witness : ∀ {A : Set} {Q : A → Set} (l : List A) → Any Q l →
              Σ A (λ x → Q x × x ∈ l)
any-witness (y ∷ l) (here q) = y , q , here refl
any-witness (y ∷ l) (there h) = there-Σ y (any-witness l h)

-- x ∈ y ∷ l，而判据在 x 上为 true、在 y 上筛掉 ⟹ x ∈ l
∈-∷-drop : ∀ {A : Set} {q : A → Bool} {l : List A} {x y} →
           q x ≡ true → does (T? (q y)) ≡ false → x ∈ y ∷ l → x ∈ l
∈-∷-drop hx hy (here refl) =
  ⊥-elim (bool-true-false
    (trans (sym (trans (cong (λ b → does (T? b)) hx) (does-T? true))) hy))
∈-∷-drop _  _  (there h)  = h

-- 写法同 stdlib 的 filter⁻：filterᵇ 是用 does (T? ∘ q) 定义的，所以要在这个项上分情况
∈-filterᵇ⁺ : ∀ {A : Set} (q : A → Bool) (l : List A) {x} →
             q x ≡ true → x ∈ l → x ∈ filterᵇ q l
∈-filterᵇ⁺ q [] _ h = h
∈-filterᵇ⁺ q (y ∷ l) hx h with does (T? (q y)) in eq | h
... | false | _         = ∈-filterᵇ⁺ q l hx (∈-∷-drop hx eq h)
... | true  | here refl = here refl
... | true  | there h′  = there (∈-filterᵇ⁺ q l hx h′)

any-filterᵇ⁻ : ∀ {A : Set} (q : A → Bool) {Q : A → Set} (l : List A) →
               Any Q (filterᵇ q l) → Any Q l
any-filterᵇ⁻ q [] h = h
any-filterᵇ⁻ q (y ∷ l) h with does (T? (q y)) | h
... | true  | here qx   = here qx
... | true  | there qxs = there (any-filterᵇ⁻ q l qxs)
... | false | qxs       = there (any-filterᵇ⁻ q l qxs)

-- 候选表：从 l 出发，按 ks 里的每个判据各筛一遍（F27Copies.in-span? 里的那个 foldr）
sieve : {P A : Set} → (P → A → Bool) → List P → List A → List A
sieve g ks l = foldr (λ p acc → filterᵇ (g p) acc) l ks

-- 筛后候选表里的元素原先就在 l 里
sieve-out : {P A : Set} (g : P → A → Bool) (ks : List P) (l : List A) {Q : A → Set} →
            Any Q (sieve g ks l) → Σ A (λ x → Q x × x ∈ l)
sieve-out g [] l h = any-witness l h
sieve-out g (p ∷ ks) l h = sieve-out g ks l (any-filterᵇ⁻ (g p) (sieve g ks l) h)

-- 在 l 里、且过得了每个判据的元素，筛后仍在
sieve-in : {P A : Set} (g : P → A → Bool) (ks : List P) (l : List A) (x : A) →
           x ∈ l → (∀ p → p ∈ ks → g p x ≡ true) → x ∈ sieve g ks l
sieve-in g [] l x x∈ _ = x∈
sieve-in g (p ∷ ks) l x x∈ h =
  ∈-filterᵇ⁺ (g p) (sieve g ks l) (h p (here refl))
    (sieve-in g ks l x x∈ (λ q q∈ → h q (there q∈)))

--------------------------------------------------------------------------------
-- 2. 布尔 → 命题
--------------------------------------------------------------------------------

T→≡true : ∀ {b : Bool} → T b → b ≡ true
T→≡true {true} _ = refl

≡true→T : ∀ {b : Bool} → b ≡ true → T b
≡true→T refl = _

≡ₜᵇ-true : ∀ a b → (a ≡ₜᵇ b) ≡ true → a ≡ b
≡ₜᵇ-true a b h with a ≟ₜ b | h
... | yes eq | _  = eq
... | no _   | ()

≡→≡ₜᵇ : ∀ a b → a ≡ b → (a ≡ₜᵇ b) ≡ true
≡→≡ₜᵇ a b eq with a ≟ₜ b | eq
... | yes _  | _   = refl
... | no ne  | eq′ = ⊥-elim (ne eq′)

-- 逐位相等判据：为 true 时逐位相等
mat≡ᵇ-true : ∀ A B → mat≡ᵇ A B ≡ true → ∀ i j → A i j ≡ B i j
mat≡ᵇ-true A B h i j =
  ≡ₜᵇ-true _ _ (T→≡true
    (lookup (all⁺ (λ p → (A (proj₁ p) (proj₂ p)) ≡ₜᵇ (B (proj₁ p) (proj₂ p))) all-pos (≡true→T h))
            (all-pos-∈ i j)))

-- 逐位相等判据：逐位相等时为 true
mat≡ᵇ-complete : ∀ A B → (∀ i j → A i j ≡ B i j) → mat≡ᵇ A B ≡ true
mat≡ᵇ-complete A B h =
  T→≡true (all⁻ _ (all-pos-all (λ p → T ((A (proj₁ p) (proj₂ p)) ≡ₜᵇ (B (proj₁ p) (proj₂ p))))
                            (λ i j → ≡true→T (≡→≡ₜᵇ _ _ (h i j)))))

--------------------------------------------------------------------------------
-- 3. span-par 就是库里的 par；in-span? 就是库里的 inSpan
--------------------------------------------------------------------------------

-- 基 {I, N, N²}（库里的 par 吃的是 Fin 3 → Mat₃ 的基与 Fin 3 → Trit 的系数）
F27-basis : Mat₃ → Mat₃ → Fin 3 → Mat₃
F27-basis N N2 fzero = I₃
F27-basis N N2 (fsuc fzero) = N
F27-basis N N2 (fsuc (fsuc fzero)) = N2

-- 三值参数 ↔ 系数向量
F27-coef : Trit → Trit → Trit → Fin 3 → Trit
F27-coef x y z fzero = x
F27-coef x y z (fsuc fzero) = y
F27-coef x y z (fsuc (fsuc fzero)) = z

-- 读法：span-par 就是 par（M40 的 par-read 对一般 N 的版本，证明也走 par-pick）
span-par-read : ∀ N N2 x y z i j →
                span-par N N2 (x , y , z) i j ≡ par (F27-basis N N2) (F27-coef x y z) i j
span-par-read N N2 x y z i j = sym (par-pick (F27-basis N N2) (F27-coef x y z) i j)

-- 系数向量由三个分量决定
par-coef : ∀ N N2 c i j →
           par (F27-basis N N2) (F27-coef (c fzero) (c (fsuc fzero)) (c (fsuc (fsuc fzero)))) i j ≡
           par (F27-basis N N2) c i j
par-coef N N2 c i j = sumFin-cong point
  where
  point : ∀ k →
          (F27-coef (c fzero) (c (fsuc fzero)) (c (fsuc (fsuc fzero))) k) ⊗ (F27-basis N N2 k i j) ≡
          (c k) ⊗ (F27-basis N N2 k i j)
  point fzero = refl
  point (fsuc fzero) = refl
  point (fsuc (fsuc fzero)) = refl

-- 库里的张成成员（M25 的 inSpan），取基 {I, N, N²} 与矩阵的逐位读法。
-- 点集 X 与生成元个数 m 都要显式给（同 PROVEN §二十六 的坑：不写的话定不下来，
-- 本件实测只给 m 不够：λ (i , j) → … 的参数类型会卡住）
InSpan : Mat₃ → Mat₃ → Mat₃ → Set
InSpan N N2 M =
  inSpan {X = Fin 3 × Fin 3} {m = 3} (λ k (i , j) → F27-basis N N2 k i j) (λ (i , j) → M i j)

-- 两个方向的逐位读法
InSpan-par : ∀ N N2 M → InSpan N N2 M →
             Σ (Fin 3 → Trit) (λ c → ∀ i j → M i j ≡ par (F27-basis N N2) c i j)
InSpan-par N N2 M (c , e) = c , λ i j → e (i , j)

par-InSpan : ∀ N N2 M (c : Fin 3 → Trit) → (∀ i j → M i j ≡ par (F27-basis N N2) c i j) → InSpan N N2 M
par-InSpan N N2 M c e = c , λ (i , j) → e i j

-- 候选表的判据（与 F27Copies.in-span? 里的 foldr 逐字相同）
pos-test : Mat₃ → Mat₃ → Mat₃ → (Fin 3 × Fin 3) → Trip3 → Bool
pos-test N N2 M p s = (span-par N N2 s (proj₁ p) (proj₂ p)) ≡ₜᵇ (M (proj₁ p) (proj₂ p))

-- in-span? 为 true：找到的参数确实在 27 个参数之列，并且逐位吻合（单边，可靠性）
in-span?-witness : ∀ N N2 M → in-span? N N2 M ≡ true →
                   Σ Trip3 (λ s → (s ∈ all-trip) × (∀ i j → span-par N N2 s i j ≡ M i j))
in-span?-witness N N2 M h
  with sieve-out (pos-test N N2 M) all-pos all-trip
         (any⁻ (λ s → mat≡ᵇ (span-par N N2 s) M) _ (≡true→T h))
... | s , ts , s∈ = s , s∈ , mat≡ᵇ-true (span-par N N2 s) M (T→≡true ts)

-- ★★ 布尔判据为 true ⟹ 库里的 inSpan
-- （不用 with 去拆见证：对 Σ 型的项做 with，内核会算个不停——2026-12-16 实测同一条定义
--   写成 with 跑了近 6 分钟仍在跑（停掉时内存 1.5 GB），改成显式的辅助函数后 3 秒）
in-span?→InSpan-at : ∀ N N2 M x y z → (∀ i j → span-par N N2 (x , y , z) i j ≡ M i j) →
                     InSpan N N2 M
in-span?→InSpan-at N N2 M x y z e =
  par-InSpan N N2 M (F27-coef x y z)
    (λ i j → trans (sym (e i j)) (span-par-read N N2 x y z i j))

in-span?→InSpan-Σ : ∀ N N2 M →
                    Σ Trip3 (λ s → (s ∈ all-trip) × (∀ i j → span-par N N2 s i j ≡ M i j)) →
                    InSpan N N2 M
in-span?→InSpan-Σ N N2 M ((x , y , z) , _ , e) = in-span?→InSpan-at N N2 M x y z e

in-span?→InSpan : ∀ N N2 M → in-span? N N2 M ≡ true → InSpan N N2 M
in-span?→InSpan N N2 M h = in-span?→InSpan-Σ N N2 M (in-span?-witness N N2 M h)

-- 完备方向的主体：给定系数向量 c，参数 (c₀ , c₁ , c₂) 过得了全部 9 个位置上的判据
InSpan→in-span?-at : ∀ N N2 M (c : Fin 3 → Trit) → (∀ i j → M i j ≡ par (F27-basis N N2) c i j) →
                     in-span? N N2 M ≡ true
InSpan→in-span?-at N N2 M c e =
  T→≡true (any⁺ (λ s′ → mat≡ᵇ (span-par N N2 s′) M) (Any.map step kept))
  where
  s : Trip3
  s = c fzero , c (fsuc fzero) , c (fsuc (fsuc fzero))
  member-test : Trip3 → Bool
  member-test s′ = mat≡ᵇ (span-par N N2 s′) M
  -- s 逐位吻合（span-par-read 的三个参数要显式写出来，内核不从 (x , y , z) 里反推）
  p : T (member-test s)
  p = ≡true→T (mat≡ᵇ-complete (span-par N N2 s) M (λ i j →
        trans (span-par-read N N2 (c fzero) (c (fsuc fzero)) (c (fsuc (fsuc fzero))) i j)
              (trans (par-coef N N2 c i j) (sym (e i j)))))
  -- 成员证明的形状是「s ≡ 表里的元素」（stdlib 的 _∈_ 把目标元素放在左边）
  step : ∀ {s′} → s ≡ s′ → T (member-test s′)
  step s≡s′ = subst (T ∘ member-test) s≡s′ p
  -- s 过得了每个位置上的判据，所以留在候选表里（参数的三个分量要显式写出来）
  kept : s ∈ sieve (pos-test N N2 M) all-pos all-trip
  kept =
    sieve-in (pos-test N N2 M) all-pos all-trip s
      (all-trip-∈ (c fzero) (c (fsuc fzero)) (c (fsuc (fsuc fzero))))
      (λ q _ →
        ≡→≡ₜᵇ (span-par N N2 s (proj₁ q) (proj₂ q)) (M (proj₁ q) (proj₂ q))
          (mat≡ᵇ-true (span-par N N2 s) M (T→≡true p) (proj₁ q) (proj₂ q)))

-- ★★ 库里的 inSpan ⟹ 布尔判据为 true（完备方向；不用 with 拆 Σ，用投影）
InSpan→in-span? : ∀ N N2 M → InSpan N N2 M → in-span? N N2 M ≡ true
InSpan→in-span? N N2 M m =
  InSpan→in-span?-at N N2 M (proj₁ w) (proj₂ w)
  where
  w = InSpan-par N N2 M m

--------------------------------------------------------------------------------
-- 4. M40 那一份：乘法封闭、交换、求逆（命题）
--------------------------------------------------------------------------------

-- 27 个成员都在 F27-members 里
F27-member-∈ : ∀ x y z → (span-par N₃ N²₃ (x , y , z)) ∈ F27-members
F27-member-∈ x y z = ∈-map⁺ (span-par N₃ N²₃) (all-trip-∈ x y z)

-- all 的查找。判据 f 显式给出：这里的表是闭项，内核会把它一层层展开，
-- 留下 ?谓词 xᵢ = f xᵢ 这种解不开的约束（2026-12-16 实测）
lookup-all : ∀ {A : Set} (f : A → Bool) l → all f l ≡ true → ∀ x → x ∈ l → T (f x)
lookup-all f l h x x∈ = lookup (all⁺ f l (≡true→T h)) x∈

lookup-all² : ∀ {A B : Set} (f : A → B → Bool) l l′ →
              all (λ x → all (λ y → f x y) l′) l ≡ true →
              ∀ x y → x ∈ l → y ∈ l′ → T (f x y)
lookup-all² f l l′ h x y x∈ y∈ =
  lookup-all (λ y′ → f x y′) l′ (T→≡true (lookup-all (λ x′ → all (λ y′ → f x′ y′) l′) l h x x∈)) y y∈

-- ★ 乘法封闭：任意两个成员的乘积仍在那一份里
F27-closedᵖ : ∀ M M′ → M ∈ F27-members → M′ ∈ F27-members → InSpan N₃ N²₃ (mm₃ M M′)
F27-closedᵖ M M′ M∈ M′∈ =
  in-span?→InSpan N₃ N²₃ (mm₃ M M′)
    (T→≡true (lookup-all² (λ M₀ M′₀ → in-span? N₃ N²₃ (mm₃ M₀ M′₀))
               F27-members F27-members F27-closed M M′ M∈ M′∈))

-- ★ 乘法交换（逐位）
F27-commᵖ : ∀ M M′ → M ∈ F27-members → M′ ∈ F27-members →
            ∀ i j → (mm₃ M M′) i j ≡ (mm₃ M′ M) i j
F27-commᵖ M M′ M∈ M′∈ =
  mat≡ᵇ-true (mm₃ M M′) (mm₃ M′ M)
    (T→≡true (lookup-all² (λ M₀ M′₀ → mat≡ᵇ (mm₃ M₀ M′₀) (mm₃ M′₀ M₀))
               F27-members F27-members F27-comm M M′ M∈ M′∈))

-- any 的证据里取出逆元、它的位置与逐位等式（不用 with 拆 Σ）
inv-out : ∀ M → Any (T ∘ (λ M′ → mat≡ᵇ (mm₃ M M′) I₃)) F27-members →
          Σ Mat₃ (λ M′ → (M′ ∈ F27-members) × (∀ i j → (mm₃ M M′) i j ≡ I₃ i j))
inv-out M h = out (any-witness F27-members h)
  where
  out : Σ Mat₃ (λ M′ → T (mat≡ᵇ (mm₃ M M′) I₃) × M′ ∈ F27-members) →
       Σ Mat₃ (λ M′ → (M′ ∈ F27-members) × (∀ i j → (mm₃ M M′) i j ≡ I₃ i j))
  out (M′ , t , M′∈) = M′ , M′∈ , mat≡ᵇ-true (mm₃ M M′) I₃ (T→≡true t)

-- F27-inv 里的判据（与 F27Copies 的写法逐字相同）
inv?-at : Mat₃ → Bool
inv?-at M =
  if mat≡ᵇ M (span-par N₃ N²₃ (T₀ , T₀ , T₀)) then true
  else any (λ M′ → mat≡ᵇ (mm₃ M M′) I₃) F27-members

-- ★ 求逆：成员要么是零矩阵，要么在那一份里有逆
F27-invᵖ : ∀ M → M ∈ F27-members →
           (∀ i j → M i j ≡ T₀) ⊎
           Σ Mat₃ (λ M′ → (M′ ∈ F27-members) × (∀ i j → (mm₃ M M′) i j ≡ I₃ i j))
F27-invᵖ M M∈
  with mat≡ᵇ M (span-par N₃ N²₃ (T₀ , T₀ , T₀)) in eq
       | lookup-all inv?-at F27-members F27-inv M M∈
... | true | _ = inj₁ (mat≡ᵇ-true M (span-par N₃ N²₃ (T₀ , T₀ , T₀)) eq)
... | false | h = inj₂ (inv-out M (any⁻ _ F27-members h))

-- 完备方向有牙：N₃ 的转置不在那一份里（in-span? 由内核算出 false）
tr₃-N₃∉ : InSpan N₃ N²₃ (tr₃ N₃) → ⊥
tr₃-N₃∉ m = bool-false-true (InSpan→in-span? N₃ N²₃ (tr₃ N₃) m)
