{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankBacktrackGF3
-- M49: 回溯树的一般可靠性 —— 叶子的 mask 可以只取路径的一部分, 与验证端的树格式一致（2026-11-29 登记; 立项书 F-T8a）。
--
-- 数学背景
--   验证端的树（README §5.3）允许叶子只选路径的一部分（必含最新一项）,
--   v1 证书 339 条 backtracking 条目里有 287 条用到这一点。本件把引理补齐到一般的 mask。
--   做法（README §5.3 的论证）: 反设分解少于 L 项。用第一因子恒零的哑项把它补成恰好 L−1 项（rank-pad′）。
--   给每一项贴上它的候选类 cl 与倍数 μ（第一因子 = μ·ω cl; 恒零的项随便指一个候选, 倍数取 0）。
--   走树: 每到一个内部节点, 在「还没被挑走的项」里取类最大的项（argmax-ℕ）, 它的类 i′ 不超过节点的上界, 所以孩子存在。
--   走到叶子时, mask 选中的那几格各自对应一个被挑走的项, 互不相同; 它们的第一因子与自己那格的候选成比例,
--   在 mask 的超平面之交上恒零。把分解限制到这个子空间（rank-restrict）, 同时丢弃这 m 项（★ drops）, 剩下 L−1−m 项;
--   而叶子上的张量至少 hb 项, m + hb ≥ L, 矛盾。
--   两个细节:
--   · 「还没被挑走的项」用一个单射 unp : Fin u → Fin (L−1) 枚举, u + 深度 = L−1。内部节点深度 < L−1 保证 u ≥ 1,
--     不需要鸽笼原理, 也不需要「每一项都被枚举到」。
--   · 子树是从「孩子函数」里取出来的, 终止检查器看不见它变小, 所以按燃料（深度 + 燃料 = L）递归。
--   与上一轮只做「mask = 整条路径」的版本（PROVEN §三十三 的 M47, 已被本件取代）相比, 节点不再带每条边的限制矩阵与各层的基:
--   叶子直接带自己子空间在根坐标下的基 A 与正交性, 实例更短。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   · §1 ★ sumFin-cut: Fin (m + n) 上的和拆成前 m 项与后 n 项;
--   · §2 pad / pad-inject+ / pad-raise、rank-pad、★ rank-pad′（补零项到任意多项）;
--   · §3 unskip / unskip-skip / skip≢ / skip-inj、★ inj-≤（单射 Fin m → Fin n ⟹ m ≤ n）、suc≤-absurd / idx-absurd（序的小事实）、
--     ★ drops（第一因子恒零的 k 个互不相同的项同时丢弃）;
--   · §4 BPath / path-nth、data BT（一般 mask 的回溯树）、argmax-ℕ;
--   · §4′（2026-11-29 增补, 立项书 F-T8b）: tab₁ / tab₂ / tab₃ 与 ★ tab₁-inj / tab₂-inj / tab₃-inj（格两两不同 ⟹ mask 单射;
--     实例的叶子不必逐片列 m² 条子句）、emb / emb-≡、kids / kids-tab 与 ★ upto（挂在下标 m 下的节点只写它的真实孩子, 一个嵌套的元组）、★ leaf′（正交性按候选编号查的叶子接口; 同一块的叶子共用一张表）;
--   · §5 ★ module Walk: walk（树 + 分解 + 挑选状态 ⟹ 矛盾）;
--   · §6 nz-or-zero、bt-refute（补成 L−1 项后推出矛盾）、★★ bt-sound: 树上的张量至少 L 项。
--
-- 诚实边界
--   · 叶子的界（hyp）与正交性（orth）是各叶子自己的数据; 把叶子子空间搬到轨道代表上的搬运定理在 M54（transport-mat / transport-matᵀ）。
--   · 验证端要求 mask 含最新一项; 可靠性里用不到它, 本件不要求。
--   · 不改进任何数字; 全空间的内核下界仍是 11（M37）。
--
-- 复用（先查后写）: RankLE·rank-restrict(TensorRankIndexGF3, M22) / rank-drop·skip·_≡ₜ?_(TensorRankAlgebraGF3, M23) /
--   kill(TensorRankLeafGF3, M45) /
--   sumFin·sumFin-cong·sumFin-zero(GF3LaplacianN) / ⊕-assoc·⊕-identityʳ·⊗-zeroˡ(Base.Trit) /
--   _↑ˡ_·_↑ʳ_·toℕ·fromℕ·fromℕ<·inject₁(Data.Fin) / suc-injective·toℕ<n·toℕ-injective·toℕ-inject₁·toℕ-fromℕ·toℕ-fromℕ<(Data.Fin.Properties) /
--   ≤-refl·≤-trans·≤-reflexive·≤-pred·≤-antisym·≮⇒≥·<⇒≰·<⇒≤·m≤n⇒m≤1+n·+-monoʳ-≤·+-identityʳ·+-suc·m+[n∸m]≡n·≰⇒>·≰⇒≥·_≤?_·_<?_(stdlib Data.Nat.Properties)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankBacktrackGF3 where

open import Data.Nat using (ℕ; zero; suc; pred; _≤_; _<_; _+_; _∸_; _<?_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-reflexive; ≤-pred; ≤-antisym; ≮⇒≥; <⇒≱; <⇒≤; m≤n⇒m≤1+n; +-monoʳ-≤; +-identityʳ; +-suc; m+[n∸m]≡n; ≰⇒>; ≰⇒≥; _≤?_)
open import Data.Fin using (Fin; toℕ; fromℕ; fromℕ<; inject₁; _↑ˡ_; _↑ʳ_) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (toℕ<n; suc-injective; toℕ-injective; toℕ-inject₁; toℕ-fromℕ; toℕ-fromℕ<)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym; cong; cong₂; subst)
open import Function using (_∘_)

open import Sovereign.Base.Trit using (Trit; T₀; _⊕_; _⊗_; ⊕-assoc; ⊕-identityʳ; ⊗-zeroˡ)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin; sumFin-cong; sumFin-zero)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE; rank-restrict)
open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (rank-drop; skip; _≡ₜ?_)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3 using (kill)
open RankLE using (ra; rb; rc; rank-eq)

--------------------------------------------------------------------------------
-- §1 和的拆分
--------------------------------------------------------------------------------

-- ★ Fin (m + n) 上的和 = 前 m 项之和 ⊕ 后 n 项之和（i ↑ˡ n 是前段的嵌入, m ↑ʳ j 是后段的）
sumFin-cut : ∀ m n (f : Fin (m + n) → Trit) →
  sumFin f ≡ ((sumFin (λ i → f (i ↑ˡ n))) ⊕ (sumFin (λ j → f (m ↑ʳ j))))
sumFin-cut zero n f = refl
sumFin-cut (suc m) n f = trans (cong₂ _⊕_ refl (sumFin-cut m n (λ i → f (fsuc i)))) X
  where
  -- 归纳假设的两段
  P = sumFin (λ (i : Fin m) → f (fsuc (i ↑ˡ n)))
  Q = sumFin (λ (j : Fin n) → f (fsuc (m ↑ʳ j)))

  -- 右端的两段按定义展开: 前 m+1 项之和 = 首项 ⊕ P, 后 n 项之和 = Q
  X : ((f fzero) ⊕ (P ⊕ Q)) ≡ ((sumFin (λ (i : Fin (suc m)) → f (i ↑ˡ n))) ⊕ (sumFin (λ (j : Fin n) → f ((suc m) ↑ʳ j))))
  X = sym (⊕-assoc (f fzero) P Q)

--------------------------------------------------------------------------------
-- §2 补零项
--------------------------------------------------------------------------------

-- Fin r 上的因子补零延拓到 Fin (r + D) 上
pad : ∀ {X : Set} (r D : ℕ) → (Fin r → X → Trit) → Fin (r + D) → X → Trit
pad zero D fa i x = T₀
pad (suc r) D fa fzero x = fa fzero x
pad (suc r) D fa (fsuc i) x = pad r D (λ k → fa (fsuc k)) i x

pad-inject+ : ∀ {X : Set} r D (fa : Fin r → X → Trit) (i : Fin r) x → (pad r D fa (i ↑ˡ D) x) ≡ (fa i x)
pad-inject+ (suc r) D fa fzero x = refl
pad-inject+ (suc r) D fa (fsuc i) x = pad-inject+ r D (λ k → fa (fsuc k)) i x

pad-raise : ∀ {X : Set} r D (fa : Fin r → X → Trit) (j : Fin D) x → (pad r D fa (r ↑ʳ j) x) ≡ T₀
pad-raise zero D fa j x = refl
pad-raise (suc r) D fa j x = pad-raise r D (λ k → fa (fsuc k)) j x

-- r 项分解补成 r + D 项（后 D 项恒零）
rank-pad : ∀ {X Y Z : Set} (T : X → Y → Z → Trit) {r D : ℕ} (ρ : RankLE X Y Z T r) → RankLE X Y Z T (r + D)
rank-pad {X} {Y} {Z} T {r} {D} ρ = record { ra = pad r D (ra ρ) ; rb = pad r D (rb ρ) ; rc = pad r D (rc ρ) ; rank-eq = prf }
  where
  g : X → Y → Z → Fin (r + D) → Trit
  g x y z i = (pad r D (ra ρ) i x) ⊗ ((pad r D (rb ρ) i y) ⊗ (pad r D (rc ρ) i z))

  -- 前 r 项就是原来的项
  g-inj : ∀ x y z i → (g x y z (i ↑ˡ D)) ≡ ((ra ρ i x) ⊗ ((rb ρ i y) ⊗ (rc ρ i z)))
  g-inj x y z i =
    trans (cong (λ q → q ⊗ ((pad r D (rb ρ) (i ↑ˡ D) y) ⊗ (pad r D (rc ρ) (i ↑ˡ D) z))) (pad-inject+ r D (ra ρ) i x))
          (trans (cong (λ q → (ra ρ i x) ⊗ (q ⊗ (pad r D (rc ρ) (i ↑ˡ D) z))) (pad-inject+ r D (rb ρ) i y))
                (cong (λ q → (ra ρ i x) ⊗ ((rb ρ i y) ⊗ q)) (pad-inject+ r D (rc ρ) i z)))

  -- 后 D 项恒零
  g-rest : ∀ x y z → sumFin (λ j → g x y z (r ↑ʳ j)) ≡ T₀
  g-rest x y z =
    trans (sumFin-cong (λ j → trans (cong (λ q → q ⊗ ((pad r D (rb ρ) (r ↑ʳ j) y) ⊗ (pad r D (rc ρ) (r ↑ʳ j) z)))
                                         (pad-raise r D (ra ρ) j x))
                                   (⊗-zeroˡ ((pad r D (rb ρ) (r ↑ʳ j) y) ⊗ (pad r D (rc ρ) (r ↑ʳ j) z)))))
          (sumFin-zero {D})

  prf : ∀ x y z → sumFin (λ i → g x y z i) ≡ T x y z
  prf x y z =
    trans (sumFin-cut r D (g x y z))
          (trans (cong₂ _⊕_ (trans (sumFin-cong (g-inj x y z)) (rank-eq ρ x y z)) (g-rest x y z))
                (⊕-identityʳ (T x y z)))

-- ★ 补到任意多项
rank-pad′ : ∀ {X Y Z : Set} (T : X → Y → Z → Trit) {r r′ : ℕ} → r ≤ r′ → RankLE X Y Z T r → RankLE X Y Z T r′
rank-pad′ {X} {Y} {Z} T {r} {r′} h ρ = subst (λ q → RankLE X Y Z T q) (m+[n∸m]≡n h) (rank-pad T {r} {r′ ∸ r} ρ)

--------------------------------------------------------------------------------
-- §3 同时丢弃若干项
--------------------------------------------------------------------------------

-- fin 上的两个小事实
no-suc≡0 : ∀ {m} (q : Fin m) → fsuc q ≡ fzero → ⊥
no-suc≡0 q ()

fin0-elim : Fin zero → ⊥
fin0-elim ()

-- 自然数的小事实: suc n ≤ n 不可能
suc≤-absurd : ∀ {n : ℕ} → suc n ≤ n → ⊥
suc≤-absurd {n} h = <⇒≱ {x = n} {y = n} h ≤-refl

-- b ≤ i′ 时 i′ < b 不可能（实例里孩子函数的空分支用）
idx-absurd : ∀ (b i′ : ℕ) → b ≤ i′ → suc i′ ≤ b → ⊥
idx-absurd b i′ h₁ h₂ = suc≤-absurd (≤-trans (s≤s h₁) h₂)

-- skip i₀ : Fin r → Fin (suc r) 的原像
unskip : ∀ {r} (i₀ : Fin (suc r)) (i : Fin (suc r)) → i ≢ i₀ → Fin r
unskip fzero fzero ne = ⊥-elim (ne refl)
unskip fzero (fsuc i) ne = i
unskip {suc r} (fsuc i₀) fzero ne = fzero
unskip {suc r} (fsuc i₀) (fsuc i) ne = fsuc (unskip i₀ i (ne ∘ cong fsuc))

unskip-skip : ∀ {r} (i₀ : Fin (suc r)) (i : Fin (suc r)) (ne : i ≢ i₀) → skip i₀ (unskip i₀ i ne) ≡ i
unskip-skip fzero fzero ne = ⊥-elim (ne refl)
unskip-skip fzero (fsuc i) ne = refl
unskip-skip {suc r} (fsuc i₀) fzero ne = refl
unskip-skip {suc r} (fsuc i₀) (fsuc i) ne = cong fsuc (unskip-skip i₀ i (ne ∘ cong fsuc))

skip≢ : ∀ {r} (i₀ : Fin (suc r)) (j : Fin r) → skip i₀ j ≢ i₀
skip≢ fzero j ()
skip≢ (fsuc i₀) fzero ()
skip≢ (fsuc i₀) (fsuc j) e = skip≢ i₀ j (suc-injective e)

skip-inj : ∀ {r} (i₀ : Fin (suc r)) (j j′ : Fin r) → skip i₀ j ≡ skip i₀ j′ → j ≡ j′
skip-inj fzero j j′ e = suc-injective e
skip-inj (fsuc i₀) fzero fzero e = refl
skip-inj (fsuc i₀) fzero (fsuc j′) ()
skip-inj (fsuc i₀) (fsuc j) fzero ()
skip-inj (fsuc i₀) (fsuc j) (fsuc j′) e = cong fsuc (skip-inj i₀ j j′ (suc-injective e))

-- ★ 单射 Fin m → Fin n ⟹ m ≤ n
inj-≤ : ∀ m n (f : Fin m → Fin n) → (∀ q q′ → f q ≡ f q′ → q ≡ q′) → m ≤ n
inj-≤ zero n f inj = z≤n
inj-≤ (suc m) zero f inj = ⊥-elim (fin0-elim (f fzero))
inj-≤ (suc m) (suc n) f inj = s≤s (inj-≤ m n g g-inj)
  where
  ne : ∀ q → f (fsuc q) ≢ f fzero
  ne q e = no-suc≡0 q (inj (fsuc q) fzero e)

  g : Fin m → Fin n
  g q = unskip (f fzero) (f (fsuc q)) (ne q)

  g-inj : ∀ q q′ → g q ≡ g q′ → q ≡ q′
  g-inj q q′ e =
    suc-injective (inj (fsuc q) (fsuc q′)
      (trans (sym (unskip-skip (f fzero) (f (fsuc q)) (ne q)))
             (trans (cong (skip (f fzero)) e) (unskip-skip (f fzero) (f (fsuc q′)) (ne q′)))))

-- ★ 第一因子恒零的 k 个互不相同的项（由单射 f 指出）同时丢弃
drops : ∀ {X Y Z : Set} (T : X → Y → Z → Trit) k {r : ℕ} (ρ : RankLE X Y Z T r) (f : Fin k → Fin r) →
  (∀ q q′ → f q ≡ f q′ → q ≡ q′) → (∀ q x → ra ρ (f q) x ≡ T₀) → RankLE X Y Z T (r ∸ k)
drops T zero ρ f inj h = ρ
drops T (suc k) {zero} ρ f inj h = ⊥-elim (fin0-elim (f fzero))
drops T (suc k) {suc r} ρ f inj h = drops T k ρ₁ f′ inj′ h′
  where
  i₀ = f fzero

  ne : ∀ q → f (fsuc q) ≢ i₀
  ne q e = no-suc≡0 q (inj (fsuc q) fzero e)

  -- 先丢掉第 0 项, 其余的指标经 unskip 搬到 Fin r 上
  ρ₁ = rank-drop T ρ i₀ (h fzero)

  f′ : Fin k → Fin r
  f′ q = unskip i₀ (f (fsuc q)) (ne q)

  inj′ : ∀ q q′ → f′ q ≡ f′ q′ → q ≡ q′
  inj′ q q′ e =
    suc-injective (inj (fsuc q) (fsuc q′)
      (trans (sym (unskip-skip i₀ (f (fsuc q)) (ne q)))
             (trans (cong (skip i₀) e) (unskip-skip i₀ (f (fsuc q′)) (ne q′)))))

  h′ : ∀ q x → ra ρ₁ (f′ q) x ≡ T₀
  h′ q x = trans (cong (λ y → ra ρ y x) (unskip-skip i₀ (f (fsuc q)) (ne q))) (h (fsuc q) x)

--------------------------------------------------------------------------------
-- §4 回溯树
--------------------------------------------------------------------------------

-- 路径: 候选下标的序列（每往下走一格添一个）
data BPath (N : ℕ) : ℕ → Set where
  ε   : BPath N zero
  _▷_ : ∀ {j} → BPath N j → Fin N → BPath N (suc j)

-- 路径的第 q 格
path-nth : ∀ {N j} → BPath N j → Fin j → Fin N
path-nth (p ▷ i) fzero = i
path-nth (p ▷ i) (fsuc q) = path-nth p q

-- 非空指标集上的键函数在某一项处取到最大
argmax-ℕ : ∀ {u} (key : Fin (suc u) → ℕ) → Σ (Fin (suc u)) (λ t → ∀ t′ → (key t′) ≤ (key t))
argmax-ℕ {zero} key = fzero , (λ { fzero → ≤-refl })
argmax-ℕ {suc u} key with argmax-ℕ {u} (λ t → key (fsuc t))
... | (t , h) with (key fzero) ≤? (key (fsuc t))
...   | yes q  = (fsuc t) , (λ { fzero → q ; (fsuc t′) → h t′ })
...   | no nq  = fzero , (λ { fzero → ≤-refl ; (fsuc t′) → ≤-trans (h t′) (≰⇒≥ nq) })

-- 节点: 深度 j、走到这里的路径 p、孩子下标的严格上界 b。
--   leaf: mask M 选出路径的一部分格子（互不相同）, A 是叶子子空间在根坐标下的基, 与 mask 各格的候选正交;
--         叶子上的张量至少 hb 项, 且 m + hb ≥ L。
--   node: 深度 < L−1; 每个下标 < b 的候选 i′ 都有孩子。
data BT (N L d : ℕ) (ω : Fin N → Fin d → Trit) (Y Z : Set) (T : Fin d → Y → Z → Trit) :
     (j : ℕ) → BPath N j → (b : ℕ) → Set where
  leaf : ∀ {j p b} (e m : ℕ) (A : Fin e → Fin d → Trit) (M : Fin m → Fin (suc j)) →
         (∀ q q′ → M q ≡ M q′ → q ≡ q′) →
         (∀ c q → sumFin (λ k → (A c k) ⊗ (ω (path-nth p (M q)) k)) ≡ T₀) →
         (hb : ℕ) (hyp : ∀ {r} → RankLE (Fin e) Y Z (λ c y z → sumFin (λ k → (A c k) ⊗ (T k y z))) r → hb ≤ r) →
         L ≤ m + hb → BT N L d ω Y Z T (suc j) p b
  node : ∀ {j p b} (hl : suc j < L) →
         (∀ (i′ : Fin N) → (toℕ i′) < b → BT N L d ω Y Z T (suc j) (p ▷ i′) (suc (toℕ i′))) →
         BT N L d ω Y Z T j p b

--------------------------------------------------------------------------------
-- §4′ 实例用的两个小件: 单射的 mask、只写真实孩子的节点
--------------------------------------------------------------------------------

-- 一格 / 两格 / 三格的 mask（格由实例给）。leaf 里的 M 与单射证明都写成这两条引理的应用, 不必逐片列 m² 条子句。
tab₁ : ∀ {n} (p : Fin n) → Fin 1 → Fin n
tab₁ p fzero = p

tab₁-inj : ∀ {n} (p : Fin n) → ∀ a b → (tab₁ p a) ≡ (tab₁ p b) → a ≡ b
tab₁-inj p fzero fzero e = refl

tab₂ : ∀ {n} (p q : Fin n) → Fin 2 → Fin n
tab₂ p q fzero = p
tab₂ p q (fsuc fzero) = q

tab₂-inj : ∀ {n} (p q : Fin n) → p ≢ q → ∀ a b → (tab₂ p q a) ≡ (tab₂ p q b) → a ≡ b
tab₂-inj p q ne fzero fzero e = refl
tab₂-inj p q ne fzero (fsuc fzero) e = ⊥-elim (ne e)
tab₂-inj p q ne (fsuc fzero) fzero e = ⊥-elim (ne (sym e))
tab₂-inj p q ne (fsuc fzero) (fsuc fzero) e = refl

tab₃ : ∀ {n} (p q r : Fin n) → Fin 3 → Fin n
tab₃ p q r fzero = p
tab₃ p q r (fsuc fzero) = q
tab₃ p q r (fsuc (fsuc fzero)) = r

tab₃-inj : ∀ {n} (p q r : Fin n) → p ≢ q → p ≢ r → q ≢ r → ∀ a b → (tab₃ p q r a) ≡ (tab₃ p q r b) → a ≡ b
tab₃-inj p q r ne₁₂ ne₁₃ ne₂₃ fzero fzero e = refl
tab₃-inj p q r ne₁₂ ne₁₃ ne₂₃ fzero (fsuc fzero) e = ⊥-elim (ne₁₂ e)
tab₃-inj p q r ne₁₂ ne₁₃ ne₂₃ fzero (fsuc (fsuc fzero)) e = ⊥-elim (ne₁₃ e)
tab₃-inj p q r ne₁₂ ne₁₃ ne₂₃ (fsuc fzero) fzero e = ⊥-elim (ne₁₂ (sym e))
tab₃-inj p q r ne₁₂ ne₁₃ ne₂₃ (fsuc fzero) (fsuc fzero) e = refl
tab₃-inj p q r ne₁₂ ne₁₃ ne₂₃ (fsuc fzero) (fsuc (fsuc fzero)) e = ⊥-elim (ne₂₃ e)
tab₃-inj p q r ne₁₂ ne₁₃ ne₂₃ (fsuc (fsuc fzero)) fzero e = ⊥-elim (ne₁₃ (sym e))
tab₃-inj p q r ne₁₂ ne₁₃ ne₂₃ (fsuc (fsuc fzero)) (fsuc fzero) e = ⊥-elim (ne₂₃ (sym e))
tab₃-inj p q r ne₁₂ ne₁₃ ne₂₃ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) e = refl

-- 把 Fin (suc (toℕ m)) 的下标读成 Fin N（m : Fin N）; 闭项上按字面量归约
emb : ∀ {N} (m : Fin N) → Fin (suc (toℕ m)) → Fin N
emb m q = fromℕ< (≤-trans (toℕ<n q) (toℕ<n m))

-- 它在 Fin (suc (toℕ m)) 上是「就是原来那个下标」
emb-≡ : ∀ {N} (m i′ : Fin N) (h : toℕ i′ < suc (toℕ m)) → (emb m (fromℕ< h)) ≡ i′
emb-≡ m i′ h = toℕ-injective (trans (toℕ-fromℕ< _) (toℕ-fromℕ< h))

-- 孩子表: Fin (suc n) 的每个下标各一个孩子。最大下标在前, 其余递归; Agda 的 a , b , c 是 a , (b , c),
-- 所以实例里下标从大到小写: c_n , ⋯ , c₀
kids : ∀ n (P : Fin (suc n) → Set) → Set
kids zero P = P fzero
kids (suc n) P = P (fromℕ (suc n)) × kids n (λ q → P (inject₁ q))

-- 按下标取孩子
kids-tab : ∀ n (P : Fin (suc n) → Set) → kids n P → ∀ q → P q
kids-tab zero P k fzero = k
kids-tab (suc n) P k q with toℕ q <? suc n
... | yes h = subst P (toℕ-injective (trans (toℕ-inject₁ (fromℕ< h)) (toℕ-fromℕ< h)))
                  (kids-tab n (λ q′ → P (inject₁ q′)) (proj₂ k) (fromℕ< h))
... | no ¬h = subst P (sym (toℕ-injective (trans (≤-antisym (≤-pred (toℕ<n q)) (≮⇒≥ ¬h)) (sym (toℕ-fromℕ (suc n))))))
                  (proj₁ k)

-- ★ 挂在下标 m 下的节点: 孩子是下标 0..m 的孩子表（一个嵌套的元组, 从大到小写）。
--    更大的下标不在表里（它们走不通: 孩子函数的 h 说 i′ ≤ m）。
upto : ∀ {N L d} {ω : Fin N → Fin d → Trit} {Y Z : Set} {T : Fin d → Y → Z → Trit} {j : ℕ} {p : BPath N j} {m : Fin N} →
  (hl : suc (suc j) < L) →
  kids (toℕ m) (λ q → BT N L d ω Y Z T (suc (suc j)) ((p ▷ m) ▷ (emb m q)) (suc (toℕ (emb m q)))) →
  BT N L d ω Y Z T (suc j) (p ▷ m) (suc (toℕ m))
upto {N} {L} {d} {ω} {Y} {Z} {T} {j} {p} {m} hl k = node hl child
  where
  P : Fin (suc (toℕ m)) → Set
  P q = BT N L d ω Y Z T (suc (suc j)) ((p ▷ m) ▷ (emb m q)) (suc (toℕ (emb m q)))
  child : ∀ (i′ : Fin N) → (toℕ i′ < suc (toℕ m)) → BT N L d ω Y Z T (suc (suc j)) ((p ▷ m) ▷ i′) (suc (toℕ i′))
  child i′ h = subst (λ x → BT N L d ω Y Z T (suc (suc j)) ((p ▷ m) ▷ x) (suc (toℕ x))) (emb-≡ m i′ h)
                (kids-tab (toℕ m) P k (fromℕ< h))

-- ★ 叶子的另一种接口（实例里同一块的叶子共用一张正交性表）: 格子仍由位置表 pos 给出, 但正交性按候选编号查:
--    Σ_k A c k ⊗ ω (Mi q) k ≡ T₀; pick 把 Mi q 与第 pos q 格的候选对上。可靠性不变（就是 leaf）。
leaf′ : ∀ {N L d} {ω : Fin N → Fin d → Trit} {Y Z : Set} {T : Fin d → Y → Z → Trit} {j : ℕ} {p : BPath N (suc j)} {b : ℕ} {e m : ℕ} →
  (A : Fin e → Fin d → Trit) (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) → (Mi : Fin m → Fin N) →
  (∀ q → (path-nth p (pos q)) ≡ (Mi q)) →
  (∀ c q → sumFin (λ k → (A c k) ⊗ (ω (Mi q) k)) ≡ T₀) →
  (hb : ℕ) (hyp : ∀ {r} → RankLE (Fin e) Y Z (λ c y z → sumFin (λ k → (A c k) ⊗ (T k y z))) r → hb ≤ r) →
  L ≤ m + hb → BT N L d ω Y Z T (suc j) p b
leaf′ {N} {L} {d} {ω} {Y} {Z} {T} {j} {p} {b} {e} {m} A pos pos-inj Mi pick orth hb hyp h =
  leaf e m A pos pos-inj orth′ hb hyp h
  where
  orth′ : ∀ c q → sumFin (λ k → (A c k) ⊗ (ω (path-nth p (pos q)) k)) ≡ T₀
  orth′ c q = subst (λ i → sumFin (λ k → (A c k) ⊗ (ω i k)) ≡ T₀) (sym (pick q)) (orth c q)

--------------------------------------------------------------------------------
-- §5 走树
--------------------------------------------------------------------------------

-- 固定一个恰有 L′ = L−1 项的分解 ρ′ 与每项的类 cl、倍数 μ（第一因子 = μ·ω cl）。
-- 挑选状态: pk 是走到当前节点时逐格挑走的项, unp 枚举还没挑走的项（单射, 与 pk 不相交, u + 深度 = L−1）,
--          unp 里的项的类都在节点的上界之内。
module Walk (N d : ℕ) (ω : Fin N → Fin d → Trit) (Y Z : Set) (T : Fin d → Y → Z → Trit) (L′ : ℕ)
            (ρ′ : RankLE (Fin d) Y Z T L′) (cl : Fin L′ → Fin N) (μ : Fin L′ → Trit)
            (inv0 : ∀ i k → (ra ρ′ i k) ≡ ((μ i) ⊗ (ω (cl i) k))) where

  -- 声明 L: 恰好比分解的项数多一
  L : ℕ
  L = suc L′

  -- 内部节点不可能没有燃料: 深度 + 0 = L 而深度 < L−1
  no-fuel : ∀ j → (j + zero) ≡ L → suc j < L → ⊥
  no-fuel j hf hl =
    <⇒≱ {x = suc j} {y = j} (≤-trans hl (≤-trans (subst (λ q → L ≤ q) (sym hf) ≤-refl) (≤-reflexive (+-identityʳ j))))
      (m≤n⇒m≤1+n ≤-refl)

  -- 内部节点不可能把项挑完: 0 + 深度 = L−1 而深度 < L−1
  no-unp : ∀ j → (zero + j) ≡ L′ → suc j < suc L′ → ⊥
  no-unp j hu hl = suc≤-absurd (≤-trans (≤-pred hl) (subst (λ q → L′ ≤ q) (sym hu) ≤-refl))

  walk : ∀ (j : ℕ) (p : BPath N j) (b : ℕ) (f : ℕ) → (j + f) ≡ L →
         (tree : BT N L d ω Y Z T j p b) (u : ℕ) (pk : Fin j → Fin L′) (unp : Fin u → Fin L′) → (u + j) ≡ L′ →
         (∀ q q′ → pk q ≡ pk q′ → q ≡ q′) → (∀ t t′ → unp t ≡ unp t′ → t ≡ t′) →
         (∀ q t → unp t ≢ pk q) →
         (∀ q → cl (pk q) ≡ path-nth p q) →
         (∀ t → (toℕ (cl (unp t))) < b) → ⊥
  -- 叶子: mask 各格挑走的项在叶子的子空间上恒零, 一起丢弃
  walk (suc j) p b f hf (leaf e m A M M-inj orth hb hyp hcl) u pk unp hu pk-inj unp-inj disj pk-cl unp-bnd =
    suc≤-absurd chain
    where
    ρA = rank-restrict T A ρ′

    -- mask 各格挑走的项
    pick : Fin m → Fin L′
    pick q = pk (M q)

    pick-inj : ∀ q q′ → pick q ≡ pick q′ → q ≡ q′
    pick-inj q q′ e = M-inj q q′ (pk-inj (M q) (M q′) e)

    -- 这些项的第一因子在叶子子空间的基上恒零（M45 的 kill）
    pick-zero : ∀ q c → sumFin (λ k → (A c k) ⊗ (ra ρ′ (pick q) k)) ≡ T₀
    pick-zero q = kill A (λ k → ω (path-nth p (M q)) k) (λ c → orth c q) (ra ρ′ (pick q)) (μ (pick q))
                    (λ k → trans (inv0 (pick q) k) (cong (λ x → (μ (pick q)) ⊗ (ω x k)) (pk-cl (M q))))

    m≤ : m ≤ L′
    m≤ = inj-≤ m L′ pick pick-inj

    -- 剩下 L−1−m 项, 但叶子至少 hb 项
    rest = drops _ m ρA pick pick-inj pick-zero

    chain : suc L′ ≤ L′
    chain = ≤-trans hcl (≤-trans (+-monoʳ-≤ m (hyp rest)) (≤-reflexive (m+[n∸m]≡n m≤)))
  -- 内部节点, 没有燃料: 深度 + 0 = L 而深度 < L−1
  walk j p b zero hf (node hl ch) u pk unp hu pk-inj unp-inj disj pk-cl unp-bnd = no-fuel j hf hl
  -- 内部节点, 没挑走的项一个不剩: 与「深度 < L−1」矛盾
  walk j p b (suc f) hf (node hl ch) zero pk unp hu pk-inj unp-inj disj pk-cl unp-bnd = no-unp j hu hl
  -- 内部节点: 在没挑走的项里取类最大的, 沿它的类往下走
  walk j p b (suc f) hf (node hl ch) (suc u′) pk unp hu pk-inj unp-inj disj pk-cl unp-bnd =
    walk (suc j) (p ▷ i′) (suc (toℕ i′)) f hf′ (ch i′ hb) u′ pk′ unp′ hu′ pk′-inj unp′-inj disj′ pk′-cl unp′-bnd
    where
    -- 燃料与枚举长度的等式: j + suc f ≡ suc (j + f) ≡ L, suc u′ + j ≡ suc (u′ + j) ≡ u′ + suc j ≡ L′
    hf′ = trans (sym (+-suc j f)) hf
    hu′ = trans (+-suc u′ j) hu

    pick′ = argmax-ℕ (λ t → toℕ (cl (unp t)))
    t* = proj₁ pick′
    mx = proj₂ pick′
    i* = unp t*
    i′ = cl i*
    hb : (toℕ i′) < b
    hb = unp-bnd t*

    pk′ : Fin (suc j) → Fin L′
    pk′ fzero = i*
    pk′ (fsuc q) = pk q

    unp′ : Fin u′ → Fin L′
    unp′ t = unp (skip t* t)

    pk′-inj : ∀ q q′ → pk′ q ≡ pk′ q′ → q ≡ q′
    pk′-inj fzero fzero e = refl
    pk′-inj fzero (fsuc q′) e = ⊥-elim (disj q′ t* e)
    pk′-inj (fsuc q) fzero e = ⊥-elim (disj q t* (sym e))
    pk′-inj (fsuc q) (fsuc q′) e = cong fsuc (pk-inj q q′ e)

    unp′-inj : ∀ t t′ → unp′ t ≡ unp′ t′ → t ≡ t′
    unp′-inj t t′ e = skip-inj t* t t′ (unp-inj (skip t* t) (skip t* t′) e)

    disj′ : ∀ q t → unp′ t ≢ pk′ q
    disj′ fzero t e = skip≢ t* t (unp-inj (skip t* t) t* e)
    disj′ (fsuc q) t e = disj q (skip t* t) e

    pk′-cl : ∀ q → cl (pk′ q) ≡ path-nth (p ▷ i′) q
    pk′-cl fzero = refl
    pk′-cl (fsuc q) = pk-cl q

    unp′-bnd : ∀ t → (toℕ (cl (unp′ t))) < suc (toℕ i′)
    unp′-bnd t = s≤s (mx (skip t* t))

--------------------------------------------------------------------------------
-- §6 树上的张量至少 L 项
--------------------------------------------------------------------------------

-- 一个向量要么有非零分量, 要么恒零
nz-or-zero : ∀ {d} (a : Fin d → Trit) → (Σ (Fin d) (λ k → (a k) ≢ T₀)) ⊎ (∀ k → (a k) ≡ T₀)
nz-or-zero {zero} a = inj₂ (λ ())
nz-or-zero {suc d} a with a fzero ≡ₜ? T₀
... | no h = inj₁ (fzero , h)
... | yes h with nz-or-zero {d} (λ k → a (fsuc k))
...   | inj₁ (k , hk) = inj₁ (fsuc k , hk)
...   | inj₂ z = inj₂ (λ { fzero → h ; (fsuc k) → z k })

-- 反设的主体: 恰好 L′ 项的分解（不足的补零项）+ 树 ⟹ 矛盾。z 是候选集里的一个固定元素（给恒零的项当类）。
bt-refute-body : ∀ {N L′ d} (ω : Fin N → Fin d → Trit) (Y Z : Set) (T : Fin d → Y → Z → Trit) (z : Fin N) →
  (∀ (a : Fin d → Trit) → Σ (Fin d) (λ k → (a k) ≢ T₀) → Σ (Fin N) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω i k))))) →
  BT N (suc L′) d ω Y Z T zero ε N → (ρ : RankLE (Fin d) Y Z T L′) → ⊥
bt-refute-body {N} {L′} {d} ω Y Z T z cov tree ρ =
  walk zero ε N (suc L′) refl tree L′ (λ ()) (λ t → t) (+-identityʳ L′) (λ ()) (λ t t′ e → e) (λ ()) (λ ()) (λ t → toℕ<n (cl t))
  where
  -- 每一项的类与倍数: 非零的用 cov, 恒零的指到 z、倍数取 0
  cls₁ : (a : Fin d → Trit) → Σ (Fin d) (λ k → (a k) ≢ T₀) → Σ (Fin N) (λ q → Σ Trit (λ m → ∀ k → (a k) ≡ (m ⊗ (ω q k))))
  cls₁ a nz = cov a nz

  cls₀ : (a : Fin d → Trit) → (∀ k → (a k) ≡ T₀) → Σ (Fin N) (λ q → Σ Trit (λ m → ∀ k → (a k) ≡ (m ⊗ (ω q k))))
  cls₀ a ze = z , T₀ , (λ k → trans (ze k) (sym (⊗-zeroˡ (ω z k))))

  cls : (i : Fin L′) → Σ (Fin N) (λ q → Σ Trit (λ m → ∀ k → (ra ρ i k) ≡ (m ⊗ (ω q k))))
  cls i with nz-or-zero {d} (ra ρ i)
  ... | inj₁ (k , hk) = cls₁ (ra ρ i) (k , hk)
  ... | inj₂ ze        = cls₀ (ra ρ i) ze

  cl : Fin L′ → Fin N
  cl i = proj₁ (cls i)

  μ : Fin L′ → Trit
  μ i = proj₁ (proj₂ (cls i))

  inv0 : ∀ i k → (ra ρ i k) ≡ ((μ i) ⊗ (ω (cl i) k))
  inv0 i k = proj₂ (proj₂ (cls i)) k

  -- 走树用的引理（open 要放在 cl / μ / inv0 之后: where 里的兄弟定义按次序）
  open Walk N d ω Y Z T L′ ρ cl μ inv0

bt-refute : ∀ {N L d} (ω : Fin N → Fin d → Trit) (Y Z : Set) (T : Fin d → Y → Z → Trit) (n₁ : Fin N) →
  (∀ (a : Fin d → Trit) → Σ (Fin d) (λ k → (a k) ≢ T₀) → Σ (Fin N) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω i k))))) →
  BT N L d ω Y Z T zero ε N → ∀ r (ρ : RankLE (Fin d) Y Z T r) → r < L → ⊥
bt-refute {suc N′} {suc L′} ω Y Z T fzero cov tree r ρ hr =
  bt-refute-body ω Y Z T fzero cov tree (rank-pad′ T (≤-pred hr) ρ)
bt-refute {suc N′} {suc L′} ω Y Z T (fsuc k) cov tree r ρ hr =
  bt-refute-body ω Y Z T fzero cov tree (rank-pad′ T (≤-pred hr) ρ)

-- ★★ 回溯树（一般 mask）上的张量至少 L 项。候选集要非空（验证端同样断言）。
bt-sound : ∀ {N L d} (ω : Fin N → Fin d → Trit) (Y Z : Set) (T : Fin d → Y → Z → Trit) (n₁ : Fin N) →
  (∀ (a : Fin d → Trit) → Σ (Fin d) (λ k → (a k) ≢ T₀) → Σ (Fin N) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω i k))))) →
  BT N L d ω Y Z T zero ε N → ∀ r (ρ : RankLE (Fin d) Y Z T r) → L ≤ r
bt-sound {N} {L} {d} ω Y Z T n₁ cov tree r ρ with L ≤? r
... | yes h  = h
... | no ¬h  = ⊥-elim (bt-refute ω Y Z T n₁ cov tree r ρ (≰⇒> ¬h))
