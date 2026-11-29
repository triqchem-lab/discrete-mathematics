{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankTreeGF3
-- M47: 回溯树的可靠性 —— 叶子的 mask 取整条路径的情形, 任意深度（2026-11-29 登记）。
--
-- 数学背景
--   工程证书的 backtracking 条目是一棵树（README §5.3）: 候选下标非增的路径; 每个内部节点在全部「下标不超过父下标」
--   的孩子上分支, 深度 < L−1; 叶子带一个 mask（路径的一部分, 必含最新一项）, 条件是 popcount(mask) + 表中的界 ≥ L。
--   论证: 反设有一个分解。每一步在剩下的项里取类下标最大的一项, 它的类下标不超过上一步的（不变量）, 所以树里有这个孩子;
--   沿它的超平面限制, 这一项（以及与它同类的项）的第一因子变成零, 丢掉一项。走到叶子时剩下 r − j 项, 而叶子上的
--   张量至少 hb 项, j + hb ≥ L 矛盾。
--   本件只做 mask = 整条路径的情形: 每一步都真的限制并丢一项, 叶子处的子空间就是路径全部超平面的交。
--   v1 证书 339 条 backtracking 里 52 条的全部叶子都是这种（32 条深度 1 由 M45 的 bt₁ 覆盖; 深度 ≥ 2 的 20 条的树形属于本件的情形,
--   叶子的界要另外给 —— 目前只做了轨道 11, 在 M48）;
--   其余 287 条有叶子只选路径的一部分, 需要同时丢弃若干指定的项, 不在本件。
--   两个细节:
--   · 零项分解走不到叶子: 若某一步之后一项不剩, 子树里的叶子要求至少 hb 项, hb ≥ L − 深度 ≥ 1, 而零张量只要 0 项。
--     这正是轨道 11 那种「同一条约束重复七次」的树能走通的原因: 第一步之后同类项全部为零, 后面每步丢一个零项。
--   · 第一因子恒零的项没有类: 给它随便指一个候选 n₁, 倍数取 0。所以要求候选集非空（验证端同样断言这一点）。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   · §1 ★ argmax: 非空指标集上的类指标有最大值点;
--   · §2 data BT: 回溯树（节点带深度、当前空间的基、子下标的严格上界; 每条边带一步限制矩阵与正交性）;
--   · §3 ★ res-eq、res: 沿 S 限制后按新基读;
--   · §4 ★ zero-sound: 节点上放零项分解, 按燃料做结构递归, 子树必矛盾;
--   · §5 ★ sound: 树 + 分解 + 各项的类与倍数 ⟹ L ≤ 项数 + 深度;
--   · §6 nz-or-zero: 一个向量要么有非零分量, 要么恒零; ★★ bt-sound: 树上的张量至少 L 项。
--
-- 诚实边界
--   · 只覆盖 mask = 整条路径的树; 一般 mask 的可靠性 [未验证·路线推测: 核对动作 = 写一条「按单射族同时丢弃多项」的引理,
--     再把 sound 的不变量改成对原分解而非限制后的分解叙述]。
--   · 树本身（每个节点选哪一步限制矩阵、叶子的界从哪里来）是各轨道自己的数据, 不在本件。
--   · 不改进任何数字; 全空间的内核下界仍是 11（M37）。
--
-- 复用（先查后写）: kill·kill-drop(TensorRankLeafGF3, M45) / RankLE·rank-restrict(TensorRankIndexGF3, M22) /
--   rank-cong·sumFin-scale·sumFin-swap-lin·_≡ₜ?_·skip(TensorRankAlgebraGF3, M23) / δc·sumFin-δ(GF3Dim) /
--   sumFin·sumFin-cong(GF3LaplacianN) / ⊗-zeroˡ(Base.Trit) / TritSolver(RingTheory/TritStdlibRing) /
--   toℕ(Data.Fin) / toℕ<n(Data.Fin.Properties) /
--   ≤-refl·≤-trans·≤-reflexive·m≤n⇒m≤1+n·<⇒≱·<⇒≤·+-monoʳ-≤·+-suc·+-identityˡ·+-identityʳ·n≤0⇒n≡0·m+[n∸m]≡n·≰⇒≥·_≤?_(stdlib Data.Nat.Properties)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankTreeGF3 where

open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; _+_; _∸_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-reflexive; m≤n⇒m≤1+n; <⇒≱; <⇒≤; +-monoʳ-≤; +-suc; +-identityˡ; +-identityʳ; n≤0⇒n≡0; m+[n∸m]≡n; ≰⇒≥; _≤?_)
open import Data.Fin using (Fin; toℕ) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (toℕ<n)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym; cong; subst)

open import Sovereign.Base.Trit using (Trit; T₀; _⊗_; ⊗-zeroˡ)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver)
open TritSolver using (_:=_; _:*_) renaming (con to conₜ)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin; sumFin-cong)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc; sumFin-δ)
open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (sumFin-scale; sumFin-swap-lin; rank-cong; _≡ₜ?_; skip)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE; rank-restrict)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3 using (kill; kill-drop)
open RankLE using (ra; rank-eq)

--------------------------------------------------------------------------------
-- §1 非空指标集上的最大值点
--------------------------------------------------------------------------------

-- ★ Fin (suc r) 上的类指标函数在某一项处取到最大
argmax : ∀ {N r} (cl : Fin (suc r) → Fin N) → Σ (Fin (suc r)) (λ t → ∀ t′ → (toℕ (cl t′)) ≤ (toℕ (cl t)))
argmax {N} {zero} cl = fzero , (λ { fzero → ≤-refl })
argmax {N} {suc r} cl with argmax {N} {r} (λ t → cl (fsuc t))
... | (t , h) with (toℕ (cl fzero)) ≤? (toℕ (cl (fsuc t)))
...   | yes q  = (fsuc t) , (λ { fzero → q ; (fsuc t′) → h t′ })
...   | no nq  = fzero , (λ { fzero → ≤-refl ; (fsuc t′) → ≤-trans (h t′) (≰⇒≥ nq) })

--------------------------------------------------------------------------------
-- §2 回溯树
--------------------------------------------------------------------------------

-- 节点: 深度 j、当前空间的维数 e、基 A（原坐标）、孩子下标的严格上界 b。T 是原空间（基指标形式）上的张量。
--   leaf: 叶子上的张量（按 A 限制）至少 hb 项, j + hb ≥ L, 且深度 < L（验证端: 内部节点深度 < L−1）。
--   node: 深度 < L−1; 每个下标 < b 的候选 i′ 都有孩子: 一步限制矩阵 S（新基在旧基上的坐标）、
--         正交性（新基的向量都与 ω i′ 在当前空间上的限制正交）、子树。
data BT (N L d : ℕ) (ω : Fin N → Fin d → Trit) (Y Z : Set) (T : Fin d → Y → Z → Trit) :
     (j e : ℕ) → (A : Fin e → Fin d → Trit) → (b : ℕ) → Set where
  leaf : ∀ {j e A b} (hb : ℕ) (hj : j < L) (hyp : ∀ {r} → RankLE (Fin e) Y Z (λ c y z → sumFin (λ k → (A c k) ⊗ (T k y z))) r → hb ≤ r) →
         L ≤ j + hb → BT N L d ω Y Z T j e A b
  node : ∀ {j e A b} (hl : suc j < L) →
         (∀ (i′ : Fin N) → (toℕ i′) < b →
          Σ ℕ (λ e′ → Σ (Fin e′ → Fin e → Trit) (λ S →
            (∀ j′ → sumFin (λ c → (S j′ c) ⊗ sumFin (λ k → (A c k) ⊗ (ω i′ k))) ≡ T₀) ×
            BT N L d ω Y Z T (suc j) e′ (λ c′ k → sumFin (λ c → (S c′ c) ⊗ (A c k))) (suc (toℕ i′))))) →
         BT N L d ω Y Z T j e A b

--------------------------------------------------------------------------------
-- §3 沿一步限制矩阵读成新基
--------------------------------------------------------------------------------

-- 先按旧基 A 限制、再沿 S 限制, 等于直接按新基（S 的行在旧基上的线性组合）写
res-eq : ∀ {d e e′} {Y Z : Set} (T : Fin d → Y → Z → Trit) (A : Fin e → Fin d → Trit) (S : Fin e′ → Fin e → Trit) (c′ : Fin e′) y z →
  sumFin (λ c → (S c′ c) ⊗ sumFin (λ k → (A c k) ⊗ (T k y z))) ≡
  sumFin (λ k → sumFin (λ c → ((S c′ c) ⊗ (A c k))) ⊗ (T k y z))
res-eq T A S c′ y z = sumFin-swap-lin _ _ (S c′) (λ k c → A c k) (λ k → T k y z)

-- ★ 沿 S 限制: 项数不变, 张量换成按新基写的那个
res : ∀ {d e e′} {Y Z r} (T : Fin d → Y → Z → Trit) (A : Fin e → Fin d → Trit) (S : Fin e′ → Fin e → Trit) →
  RankLE (Fin e) Y Z (λ c y z → sumFin (λ k → (A c k) ⊗ (T k y z))) r →
  RankLE (Fin e′) Y Z (λ c′ y z → sumFin (λ k → sumFin (λ c → ((S c′ c) ⊗ (A c k))) ⊗ (T k y z))) r
res T A S ρ = rank-cong (res-eq T A S) (rank-restrict (λ c y z → sumFin (λ k → (A c k) ⊗ (T k y z))) S ρ)

--------------------------------------------------------------------------------
-- §4 零项分解走不到叶子
--------------------------------------------------------------------------------

-- ★ 节点上放一个零项分解: 叶子的界 ≤ 0 而深度 < L, 矛盾; 内部节点随便往下走一步（沿用同一个下标）。
--   i₀ 是往下走用的候选下标, hn 说它在当前节点的上界之内。
--   f 是燃料（j + f ≡ L）: 内部节点深度 < L−1 保证 f ≥ 1, 所以可以按 f 做结构递归
--   （子树是从「孩子函数」里取出来的, 终止检查器看不见它变小）。
zero-sound : ∀ {N L d} (ω : Fin N → Fin d → Trit) (Y Z : Set) (T : Fin d → Y → Z → Trit) (i₀ : Fin N) →
  ∀ (j e : ℕ) (A : Fin e → Fin d → Trit) (b : ℕ) → (toℕ i₀) < b → (f : ℕ) → j + f ≡ L →
  BT N L d ω Y Z T j e A b → RankLE (Fin e) Y Z (λ c y z → sumFin (λ k → (A c k) ⊗ (T k y z))) zero → ⊥
zero-sound {N} {L} {d} ω Y Z T i₀ j e A b hn f hf (leaf hb hj hyp hcl) ρ = <⇒≱ hj hL
  where
  -- j + hb = j
  hj′ : j + hb ≤ j
  hj′ = subst (λ q → j + q ≤ j) (sym (n≤0⇒n≡0 (hyp ρ))) (≤-reflexive (+-identityʳ j))

  hL : L ≤ j
  hL = ≤-trans hcl hj′
zero-sound {N} {L} {d} ω Y Z T i₀ j e A b hn zero hf (node hl ch) ρ = <⇒≱ (subst (λ q → suc j < q) hLj hl) (m≤n⇒m≤1+n ≤-refl)
  where
  -- 没有燃料: j = L, 而内部节点要求 suc j < L
  hLj : L ≡ j
  hLj = sym (trans (sym (+-identityʳ j)) hf)
zero-sound {N} {L} {d} ω Y Z T i₀ j e A b hn (suc f′) hf (node hl ch) ρ =
  zero-sound ω Y Z T i₀ (suc j) e′ A′ (suc (toℕ i₀)) (s≤s ≤-refl) f′ hf′ sub (res T A S ρ)
  where
  hf′ : suc j + f′ ≡ L
  hf′ = trans (sym (+-suc j f′)) hf
  ch′ = ch i₀ hn
  e′ = proj₁ ch′
  S = proj₁ (proj₂ ch′)
  A′ = λ c′ k → sumFin (λ c → (S c′ c) ⊗ (A c k))
  sub = proj₂ (proj₂ (proj₂ ch′))

--------------------------------------------------------------------------------
-- §5 树上的分解: 项数 + 深度 ≥ L
--------------------------------------------------------------------------------

-- ★ 每一项的第一因子都是「某个候选在当前空间上的限制」的倍数（类 cl、倍数 μ）, 类都在上界之内, 至少一项
--   ⟹ L ≤ 项数 + 深度。
--   内部节点: 取类最大的项 t, 它的类 i′ 在上界之内, 所以孩子存在; 沿孩子的一步限制矩阵限制并丢掉 t
--   （kill-drop: t 的第一因子与 ω i′ 的限制成比例, 新基与之正交）; 其余项的类与倍数照搬。
sound : ∀ {N L d} (ω : Fin N → Fin d → Trit) (Y Z : Set) (T : Fin d → Y → Z → Trit) (n₁ : Fin N) →
  ∀ (j e : ℕ) (A : Fin e → Fin d → Trit) (b : ℕ) (tree : BT N L d ω Y Z T j e A b) (r : ℕ)
  (ρ : RankLE (Fin e) Y Z (λ c y z → sumFin (λ k → (A c k) ⊗ (T k y z))) r)
  (cl : Fin r → Fin N) (μ : Fin r → Trit) →
  (∀ i c → (ra ρ i c) ≡ ((μ i) ⊗ sumFin (λ k → (A c k) ⊗ (ω (cl i) k)))) →
  (∀ i → (toℕ (cl i)) < b) →
  1 ≤ r → L ≤ j + r
sound {N} {L} {d} ω Y Z T n₁ j e A b (leaf hb hj hyp hcl) r ρ cl μ inv bnd hr = ≤-trans hcl (+-monoʳ-≤ j (hyp ρ))
sound {N} {L} {d} ω Y Z T n₁ j e A b (node hl ch) (suc r′) ρ cl μ inv bnd hr = go r′ ρ″ cl′ μ′ inv′ bnd′
  where
  -- 类最大的一项
  t = proj₁ (argmax cl)
  mx = proj₂ (argmax cl)

  i′ = cl t
  ch′ = ch i′ (bnd t)
  e′ = proj₁ ch′
  S = proj₁ (proj₂ ch′)
  orth = proj₁ (proj₂ (proj₂ ch′))
  sub = proj₂ (proj₂ (proj₂ ch′))

  A′ = λ c′ k → sumFin (λ c → (S c′ c) ⊗ (A c k))

  -- ω i′ 在当前空间上的坐标
  w : Fin e → Trit
  w c = sumFin (λ k → (A c k) ⊗ (ω i′ k))

  -- t 的第一因子与新基正交 ⟹ 沿 S 限制后恒零
  killed : ∀ j′ → sumFin (λ c → (S j′ c) ⊗ (ra ρ t c)) ≡ T₀
  killed = kill S w orth (ra ρ t) (μ t) (inv t)

  -- 限制并丢掉 t
  ρ′ = kill-drop (λ c y z → sumFin (λ k → (A c k) ⊗ (T k y z))) S ρ t killed
  ρ″ = rank-cong (res-eq T A S) ρ′

  cl′ = λ j′ → cl (skip t j′)
  μ′ = λ j′ → μ (skip t j′)

  -- 其余项的类与倍数照搬
  inv′ : ∀ j′ c′ → (ra ρ″ j′ c′) ≡ ((μ′ j′) ⊗ sumFin (λ k → (A′ c′ k) ⊗ (ω (cl′ j′) k)))
  inv′ j′ c′ =
    trans (sumFin-cong (λ c → trans (cong (λ q → (S c′ c) ⊗ q) (inv (skip t j′) c))
                                  (TritSolver.solve 3 (λ sc mm ww → (sc :* (mm :* ww)) := (mm :* (sc :* ww))) refl (S c′ c) (μ′ j′) (sumFin (λ k → (A c k) ⊗ (ω (cl′ j′) k))))))
          (trans (sumFin-scale (μ′ j′) (λ c → (S c′ c) ⊗ sumFin (λ k → (A c k) ⊗ (ω (cl′ j′) k))))
                (cong (λ q → (μ′ j′) ⊗ q) (sumFin-swap-lin _ _ (S c′) (λ k c → A c k) (ω (cl′ j′)))))
  bnd′ : ∀ j′ → (toℕ (cl′ j′)) < suc (toℕ i′)
  bnd′ j′ = s≤s (mx (skip t j′))

  -- 剩下的项: 一项不剩用 zero-sound, 否则递归
  go : ∀ r″ (ρ₁ : RankLE (Fin e′) Y Z (λ c′ y z → sumFin (λ k → (A′ c′ k) ⊗ (T k y z))) r″) →
       (cl″ : Fin r″ → Fin N) (μ″ : Fin r″ → Trit) →
       (∀ i c′ → (ra ρ₁ i c′) ≡ ((μ″ i) ⊗ sumFin (λ k → (A′ c′ k) ⊗ (ω (cl″ i) k)))) →
       (∀ i → (toℕ (cl″ i)) < suc (toℕ i′)) → L ≤ j + suc r″
  go zero ρ₀ cl₀ μ₀ inv₀ bnd₀ = ⊥-elim (zero-sound {N} {L} {d} ω Y Z T i′ (suc j) e′ A′ (suc (toℕ i′)) (s≤s ≤-refl) (L ∸ suc j) (m+[n∸m]≡n (<⇒≤ hl)) sub ρ₀)
  go (suc r″) ρ₂ cl₁ μ₁ inv₁ bnd₁ = ≤-trans hstep (≤-reflexive (sym (+-suc j (suc r″))))
    where
    hstep : L ≤ suc j + suc r″
    hstep = sound {N} {L} {d} ω Y Z T n₁ (suc j) e′ A′ (suc (toℕ i′)) sub (suc r″) ρ₂ cl₁ μ₁ inv₁ bnd₁ (s≤s z≤n)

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

-- ★★ 回溯树（mask = 整条路径）上的张量至少 L 项。根上的基取单位矩阵。
bt-sound : ∀ {N L d} (ω : Fin N → Fin d → Trit) (Y Z : Set) (T : Fin d → Y → Z → Trit) (n₁ : Fin N) →
  (∀ (a : Fin d → Trit) → Σ (Fin d) (λ k → (a k) ≢ T₀) → Σ (Fin N) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω i k))))) →
  BT N L d ω Y Z T zero d (λ c k → δc c k) N → ∀ r (ρ : RankLE (Fin d) Y Z T r) → L ≤ r
bt-sound {N} {zero} {d} ω Y Z T n₁ cov tree r ρ = z≤n
bt-sound {N} {suc L′} {d} ω Y Z T n₁ cov tree zero ρ =
  ⊥-elim (zero-sound {N} {suc L′} {d} ω Y Z T n₁ zero d (λ c k → δc c k) N (toℕ<n n₁) (suc L′) refl tree ρ₀)
  where
  ρ₀ = rank-cong (λ c y z → sym (sumFin-δ (λ k → T k y z) c)) ρ
bt-sound {N} {suc L′} {d} ω Y Z T n₁ cov tree (suc r′) ρ = ≤-trans hroot (≤-reflexive (+-identityˡ (suc r′)))
  where
  ρ₀ = rank-cong (λ c y z → sym (sumFin-δ (λ k → T k y z) c)) ρ

  -- 非零的第一因子: cov 给出类与倍数
  cls₁ : (i : Fin (suc r′)) (a : Fin d → Trit) → Σ (Fin d) (λ k → (a k) ≢ T₀) →
         Σ (Fin N) (λ q → Σ Trit (λ m → ∀ c → (a c) ≡ (m ⊗ sumFin (λ k → (δc c k) ⊗ (ω q k)))))
  cls₁ i a nz with cov a nz
  ... | (q , m , pr) = q , m , (λ c → trans (pr c) (cong (λ v → m ⊗ v) (sym (sumFin-δ (λ k → ω q k) c))))

  -- 恒零的第一因子: 指到 n₁, 倍数取 0
  cls₀ : (i : Fin (suc r′)) (a : Fin d → Trit) → (∀ k → (a k) ≡ T₀) →
         Σ (Fin N) (λ q → Σ Trit (λ m → ∀ c → (a c) ≡ (m ⊗ sumFin (λ k → (δc c k) ⊗ (ω q k)))))
  cls₀ i a z = n₁ , T₀ , (λ c → trans (z c) (sym (⊗-zeroˡ (sumFin (λ k → (δc c k) ⊗ (ω n₁ k))))))

  -- 每一项的类与倍数
  cls : (i : Fin (suc r′)) → Σ (Fin N) (λ q → Σ Trit (λ m → ∀ c → (ra ρ i c) ≡ (m ⊗ sumFin (λ k → (δc c k) ⊗ (ω q k)))))
  cls i with nz-or-zero {d} (ra ρ i)
  ... | inj₁ (k , hk) = cls₁ i (ra ρ i) (k , hk)
  ... | inj₂ z = cls₀ i (ra ρ i) z

  hroot : suc L′ ≤ zero + suc r′
  hroot = sound ω Y Z T n₁ zero d (λ c k → δc c k) N tree (suc r′) ρ₀ (λ i → proj₁ (cls i)) (λ i → proj₁ (proj₂ (cls i)))
           (λ i c → proj₂ (proj₂ (cls i)) c) (λ i → toℕ<n (proj₁ (cls i))) (s≤s z≤n)
