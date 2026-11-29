{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3
-- M51: 证书里 d = 2 的 6 条 backtracking 条目进内核 —— 建在 M49 的一般回溯树上（2026-11-29 登记; 立项书 F-T8a）。
--
-- 数学背景
--   d = 2（7 条约束的零空间, 平面）共有 14 条: flatten 7、forced 1（轨道 5, M41）、backtracking 6。本件做这 6 条:
--   轨道 8, 11, 13, 14, 16, 17, 界分别是 8, 10, 11, 10, 11, 12。合计 96 片叶子、200 个内部节点; 其中 5 条的树有叶子只选路径的一部分（一般 mask）。
--   · 每条的 V 是 2 维, 候选 4 条 = V 的 4 个类。证书的「极小约束」是 V^⊥ 的陪集代表, 起作用的是它限制到 V 上的泛函
--     ⟨B_k, m_i⟩（M48 / PROVEN §三十三 的纠正）。
--   · 叶子全是指向直线的: 证书里是三个直线轨道（界 3、6、9 = 3·rk）。内核里不搬运: 叶子的直线子空间直接写成根坐标下的
--     基 A（1 × 2）, 界由 M50 的 ★ line-bound≡ 给出（任何直线上都成立, 与坐标无关）。
--   · 树的形状（哪些节点是叶子、每片叶子的 mask）取自 .btp 轨迹的重放, 与验证端的 DFS 逐条一致（oracle 壬）。
--   · 轨道 11 就是上一轮 M48 的那棵深度 7 的树; 这里改用 M49 的一般树重做, M47 / M48 随之退役。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   · §1 vec₂ / vec-ext₂ / all-zero₂ / tab-eq₂（两点查表小引理）;
--   · §2–§7 六个轨道: B、ω、cov、每片叶子的 A / M / M-inj / orth / hyp, tree, ★★ V-bound（至少 L 项）。
--
-- 诚实边界
--   · 只是 6 条条目; 叶子的界都是下界, 不是真实秩。
--   · 不改进全空间的内核下界（仍是 11, M37）。
--
-- 复用（先查后写）: bt-sound·BT·BPath·suc≤-absurd·idx-absurd(TensorRankBacktrackGF3, M49) / line-bound≡(TensorRankLineGF3, M50) /
--   ix·rank-ix·pick₃(TensorRankLeafGF3, M45) / TB·par(Matrix3SubspaceGF3, M38) / RankLE(TensorRankIndexGF3, M22) /
--   δc(GF3Dim) / sumFin(GF3LaplacianN) / Mat₃(Matrix3DetGF3) / Pos·Out(TensorRankGF3) / ≤-refl·≤-pred(stdlib)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 where

open import Data.Nat using (ℕ; zero; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; ≤-pred; ≤-trans)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (Σ; _,_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (par; TB)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankBacktrackGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLineGF3

--------------------------------------------------------------------------------
-- §1 两点查表小引理
--------------------------------------------------------------------------------

vec₂ : Trit → Trit → Fin 2 → Trit
vec₂ x₀ x₁ fzero = x₀
vec₂ x₀ x₁ (fsuc fzero) = x₁

vec-ext₂ : ∀ (a : Fin 2 → Trit) (a₀ a₁ : Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ → ∀ (k : Fin 2) → (a k) ≡ (vec₂ a₀ a₁ k)
vec-ext₂ a a₀ a₁ e₀ e₁ fzero = e₀
vec-ext₂ a a₀ a₁ e₀ e₁ (fsuc fzero) = e₁

all-zero₂ : ∀ (a : Fin 2 → Trit) → (a fzero) ≡ T₀ → (a (fsuc fzero)) ≡ T₀ → ∀ (k : Fin 2) → (a k) ≡ T₀
all-zero₂ a e₀ e₁ fzero = e₀
all-zero₂ a e₀ e₁ (fsuc fzero) = e₁

tab-eq₂ : ∀ (a₀ a₁ μ : Trit) (w : Fin 2 → Trit) → (a₀ ≡ (μ ⊗ (w fzero))) → (a₁ ≡ (μ ⊗ (w (fsuc fzero)))) →
  ∀ (k : Fin 2) → (vec₂ a₀ a₁ k) ≡ (μ ⊗ (w k))
tab-eq₂ a₀ a₁ μ w e₀ e₁ fzero = e₀
tab-eq₂ a₀ a₁ μ w e₀ e₁ (fsuc fzero) = e₁


--------------------------------------------------------------------------------
-- §2 轨道 8: 000002010, 000010001, 界 8
--------------------------------------------------------------------------------

B₈ : Fin 2 → Mat₃
B₈ fzero i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
B₈ (fsuc fzero) i j = ((T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

T₈ : Fin 2 → Pos 3 → Out 3 → Trit
T₈ = ix B₈

-- 四条候选限制到 V 上的泛函: (0, 1), (2, 0), (2, 1), (2, 2)
ω₈ : Fin 4 → Fin 2 → Trit
ω₈ fzero = vec₂ T₀ T₁
ω₈ (fsuc fzero) = vec₂ T₂ T₀
ω₈ (fsuc (fsuc fzero)) = vec₂ T₂ T₁
ω₈ (fsuc (fsuc (fsuc fzero))) = vec₂ T₂ T₂

-- 覆盖表: 8 个非零向量各自与哪条候选成比例
go₈ : (a₀ a₁ : Trit) → ∀ (a : Fin 2 → Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ →
  Σ (Fin 2) (λ k → (a k) ≢ T₀) → Σ (Fin 4) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₈ i k))))
go₈ T₀ T₀ a e₀ e₁ (k , hk) = ⊥-elim (hk (all-zero₂ a e₀ e₁ k))
go₈ T₀ T₁ a e₀ e₁ _ = (fzero , T₁ , λ k → trans (vec-ext₂ a T₀ T₁ e₀ e₁ k) (tab-eq₂ T₀ T₁ T₁ (ω₈ fzero) refl refl k))
go₈ T₀ T₂ a e₀ e₁ _ = (fzero , T₂ , λ k → trans (vec-ext₂ a T₀ T₂ e₀ e₁ k) (tab-eq₂ T₀ T₂ T₂ (ω₈ fzero) refl refl k))
go₈ T₁ T₀ a e₀ e₁ _ = ((fsuc fzero) , T₂ , λ k → trans (vec-ext₂ a T₁ T₀ e₀ e₁ k) (tab-eq₂ T₁ T₀ T₂ (ω₈ (fsuc fzero)) refl refl k))
go₈ T₁ T₁ a e₀ e₁ _ = ((fsuc (fsuc (fsuc fzero))) , T₂ , λ k → trans (vec-ext₂ a T₁ T₁ e₀ e₁ k) (tab-eq₂ T₁ T₁ T₂ (ω₈ (fsuc (fsuc (fsuc fzero)))) refl refl k))
go₈ T₁ T₂ a e₀ e₁ _ = ((fsuc (fsuc fzero)) , T₂ , λ k → trans (vec-ext₂ a T₁ T₂ e₀ e₁ k) (tab-eq₂ T₁ T₂ T₂ (ω₈ (fsuc (fsuc fzero))) refl refl k))
go₈ T₂ T₀ a e₀ e₁ _ = ((fsuc fzero) , T₁ , λ k → trans (vec-ext₂ a T₂ T₀ e₀ e₁ k) (tab-eq₂ T₂ T₀ T₁ (ω₈ (fsuc fzero)) refl refl k))
go₈ T₂ T₁ a e₀ e₁ _ = ((fsuc (fsuc fzero)) , T₁ , λ k → trans (vec-ext₂ a T₂ T₁ e₀ e₁ k) (tab-eq₂ T₂ T₁ T₁ (ω₈ (fsuc (fsuc fzero))) refl refl k))
go₈ T₂ T₂ a e₀ e₁ _ = ((fsuc (fsuc (fsuc fzero))) , T₁ , λ k → trans (vec-ext₂ a T₂ T₂ e₀ e₁ k) (tab-eq₂ T₂ T₂ T₁ (ω₈ (fsuc (fsuc (fsuc fzero)))) refl refl k))

cov₈ : ∀ (a : Fin 2 → Trit) → Σ (Fin 2) (λ k → (a k) ≢ T₀) → Σ (Fin 4) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₈ i k))))
cov₈ a (k , hk) = go₈ (a fzero) (a (fsuc fzero)) a refl refl (k , hk)

-- 叶子（15 片）: 路径、mask 选中的格、直线在 V 的基上的坐标 h、直线上的矩阵 M = h₀·B₀ + h₁·B₁ 的秩、界 = 3·秩
-- （证书里叶子的目标轨道与界一并写在注释里; 内核只用到 A 与 hyp）
--   叶子 0: 路径 (0, 0), mask 选第 [0, 1] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [1, 0]; popcount 2）, h = (1, 0), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₈ₗ0 : Fin 1 → Fin 2 → Trit
A₈ₗ0 fzero fzero = T₁
A₈ₗ0 fzero (fsuc fzero) = T₀

M₈ₗ0 : Fin 2 → Fin 2
M₈ₗ0 fzero = (fsuc fzero)
M₈ₗ0 (fsuc fzero) = fzero

M₈ₗ0-inj : ∀ q q′ → M₈ₗ0 q ≡ M₈ₗ0 q′ → q ≡ q′
M₈ₗ0-inj fzero fzero refl = refl
M₈ₗ0-inj fzero (fsuc fzero) ()
M₈ₗ0-inj (fsuc fzero) fzero ()
M₈ₗ0-inj (fsuc fzero) (fsuc fzero) refl = refl

orth₈ₗ0 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₈ₗ0 c k) ⊗ (ω₈ (path-nth ((ε ▷ fzero) ▷ fzero) (M₈ₗ0 q)) k)) ≡ T₀
orth₈ₗ0 fzero fzero = refl
orth₈ₗ0 fzero (fsuc fzero) = refl

hyp₈ₗ0 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₈ₗ0 c k) ⊗ (T₈ k y z))) r → 6 ≤ r
hyp₈ₗ0 = line-bound≡ B₈ A₈ₗ0 6 refl

--   叶子 1: 路径 (1, 0, 0), mask 选第 [1, 2] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [1, 0]; popcount 2）, h = (1, 0), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₈ₗ1 : Fin 1 → Fin 2 → Trit
A₈ₗ1 fzero fzero = T₁
A₈ₗ1 fzero (fsuc fzero) = T₀

M₈ₗ1 : Fin 2 → Fin 3
M₈ₗ1 fzero = (fsuc fzero)
M₈ₗ1 (fsuc fzero) = fzero

M₈ₗ1-inj : ∀ q q′ → M₈ₗ1 q ≡ M₈ₗ1 q′ → q ≡ q′
M₈ₗ1-inj fzero fzero refl = refl
M₈ₗ1-inj fzero (fsuc fzero) ()
M₈ₗ1-inj (fsuc fzero) fzero ()
M₈ₗ1-inj (fsuc fzero) (fsuc fzero) refl = refl

orth₈ₗ1 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₈ₗ1 c k) ⊗ (ω₈ (path-nth (((ε ▷ (fsuc fzero)) ▷ fzero) ▷ fzero) (M₈ₗ1 q)) k)) ≡ T₀
orth₈ₗ1 fzero fzero = refl
orth₈ₗ1 fzero (fsuc fzero) = refl

hyp₈ₗ1 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₈ₗ1 c k) ⊗ (T₈ k y z))) r → 6 ≤ r
hyp₈ₗ1 = line-bound≡ B₈ A₈ₗ1 6 refl

--   叶子 2: 路径 (1, 1), mask 选第 [0, 1] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [1, 0]; popcount 2）, h = (0, 1), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₈ₗ2 : Fin 1 → Fin 2 → Trit
A₈ₗ2 fzero fzero = T₀
A₈ₗ2 fzero (fsuc fzero) = T₁

M₈ₗ2 : Fin 2 → Fin 2
M₈ₗ2 fzero = (fsuc fzero)
M₈ₗ2 (fsuc fzero) = fzero

M₈ₗ2-inj : ∀ q q′ → M₈ₗ2 q ≡ M₈ₗ2 q′ → q ≡ q′
M₈ₗ2-inj fzero fzero refl = refl
M₈ₗ2-inj fzero (fsuc fzero) ()
M₈ₗ2-inj (fsuc fzero) fzero ()
M₈ₗ2-inj (fsuc fzero) (fsuc fzero) refl = refl

orth₈ₗ2 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₈ₗ2 c k) ⊗ (ω₈ (path-nth ((ε ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₈ₗ2 q)) k)) ≡ T₀
orth₈ₗ2 fzero fzero = refl
orth₈ₗ2 fzero (fsuc fzero) = refl

hyp₈ₗ2 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₈ₗ2 c k) ⊗ (T₈ k y z))) r → 6 ≤ r
hyp₈ₗ2 = line-bound≡ B₈ A₈ₗ2 6 refl

--   叶子 3: 路径 (2, 0, 0), mask 选第 [1, 2] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [1, 0]; popcount 2）, h = (1, 0), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₈ₗ3 : Fin 1 → Fin 2 → Trit
A₈ₗ3 fzero fzero = T₁
A₈ₗ3 fzero (fsuc fzero) = T₀

M₈ₗ3 : Fin 2 → Fin 3
M₈ₗ3 fzero = (fsuc fzero)
M₈ₗ3 (fsuc fzero) = fzero

M₈ₗ3-inj : ∀ q q′ → M₈ₗ3 q ≡ M₈ₗ3 q′ → q ≡ q′
M₈ₗ3-inj fzero fzero refl = refl
M₈ₗ3-inj fzero (fsuc fzero) ()
M₈ₗ3-inj (fsuc fzero) fzero ()
M₈ₗ3-inj (fsuc fzero) (fsuc fzero) refl = refl

orth₈ₗ3 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₈ₗ3 c k) ⊗ (ω₈ (path-nth (((ε ▷ (fsuc (fsuc fzero))) ▷ fzero) ▷ fzero) (M₈ₗ3 q)) k)) ≡ T₀
orth₈ₗ3 fzero fzero = refl
orth₈ₗ3 fzero (fsuc fzero) = refl

hyp₈ₗ3 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₈ₗ3 c k) ⊗ (T₈ k y z))) r → 6 ≤ r
hyp₈ₗ3 = line-bound≡ B₈ A₈ₗ3 6 refl

--   叶子 4: 路径 (2, 1, 0, 0), mask 选第 [2, 3] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [1, 0]; popcount 2）, h = (1, 0), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₈ₗ4 : Fin 1 → Fin 2 → Trit
A₈ₗ4 fzero fzero = T₁
A₈ₗ4 fzero (fsuc fzero) = T₀

M₈ₗ4 : Fin 2 → Fin 4
M₈ₗ4 fzero = (fsuc fzero)
M₈ₗ4 (fsuc fzero) = fzero

M₈ₗ4-inj : ∀ q q′ → M₈ₗ4 q ≡ M₈ₗ4 q′ → q ≡ q′
M₈ₗ4-inj fzero fzero refl = refl
M₈ₗ4-inj fzero (fsuc fzero) ()
M₈ₗ4-inj (fsuc fzero) fzero ()
M₈ₗ4-inj (fsuc fzero) (fsuc fzero) refl = refl

orth₈ₗ4 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₈ₗ4 c k) ⊗ (ω₈ (path-nth ((((ε ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ fzero) ▷ fzero) (M₈ₗ4 q)) k)) ≡ T₀
orth₈ₗ4 fzero fzero = refl
orth₈ₗ4 fzero (fsuc fzero) = refl

hyp₈ₗ4 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₈ₗ4 c k) ⊗ (T₈ k y z))) r → 6 ≤ r
hyp₈ₗ4 = line-bound≡ B₈ A₈ₗ4 6 refl

--   叶子 5: 路径 (2, 1, 1), mask 选第 [1, 2] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [1, 0]; popcount 2）, h = (0, 1), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₈ₗ5 : Fin 1 → Fin 2 → Trit
A₈ₗ5 fzero fzero = T₀
A₈ₗ5 fzero (fsuc fzero) = T₁

M₈ₗ5 : Fin 2 → Fin 3
M₈ₗ5 fzero = (fsuc fzero)
M₈ₗ5 (fsuc fzero) = fzero

M₈ₗ5-inj : ∀ q q′ → M₈ₗ5 q ≡ M₈ₗ5 q′ → q ≡ q′
M₈ₗ5-inj fzero fzero refl = refl
M₈ₗ5-inj fzero (fsuc fzero) ()
M₈ₗ5-inj (fsuc fzero) fzero ()
M₈ₗ5-inj (fsuc fzero) (fsuc fzero) refl = refl

orth₈ₗ5 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₈ₗ5 c k) ⊗ (ω₈ (path-nth (((ε ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₈ₗ5 q)) k)) ≡ T₀
orth₈ₗ5 fzero fzero = refl
orth₈ₗ5 fzero (fsuc fzero) = refl

hyp₈ₗ5 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₈ₗ5 c k) ⊗ (T₈ k y z))) r → 6 ≤ r
hyp₈ₗ5 = line-bound≡ B₈ A₈ₗ5 6 refl

--   叶子 6: 路径 (2, 2), mask 选第 [0, 1] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [1, 0]; popcount 2）, h = (1, 1), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₈ₗ6 : Fin 1 → Fin 2 → Trit
A₈ₗ6 fzero fzero = T₁
A₈ₗ6 fzero (fsuc fzero) = T₁

M₈ₗ6 : Fin 2 → Fin 2
M₈ₗ6 fzero = (fsuc fzero)
M₈ₗ6 (fsuc fzero) = fzero

M₈ₗ6-inj : ∀ q q′ → M₈ₗ6 q ≡ M₈ₗ6 q′ → q ≡ q′
M₈ₗ6-inj fzero fzero refl = refl
M₈ₗ6-inj fzero (fsuc fzero) ()
M₈ₗ6-inj (fsuc fzero) fzero ()
M₈ₗ6-inj (fsuc fzero) (fsuc fzero) refl = refl

orth₈ₗ6 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₈ₗ6 c k) ⊗ (ω₈ (path-nth ((ε ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (M₈ₗ6 q)) k)) ≡ T₀
orth₈ₗ6 fzero fzero = refl
orth₈ₗ6 fzero (fsuc fzero) = refl

hyp₈ₗ6 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₈ₗ6 c k) ⊗ (T₈ k y z))) r → 6 ≤ r
hyp₈ₗ6 = line-bound≡ B₈ A₈ₗ6 6 refl

--   叶子 7: 路径 (3, 0, 0), mask 选第 [1, 2] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [1, 0]; popcount 2）, h = (1, 0), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₈ₗ7 : Fin 1 → Fin 2 → Trit
A₈ₗ7 fzero fzero = T₁
A₈ₗ7 fzero (fsuc fzero) = T₀

M₈ₗ7 : Fin 2 → Fin 3
M₈ₗ7 fzero = (fsuc fzero)
M₈ₗ7 (fsuc fzero) = fzero

M₈ₗ7-inj : ∀ q q′ → M₈ₗ7 q ≡ M₈ₗ7 q′ → q ≡ q′
M₈ₗ7-inj fzero fzero refl = refl
M₈ₗ7-inj fzero (fsuc fzero) ()
M₈ₗ7-inj (fsuc fzero) fzero ()
M₈ₗ7-inj (fsuc fzero) (fsuc fzero) refl = refl

orth₈ₗ7 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₈ₗ7 c k) ⊗ (ω₈ (path-nth (((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ fzero) ▷ fzero) (M₈ₗ7 q)) k)) ≡ T₀
orth₈ₗ7 fzero fzero = refl
orth₈ₗ7 fzero (fsuc fzero) = refl

hyp₈ₗ7 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₈ₗ7 c k) ⊗ (T₈ k y z))) r → 6 ≤ r
hyp₈ₗ7 = line-bound≡ B₈ A₈ₗ7 6 refl

--   叶子 8: 路径 (3, 1, 0, 0), mask 选第 [2, 3] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [1, 0]; popcount 2）, h = (1, 0), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₈ₗ8 : Fin 1 → Fin 2 → Trit
A₈ₗ8 fzero fzero = T₁
A₈ₗ8 fzero (fsuc fzero) = T₀

M₈ₗ8 : Fin 2 → Fin 4
M₈ₗ8 fzero = (fsuc fzero)
M₈ₗ8 (fsuc fzero) = fzero

M₈ₗ8-inj : ∀ q q′ → M₈ₗ8 q ≡ M₈ₗ8 q′ → q ≡ q′
M₈ₗ8-inj fzero fzero refl = refl
M₈ₗ8-inj fzero (fsuc fzero) ()
M₈ₗ8-inj (fsuc fzero) fzero ()
M₈ₗ8-inj (fsuc fzero) (fsuc fzero) refl = refl

orth₈ₗ8 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₈ₗ8 c k) ⊗ (ω₈ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ fzero) ▷ fzero) (M₈ₗ8 q)) k)) ≡ T₀
orth₈ₗ8 fzero fzero = refl
orth₈ₗ8 fzero (fsuc fzero) = refl

hyp₈ₗ8 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₈ₗ8 c k) ⊗ (T₈ k y z))) r → 6 ≤ r
hyp₈ₗ8 = line-bound≡ B₈ A₈ₗ8 6 refl

--   叶子 9: 路径 (3, 1, 1), mask 选第 [1, 2] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [1, 0]; popcount 2）, h = (0, 1), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₈ₗ9 : Fin 1 → Fin 2 → Trit
A₈ₗ9 fzero fzero = T₀
A₈ₗ9 fzero (fsuc fzero) = T₁

M₈ₗ9 : Fin 2 → Fin 3
M₈ₗ9 fzero = (fsuc fzero)
M₈ₗ9 (fsuc fzero) = fzero

M₈ₗ9-inj : ∀ q q′ → M₈ₗ9 q ≡ M₈ₗ9 q′ → q ≡ q′
M₈ₗ9-inj fzero fzero refl = refl
M₈ₗ9-inj fzero (fsuc fzero) ()
M₈ₗ9-inj (fsuc fzero) fzero ()
M₈ₗ9-inj (fsuc fzero) (fsuc fzero) refl = refl

orth₈ₗ9 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₈ₗ9 c k) ⊗ (ω₈ (path-nth (((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₈ₗ9 q)) k)) ≡ T₀
orth₈ₗ9 fzero fzero = refl
orth₈ₗ9 fzero (fsuc fzero) = refl

hyp₈ₗ9 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₈ₗ9 c k) ⊗ (T₈ k y z))) r → 6 ≤ r
hyp₈ₗ9 = line-bound≡ B₈ A₈ₗ9 6 refl

--   叶子 10: 路径 (3, 2, 0, 0), mask 选第 [2, 3] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [1, 0]; popcount 2）, h = (1, 0), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₈ₗ10 : Fin 1 → Fin 2 → Trit
A₈ₗ10 fzero fzero = T₁
A₈ₗ10 fzero (fsuc fzero) = T₀

M₈ₗ10 : Fin 2 → Fin 4
M₈ₗ10 fzero = (fsuc fzero)
M₈ₗ10 (fsuc fzero) = fzero

M₈ₗ10-inj : ∀ q q′ → M₈ₗ10 q ≡ M₈ₗ10 q′ → q ≡ q′
M₈ₗ10-inj fzero fzero refl = refl
M₈ₗ10-inj fzero (fsuc fzero) ()
M₈ₗ10-inj (fsuc fzero) fzero ()
M₈ₗ10-inj (fsuc fzero) (fsuc fzero) refl = refl

orth₈ₗ10 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₈ₗ10 c k) ⊗ (ω₈ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ fzero) ▷ fzero) (M₈ₗ10 q)) k)) ≡ T₀
orth₈ₗ10 fzero fzero = refl
orth₈ₗ10 fzero (fsuc fzero) = refl

hyp₈ₗ10 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₈ₗ10 c k) ⊗ (T₈ k y z))) r → 6 ≤ r
hyp₈ₗ10 = line-bound≡ B₈ A₈ₗ10 6 refl

--   叶子 11: 路径 (3, 2, 1, 0, 0), mask 选第 [3, 4] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [1, 0]; popcount 2）, h = (1, 0), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₈ₗ11 : Fin 1 → Fin 2 → Trit
A₈ₗ11 fzero fzero = T₁
A₈ₗ11 fzero (fsuc fzero) = T₀

M₈ₗ11 : Fin 2 → Fin 5
M₈ₗ11 fzero = (fsuc fzero)
M₈ₗ11 (fsuc fzero) = fzero

M₈ₗ11-inj : ∀ q q′ → M₈ₗ11 q ≡ M₈ₗ11 q′ → q ≡ q′
M₈ₗ11-inj fzero fzero refl = refl
M₈ₗ11-inj fzero (fsuc fzero) ()
M₈ₗ11-inj (fsuc fzero) fzero ()
M₈ₗ11-inj (fsuc fzero) (fsuc fzero) refl = refl

orth₈ₗ11 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₈ₗ11 c k) ⊗ (ω₈ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ fzero) ▷ fzero) (M₈ₗ11 q)) k)) ≡ T₀
orth₈ₗ11 fzero fzero = refl
orth₈ₗ11 fzero (fsuc fzero) = refl

hyp₈ₗ11 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₈ₗ11 c k) ⊗ (T₈ k y z))) r → 6 ≤ r
hyp₈ₗ11 = line-bound≡ B₈ A₈ₗ11 6 refl

--   叶子 12: 路径 (3, 2, 1, 1), mask 选第 [2, 3] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [1, 0]; popcount 2）, h = (0, 1), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₈ₗ12 : Fin 1 → Fin 2 → Trit
A₈ₗ12 fzero fzero = T₀
A₈ₗ12 fzero (fsuc fzero) = T₁

M₈ₗ12 : Fin 2 → Fin 4
M₈ₗ12 fzero = (fsuc fzero)
M₈ₗ12 (fsuc fzero) = fzero

M₈ₗ12-inj : ∀ q q′ → M₈ₗ12 q ≡ M₈ₗ12 q′ → q ≡ q′
M₈ₗ12-inj fzero fzero refl = refl
M₈ₗ12-inj fzero (fsuc fzero) ()
M₈ₗ12-inj (fsuc fzero) fzero ()
M₈ₗ12-inj (fsuc fzero) (fsuc fzero) refl = refl

orth₈ₗ12 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₈ₗ12 c k) ⊗ (ω₈ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₈ₗ12 q)) k)) ≡ T₀
orth₈ₗ12 fzero fzero = refl
orth₈ₗ12 fzero (fsuc fzero) = refl

hyp₈ₗ12 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₈ₗ12 c k) ⊗ (T₈ k y z))) r → 6 ≤ r
hyp₈ₗ12 = line-bound≡ B₈ A₈ₗ12 6 refl

--   叶子 13: 路径 (3, 2, 2), mask 选第 [1, 2] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [1, 0]; popcount 2）, h = (1, 1), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₈ₗ13 : Fin 1 → Fin 2 → Trit
A₈ₗ13 fzero fzero = T₁
A₈ₗ13 fzero (fsuc fzero) = T₁

M₈ₗ13 : Fin 2 → Fin 3
M₈ₗ13 fzero = (fsuc fzero)
M₈ₗ13 (fsuc fzero) = fzero

M₈ₗ13-inj : ∀ q q′ → M₈ₗ13 q ≡ M₈ₗ13 q′ → q ≡ q′
M₈ₗ13-inj fzero fzero refl = refl
M₈ₗ13-inj fzero (fsuc fzero) ()
M₈ₗ13-inj (fsuc fzero) fzero ()
M₈ₗ13-inj (fsuc fzero) (fsuc fzero) refl = refl

orth₈ₗ13 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₈ₗ13 c k) ⊗ (ω₈ (path-nth (((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (M₈ₗ13 q)) k)) ≡ T₀
orth₈ₗ13 fzero fzero = refl
orth₈ₗ13 fzero (fsuc fzero) = refl

hyp₈ₗ13 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₈ₗ13 c k) ⊗ (T₈ k y z))) r → 6 ≤ r
hyp₈ₗ13 = line-bound≡ B₈ A₈ₗ13 6 refl

--   叶子 14: 路径 (3, 3), mask 选第 [0, 1] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [1, 0]; popcount 2）, h = (2, 1), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₈ₗ14 : Fin 1 → Fin 2 → Trit
A₈ₗ14 fzero fzero = T₂
A₈ₗ14 fzero (fsuc fzero) = T₁

M₈ₗ14 : Fin 2 → Fin 2
M₈ₗ14 fzero = (fsuc fzero)
M₈ₗ14 (fsuc fzero) = fzero

M₈ₗ14-inj : ∀ q q′ → M₈ₗ14 q ≡ M₈ₗ14 q′ → q ≡ q′
M₈ₗ14-inj fzero fzero refl = refl
M₈ₗ14-inj fzero (fsuc fzero) ()
M₈ₗ14-inj (fsuc fzero) fzero ()
M₈ₗ14-inj (fsuc fzero) (fsuc fzero) refl = refl

orth₈ₗ14 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₈ₗ14 c k) ⊗ (ω₈ (path-nth ((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (M₈ₗ14 q)) k)) ≡ T₀
orth₈ₗ14 fzero fzero = refl
orth₈ₗ14 fzero (fsuc fzero) = refl

hyp₈ₗ14 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₈ₗ14 c k) ⊗ (T₈ k y z))) r → 6 ≤ r
hyp₈ₗ14 = line-bound≡ B₈ A₈ₗ14 6 refl

-- 树（与验证端的 DFS 逐条一致）
tree₈ : BT 4 8 2 ω₈ (Pos 3) (Out 3) T₈ zero ε 4
tree₈ = node ((s≤s (s≤s z≤n)))
  (λ {
    fzero h → node ((s≤s (s≤s (s≤s z≤n))))
    (λ {
      fzero h → leaf 1 2 A₈ₗ0 M₈ₗ0 M₈ₗ0-inj orth₈ₗ0 6 hyp₈ₗ0 ≤-refl
      ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
      ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
      ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
     })
    ; (fsuc fzero) h → node ((s≤s (s≤s (s≤s z≤n))))
    (λ {
      fzero h → node ((s≤s (s≤s (s≤s (s≤s z≤n)))))
      (λ {
        fzero h → leaf 1 2 A₈ₗ1 M₈ₗ1 M₈ₗ1-inj orth₈ₗ1 6 hyp₈ₗ1 ≤-refl
        ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
        ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
        ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
       })
      ; (fsuc fzero) h → leaf 1 2 A₈ₗ2 M₈ₗ2 M₈ₗ2-inj orth₈ₗ2 6 hyp₈ₗ2 ≤-refl
      ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 2 2 (s≤s (s≤s z≤n)) h)
      ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 2 3 (s≤s (s≤s z≤n)) h)
     })
    ; (fsuc (fsuc fzero)) h → node ((s≤s (s≤s (s≤s z≤n))))
    (λ {
      fzero h → node ((s≤s (s≤s (s≤s (s≤s z≤n)))))
      (λ {
        fzero h → leaf 1 2 A₈ₗ3 M₈ₗ3 M₈ₗ3-inj orth₈ₗ3 6 hyp₈ₗ3 ≤-refl
        ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
        ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
        ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
       })
      ; (fsuc fzero) h → node ((s≤s (s≤s (s≤s (s≤s z≤n)))))
      (λ {
        fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → leaf 1 2 A₈ₗ4 M₈ₗ4 M₈ₗ4-inj orth₈ₗ4 6 hyp₈ₗ4 ≤-refl
          ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
         })
        ; (fsuc fzero) h → leaf 1 2 A₈ₗ5 M₈ₗ5 M₈ₗ5-inj orth₈ₗ5 6 hyp₈ₗ5 ≤-refl
        ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 2 2 (s≤s (s≤s z≤n)) h)
        ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 2 3 (s≤s (s≤s z≤n)) h)
       })
      ; (fsuc (fsuc fzero)) h → leaf 1 2 A₈ₗ6 M₈ₗ6 M₈ₗ6-inj orth₈ₗ6 6 hyp₈ₗ6 ≤-refl
      ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 3 3 (s≤s (s≤s (s≤s z≤n))) h)
     })
    ; (fsuc (fsuc (fsuc fzero))) h → node ((s≤s (s≤s (s≤s z≤n))))
    (λ {
      fzero h → node ((s≤s (s≤s (s≤s (s≤s z≤n)))))
      (λ {
        fzero h → leaf 1 2 A₈ₗ7 M₈ₗ7 M₈ₗ7-inj orth₈ₗ7 6 hyp₈ₗ7 ≤-refl
        ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
        ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
        ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
       })
      ; (fsuc fzero) h → node ((s≤s (s≤s (s≤s (s≤s z≤n)))))
      (λ {
        fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → leaf 1 2 A₈ₗ8 M₈ₗ8 M₈ₗ8-inj orth₈ₗ8 6 hyp₈ₗ8 ≤-refl
          ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
         })
        ; (fsuc fzero) h → leaf 1 2 A₈ₗ9 M₈ₗ9 M₈ₗ9-inj orth₈ₗ9 6 hyp₈ₗ9 ≤-refl
        ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 2 2 (s≤s (s≤s z≤n)) h)
        ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 2 3 (s≤s (s≤s z≤n)) h)
       })
      ; (fsuc (fsuc fzero)) h → node ((s≤s (s≤s (s≤s (s≤s z≤n)))))
      (λ {
        fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → leaf 1 2 A₈ₗ10 M₈ₗ10 M₈ₗ10-inj orth₈ₗ10 6 hyp₈ₗ10 ≤-refl
          ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
         })
        ; (fsuc fzero) h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → leaf 1 2 A₈ₗ11 M₈ₗ11 M₈ₗ11-inj orth₈ₗ11 6 hyp₈ₗ11 ≤-refl
            ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
           })
          ; (fsuc fzero) h → leaf 1 2 A₈ₗ12 M₈ₗ12 M₈ₗ12-inj orth₈ₗ12 6 hyp₈ₗ12 ≤-refl
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 2 2 (s≤s (s≤s z≤n)) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 2 3 (s≤s (s≤s z≤n)) h)
         })
        ; (fsuc (fsuc fzero)) h → leaf 1 2 A₈ₗ13 M₈ₗ13 M₈ₗ13-inj orth₈ₗ13 6 hyp₈ₗ13 ≤-refl
        ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 3 3 (s≤s (s≤s (s≤s z≤n))) h)
       })
      ; (fsuc (fsuc (fsuc fzero))) h → leaf 1 2 A₈ₗ14 M₈ₗ14 M₈ₗ14-inj orth₈ₗ14 6 hyp₈ₗ14 ≤-refl
     })
   })

-- ★★ 轨道 8 上的张量至少 8 项
V₈-bound : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₈) r → 8 ≤ r
V₈-bound r ρ = bt-sound ω₈ (Pos 3) (Out 3) T₈ fzero cov₈ tree₈ r (rank-ix B₈ ρ)

--------------------------------------------------------------------------------
-- §3 轨道 11: 002010100, 000000001, 界 10
--------------------------------------------------------------------------------

B₁₁ : Fin 2 → Mat₃
B₁₁ fzero i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₁₁ (fsuc fzero) i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero)))))

T₁₁ : Fin 2 → Pos 3 → Out 3 → Trit
T₁₁ = ix B₁₁

-- 四条候选限制到 V 上的泛函: (2, 0), (0, 1), (2, 1), (1, 1)
ω₁₁ : Fin 4 → Fin 2 → Trit
ω₁₁ fzero = vec₂ T₂ T₀
ω₁₁ (fsuc fzero) = vec₂ T₀ T₁
ω₁₁ (fsuc (fsuc fzero)) = vec₂ T₂ T₁
ω₁₁ (fsuc (fsuc (fsuc fzero))) = vec₂ T₁ T₁

-- 覆盖表: 8 个非零向量各自与哪条候选成比例
go₁₁ : (a₀ a₁ : Trit) → ∀ (a : Fin 2 → Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ →
  Σ (Fin 2) (λ k → (a k) ≢ T₀) → Σ (Fin 4) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₁₁ i k))))
go₁₁ T₀ T₀ a e₀ e₁ (k , hk) = ⊥-elim (hk (all-zero₂ a e₀ e₁ k))
go₁₁ T₀ T₁ a e₀ e₁ _ = ((fsuc fzero) , T₁ , λ k → trans (vec-ext₂ a T₀ T₁ e₀ e₁ k) (tab-eq₂ T₀ T₁ T₁ (ω₁₁ (fsuc fzero)) refl refl k))
go₁₁ T₀ T₂ a e₀ e₁ _ = ((fsuc fzero) , T₂ , λ k → trans (vec-ext₂ a T₀ T₂ e₀ e₁ k) (tab-eq₂ T₀ T₂ T₂ (ω₁₁ (fsuc fzero)) refl refl k))
go₁₁ T₁ T₀ a e₀ e₁ _ = (fzero , T₂ , λ k → trans (vec-ext₂ a T₁ T₀ e₀ e₁ k) (tab-eq₂ T₁ T₀ T₂ (ω₁₁ fzero) refl refl k))
go₁₁ T₁ T₁ a e₀ e₁ _ = ((fsuc (fsuc (fsuc fzero))) , T₁ , λ k → trans (vec-ext₂ a T₁ T₁ e₀ e₁ k) (tab-eq₂ T₁ T₁ T₁ (ω₁₁ (fsuc (fsuc (fsuc fzero)))) refl refl k))
go₁₁ T₁ T₂ a e₀ e₁ _ = ((fsuc (fsuc fzero)) , T₂ , λ k → trans (vec-ext₂ a T₁ T₂ e₀ e₁ k) (tab-eq₂ T₁ T₂ T₂ (ω₁₁ (fsuc (fsuc fzero))) refl refl k))
go₁₁ T₂ T₀ a e₀ e₁ _ = (fzero , T₁ , λ k → trans (vec-ext₂ a T₂ T₀ e₀ e₁ k) (tab-eq₂ T₂ T₀ T₁ (ω₁₁ fzero) refl refl k))
go₁₁ T₂ T₁ a e₀ e₁ _ = ((fsuc (fsuc fzero)) , T₁ , λ k → trans (vec-ext₂ a T₂ T₁ e₀ e₁ k) (tab-eq₂ T₂ T₁ T₁ (ω₁₁ (fsuc (fsuc fzero))) refl refl k))
go₁₁ T₂ T₂ a e₀ e₁ _ = ((fsuc (fsuc (fsuc fzero))) , T₂ , λ k → trans (vec-ext₂ a T₂ T₂ e₀ e₁ k) (tab-eq₂ T₂ T₂ T₂ (ω₁₁ (fsuc (fsuc (fsuc fzero)))) refl refl k))

cov₁₁ : ∀ (a : Fin 2 → Trit) → Σ (Fin 2) (λ k → (a k) ≢ T₀) → Σ (Fin 4) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₁₁ i k))))
cov₁₁ a (k , hk) = go₁₁ (a fzero) (a (fsuc fzero)) a refl refl (k , hk)

-- 叶子（4 片）: 路径、mask 选中的格、直线在 V 的基上的坐标 h、直线上的矩阵 M = h₀·B₀ + h₁·B₁ 的秩、界 = 3·秩
-- （证书里叶子的目标轨道与界一并写在注释里; 内核只用到 A 与 hyp）
--   叶子 0: 路径 (0, 0, 0, 0, 0, 0, 0), mask 选第 [0, 1, 2, 3, 4, 5, 6] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [6, 5, 4, 3, 2, 1, 0]; popcount 7）, h = (0, 1), rk(M) = 1 → 界 3; 证书: 轨道 1（flatten, 3）
A₁₁ₗ0 : Fin 1 → Fin 2 → Trit
A₁₁ₗ0 fzero fzero = T₀
A₁₁ₗ0 fzero (fsuc fzero) = T₁

M₁₁ₗ0 : Fin 7 → Fin 7
M₁₁ₗ0 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₁₁ₗ0 (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₁₁ₗ0 (fsuc (fsuc fzero)) = (fsuc (fsuc (fsuc (fsuc fzero))))
M₁₁ₗ0 (fsuc (fsuc (fsuc fzero))) = (fsuc (fsuc (fsuc fzero)))
M₁₁ₗ0 (fsuc (fsuc (fsuc (fsuc fzero)))) = (fsuc (fsuc fzero))
M₁₁ₗ0 (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = (fsuc fzero)
M₁₁ₗ0 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = fzero

M₁₁ₗ0-inj : ∀ q q′ → M₁₁ₗ0 q ≡ M₁₁ₗ0 q′ → q ≡ q′
M₁₁ₗ0-inj fzero fzero refl = refl
M₁₁ₗ0-inj fzero (fsuc fzero) ()
M₁₁ₗ0-inj fzero (fsuc (fsuc fzero)) ()
M₁₁ₗ0-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₁₁ₗ0-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₁ₗ0-inj fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₁₁ₗ0-inj fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ()
M₁₁ₗ0-inj (fsuc fzero) fzero ()
M₁₁ₗ0-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₁ₗ0-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₁ₗ0-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₁₁ₗ0-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₁ₗ0-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₁₁ₗ0-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ()
M₁₁ₗ0-inj (fsuc (fsuc fzero)) fzero ()
M₁₁ₗ0-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₁ₗ0-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₁₁ₗ0-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₁₁ₗ0-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₁ₗ0-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₁₁ₗ0-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ()
M₁₁ₗ0-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₁₁ₗ0-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₁₁ₗ0-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₁₁ₗ0-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₁₁ₗ0-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₁ₗ0-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₁₁ₗ0-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ()
M₁₁ₗ0-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₁₁ₗ0-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₁₁ₗ0-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₁₁ₗ0-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₁₁ₗ0-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
M₁₁ₗ0-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₁₁ₗ0-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ()
M₁₁ₗ0-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero ()
M₁₁ₗ0-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) ()
M₁₁ₗ0-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) ()
M₁₁ₗ0-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) ()
M₁₁ₗ0-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₁ₗ0-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) refl = refl
M₁₁ₗ0-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ()
M₁₁ₗ0-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero ()
M₁₁ₗ0-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) ()
M₁₁ₗ0-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) ()
M₁₁ₗ0-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) ()
M₁₁ₗ0-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₁ₗ0-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₁₁ₗ0-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) refl = refl

orth₁₁ₗ0 : ∀ (c : Fin 1) (q : Fin 7) → sumFin (λ k → (A₁₁ₗ0 c k) ⊗ (ω₁₁ (path-nth (((((((ε ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₁ₗ0 q)) k)) ≡ T₀
orth₁₁ₗ0 fzero fzero = refl
orth₁₁ₗ0 fzero (fsuc fzero) = refl
orth₁₁ₗ0 fzero (fsuc (fsuc fzero)) = refl
orth₁₁ₗ0 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₁₁ₗ0 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
orth₁₁ₗ0 fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
orth₁₁ₗ0 fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl

hyp₁₁ₗ0 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₁ₗ0 c k) ⊗ (T₁₁ k y z))) r → 3 ≤ r
hyp₁₁ₗ0 = line-bound≡ B₁₁ A₁₁ₗ0 3 refl

--   叶子 1: 路径 (1,), mask 选第 [0] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [0]; popcount 1）, h = (1, 0), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₁ₗ1 : Fin 1 → Fin 2 → Trit
A₁₁ₗ1 fzero fzero = T₁
A₁₁ₗ1 fzero (fsuc fzero) = T₀

M₁₁ₗ1 : Fin 1 → Fin 1
M₁₁ₗ1 fzero = fzero

M₁₁ₗ1-inj : ∀ q q′ → M₁₁ₗ1 q ≡ M₁₁ₗ1 q′ → q ≡ q′
M₁₁ₗ1-inj fzero fzero refl = refl

orth₁₁ₗ1 : ∀ (c : Fin 1) (q : Fin 1) → sumFin (λ k → (A₁₁ₗ1 c k) ⊗ (ω₁₁ (path-nth (ε ▷ (fsuc fzero)) (M₁₁ₗ1 q)) k)) ≡ T₀
orth₁₁ₗ1 fzero fzero = refl

hyp₁₁ₗ1 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₁ₗ1 c k) ⊗ (T₁₁ k y z))) r → 9 ≤ r
hyp₁₁ₗ1 = line-bound≡ B₁₁ A₁₁ₗ1 9 refl

--   叶子 2: 路径 (2,), mask 选第 [0] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [0]; popcount 1）, h = (1, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₁ₗ2 : Fin 1 → Fin 2 → Trit
A₁₁ₗ2 fzero fzero = T₁
A₁₁ₗ2 fzero (fsuc fzero) = T₁

M₁₁ₗ2 : Fin 1 → Fin 1
M₁₁ₗ2 fzero = fzero

M₁₁ₗ2-inj : ∀ q q′ → M₁₁ₗ2 q ≡ M₁₁ₗ2 q′ → q ≡ q′
M₁₁ₗ2-inj fzero fzero refl = refl

orth₁₁ₗ2 : ∀ (c : Fin 1) (q : Fin 1) → sumFin (λ k → (A₁₁ₗ2 c k) ⊗ (ω₁₁ (path-nth (ε ▷ (fsuc (fsuc fzero))) (M₁₁ₗ2 q)) k)) ≡ T₀
orth₁₁ₗ2 fzero fzero = refl

hyp₁₁ₗ2 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₁ₗ2 c k) ⊗ (T₁₁ k y z))) r → 9 ≤ r
hyp₁₁ₗ2 = line-bound≡ B₁₁ A₁₁ₗ2 9 refl

--   叶子 3: 路径 (3,), mask 选第 [0] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [0]; popcount 1）, h = (2, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₁ₗ3 : Fin 1 → Fin 2 → Trit
A₁₁ₗ3 fzero fzero = T₂
A₁₁ₗ3 fzero (fsuc fzero) = T₁

M₁₁ₗ3 : Fin 1 → Fin 1
M₁₁ₗ3 fzero = fzero

M₁₁ₗ3-inj : ∀ q q′ → M₁₁ₗ3 q ≡ M₁₁ₗ3 q′ → q ≡ q′
M₁₁ₗ3-inj fzero fzero refl = refl

orth₁₁ₗ3 : ∀ (c : Fin 1) (q : Fin 1) → sumFin (λ k → (A₁₁ₗ3 c k) ⊗ (ω₁₁ (path-nth (ε ▷ (fsuc (fsuc (fsuc fzero)))) (M₁₁ₗ3 q)) k)) ≡ T₀
orth₁₁ₗ3 fzero fzero = refl

hyp₁₁ₗ3 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₁ₗ3 c k) ⊗ (T₁₁ k y z))) r → 9 ≤ r
hyp₁₁ₗ3 = line-bound≡ B₁₁ A₁₁ₗ3 9 refl

-- 树（与验证端的 DFS 逐条一致）
tree₁₁ : BT 4 10 2 ω₁₁ (Pos 3) (Out 3) T₁₁ zero ε 4
tree₁₁ = node ((s≤s (s≤s z≤n)))
  (λ {
    fzero h → node ((s≤s (s≤s (s≤s z≤n))))
    (λ {
      fzero h → node ((s≤s (s≤s (s≤s (s≤s z≤n)))))
      (λ {
        fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
            (λ {
              fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
              (λ {
                fzero h → leaf 1 7 A₁₁ₗ0 M₁₁ₗ0 M₁₁ₗ0-inj orth₁₁ₗ0 3 hyp₁₁ₗ0 ≤-refl
                ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
                ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
                ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
               })
              ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
              ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
              ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
             })
            ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
           })
          ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
         })
        ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
        ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
        ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
       })
      ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
      ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
      ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
     })
    ; (fsuc fzero) h → leaf 1 1 A₁₁ₗ1 M₁₁ₗ1 M₁₁ₗ1-inj orth₁₁ₗ1 9 hyp₁₁ₗ1 ≤-refl
    ; (fsuc (fsuc fzero)) h → leaf 1 1 A₁₁ₗ2 M₁₁ₗ2 M₁₁ₗ2-inj orth₁₁ₗ2 9 hyp₁₁ₗ2 ≤-refl
    ; (fsuc (fsuc (fsuc fzero))) h → leaf 1 1 A₁₁ₗ3 M₁₁ₗ3 M₁₁ₗ3-inj orth₁₁ₗ3 9 hyp₁₁ₗ3 ≤-refl
   })

-- ★★ 轨道 11 上的张量至少 10 项
V₁₁-bound : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₁) r → 10 ≤ r
V₁₁-bound r ρ = bt-sound ω₁₁ (Pos 3) (Out 3) T₁₁ fzero cov₁₁ tree₁₁ r (rank-ix B₁₁ ρ)

--------------------------------------------------------------------------------
-- §4 轨道 13: 002010100, 000002010, 界 11
--------------------------------------------------------------------------------

B₁₃ : Fin 2 → Mat₃
B₁₃ fzero i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₁₃ (fsuc fzero) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))

T₁₃ : Fin 2 → Pos 3 → Out 3 → Trit
T₁₃ = ix B₁₃

-- 四条候选限制到 V 上的泛函: (2, 0), (0, 2), (2, 2), (1, 2)
ω₁₃ : Fin 4 → Fin 2 → Trit
ω₁₃ fzero = vec₂ T₂ T₀
ω₁₃ (fsuc fzero) = vec₂ T₀ T₂
ω₁₃ (fsuc (fsuc fzero)) = vec₂ T₂ T₂
ω₁₃ (fsuc (fsuc (fsuc fzero))) = vec₂ T₁ T₂

-- 覆盖表: 8 个非零向量各自与哪条候选成比例
go₁₃ : (a₀ a₁ : Trit) → ∀ (a : Fin 2 → Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ →
  Σ (Fin 2) (λ k → (a k) ≢ T₀) → Σ (Fin 4) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₁₃ i k))))
go₁₃ T₀ T₀ a e₀ e₁ (k , hk) = ⊥-elim (hk (all-zero₂ a e₀ e₁ k))
go₁₃ T₀ T₁ a e₀ e₁ _ = ((fsuc fzero) , T₂ , λ k → trans (vec-ext₂ a T₀ T₁ e₀ e₁ k) (tab-eq₂ T₀ T₁ T₂ (ω₁₃ (fsuc fzero)) refl refl k))
go₁₃ T₀ T₂ a e₀ e₁ _ = ((fsuc fzero) , T₁ , λ k → trans (vec-ext₂ a T₀ T₂ e₀ e₁ k) (tab-eq₂ T₀ T₂ T₁ (ω₁₃ (fsuc fzero)) refl refl k))
go₁₃ T₁ T₀ a e₀ e₁ _ = (fzero , T₂ , λ k → trans (vec-ext₂ a T₁ T₀ e₀ e₁ k) (tab-eq₂ T₁ T₀ T₂ (ω₁₃ fzero) refl refl k))
go₁₃ T₁ T₁ a e₀ e₁ _ = ((fsuc (fsuc fzero)) , T₂ , λ k → trans (vec-ext₂ a T₁ T₁ e₀ e₁ k) (tab-eq₂ T₁ T₁ T₂ (ω₁₃ (fsuc (fsuc fzero))) refl refl k))
go₁₃ T₁ T₂ a e₀ e₁ _ = ((fsuc (fsuc (fsuc fzero))) , T₁ , λ k → trans (vec-ext₂ a T₁ T₂ e₀ e₁ k) (tab-eq₂ T₁ T₂ T₁ (ω₁₃ (fsuc (fsuc (fsuc fzero)))) refl refl k))
go₁₃ T₂ T₀ a e₀ e₁ _ = (fzero , T₁ , λ k → trans (vec-ext₂ a T₂ T₀ e₀ e₁ k) (tab-eq₂ T₂ T₀ T₁ (ω₁₃ fzero) refl refl k))
go₁₃ T₂ T₁ a e₀ e₁ _ = ((fsuc (fsuc (fsuc fzero))) , T₂ , λ k → trans (vec-ext₂ a T₂ T₁ e₀ e₁ k) (tab-eq₂ T₂ T₁ T₂ (ω₁₃ (fsuc (fsuc (fsuc fzero)))) refl refl k))
go₁₃ T₂ T₂ a e₀ e₁ _ = ((fsuc (fsuc fzero)) , T₁ , λ k → trans (vec-ext₂ a T₂ T₂ e₀ e₁ k) (tab-eq₂ T₂ T₂ T₁ (ω₁₃ (fsuc (fsuc fzero))) refl refl k))

cov₁₃ : ∀ (a : Fin 2 → Trit) → Σ (Fin 2) (λ k → (a k) ≢ T₀) → Σ (Fin 4) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₁₃ i k))))
cov₁₃ a (k , hk) = go₁₃ (a fzero) (a (fsuc fzero)) a refl refl (k , hk)

-- 叶子（15 片）: 路径、mask 选中的格、直线在 V 的基上的坐标 h、直线上的矩阵 M = h₀·B₀ + h₁·B₁ 的秩、界 = 3·秩
-- （证书里叶子的目标轨道与界一并写在注释里; 内核只用到 A 与 hyp）
--   叶子 0: 路径 (0, 0, 0, 0, 0), mask 选第 [0, 1, 2, 3, 4] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [4, 3, 2, 1, 0]; popcount 5）, h = (0, 1), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₁₃ₗ0 : Fin 1 → Fin 2 → Trit
A₁₃ₗ0 fzero fzero = T₀
A₁₃ₗ0 fzero (fsuc fzero) = T₁

M₁₃ₗ0 : Fin 5 → Fin 5
M₁₃ₗ0 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₁₃ₗ0 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₁₃ₗ0 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₁₃ₗ0 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₁₃ₗ0 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero

M₁₃ₗ0-inj : ∀ q q′ → M₁₃ₗ0 q ≡ M₁₃ₗ0 q′ → q ≡ q′
M₁₃ₗ0-inj fzero fzero refl = refl
M₁₃ₗ0-inj fzero (fsuc fzero) ()
M₁₃ₗ0-inj fzero (fsuc (fsuc fzero)) ()
M₁₃ₗ0-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₁₃ₗ0-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₃ₗ0-inj (fsuc fzero) fzero ()
M₁₃ₗ0-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₃ₗ0-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₃ₗ0-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₁₃ₗ0-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₃ₗ0-inj (fsuc (fsuc fzero)) fzero ()
M₁₃ₗ0-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₃ₗ0-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₁₃ₗ0-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₁₃ₗ0-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₃ₗ0-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₁₃ₗ0-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₁₃ₗ0-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₁₃ₗ0-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₁₃ₗ0-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₃ₗ0-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₁₃ₗ0-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₁₃ₗ0-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₁₃ₗ0-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₁₃ₗ0-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

orth₁₃ₗ0 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₁₃ₗ0 c k) ⊗ (ω₁₃ (path-nth (((((ε ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₃ₗ0 q)) k)) ≡ T₀
orth₁₃ₗ0 fzero fzero = refl
orth₁₃ₗ0 fzero (fsuc fzero) = refl
orth₁₃ₗ0 fzero (fsuc (fsuc fzero)) = refl
orth₁₃ₗ0 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₁₃ₗ0 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl

hyp₁₃ₗ0 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₃ₗ0 c k) ⊗ (T₁₃ k y z))) r → 6 ≤ r
hyp₁₃ₗ0 = line-bound≡ B₁₃ A₁₃ₗ0 6 refl

--   叶子 1: 路径 (1, 0, 0, 0, 0, 0), mask 选第 [1, 2, 3, 4, 5] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [4, 3, 2, 1, 0]; popcount 5）, h = (0, 1), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₁₃ₗ1 : Fin 1 → Fin 2 → Trit
A₁₃ₗ1 fzero fzero = T₀
A₁₃ₗ1 fzero (fsuc fzero) = T₁

M₁₃ₗ1 : Fin 5 → Fin 6
M₁₃ₗ1 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₁₃ₗ1 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₁₃ₗ1 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₁₃ₗ1 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₁₃ₗ1 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero

M₁₃ₗ1-inj : ∀ q q′ → M₁₃ₗ1 q ≡ M₁₃ₗ1 q′ → q ≡ q′
M₁₃ₗ1-inj fzero fzero refl = refl
M₁₃ₗ1-inj fzero (fsuc fzero) ()
M₁₃ₗ1-inj fzero (fsuc (fsuc fzero)) ()
M₁₃ₗ1-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₁₃ₗ1-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₃ₗ1-inj (fsuc fzero) fzero ()
M₁₃ₗ1-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₃ₗ1-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₃ₗ1-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₁₃ₗ1-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₃ₗ1-inj (fsuc (fsuc fzero)) fzero ()
M₁₃ₗ1-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₃ₗ1-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₁₃ₗ1-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₁₃ₗ1-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₃ₗ1-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₁₃ₗ1-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₁₃ₗ1-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₁₃ₗ1-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₁₃ₗ1-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₃ₗ1-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₁₃ₗ1-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₁₃ₗ1-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₁₃ₗ1-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₁₃ₗ1-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

orth₁₃ₗ1 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₁₃ₗ1 c k) ⊗ (ω₁₃ (path-nth ((((((ε ▷ (fsuc fzero)) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₃ₗ1 q)) k)) ≡ T₀
orth₁₃ₗ1 fzero fzero = refl
orth₁₃ₗ1 fzero (fsuc fzero) = refl
orth₁₃ₗ1 fzero (fsuc (fsuc fzero)) = refl
orth₁₃ₗ1 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₁₃ₗ1 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl

hyp₁₃ₗ1 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₃ₗ1 c k) ⊗ (T₁₃ k y z))) r → 6 ≤ r
hyp₁₃ₗ1 = line-bound≡ B₁₃ A₁₃ₗ1 6 refl

--   叶子 2: 路径 (1, 1), mask 选第 [0, 1] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [1, 0]; popcount 2）, h = (1, 0), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₃ₗ2 : Fin 1 → Fin 2 → Trit
A₁₃ₗ2 fzero fzero = T₁
A₁₃ₗ2 fzero (fsuc fzero) = T₀

M₁₃ₗ2 : Fin 2 → Fin 2
M₁₃ₗ2 fzero = (fsuc fzero)
M₁₃ₗ2 (fsuc fzero) = fzero

M₁₃ₗ2-inj : ∀ q q′ → M₁₃ₗ2 q ≡ M₁₃ₗ2 q′ → q ≡ q′
M₁₃ₗ2-inj fzero fzero refl = refl
M₁₃ₗ2-inj fzero (fsuc fzero) ()
M₁₃ₗ2-inj (fsuc fzero) fzero ()
M₁₃ₗ2-inj (fsuc fzero) (fsuc fzero) refl = refl

orth₁₃ₗ2 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₁₃ₗ2 c k) ⊗ (ω₁₃ (path-nth ((ε ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₁₃ₗ2 q)) k)) ≡ T₀
orth₁₃ₗ2 fzero fzero = refl
orth₁₃ₗ2 fzero (fsuc fzero) = refl

hyp₁₃ₗ2 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₃ₗ2 c k) ⊗ (T₁₃ k y z))) r → 9 ≤ r
hyp₁₃ₗ2 = line-bound≡ B₁₃ A₁₃ₗ2 9 refl

--   叶子 3: 路径 (2, 0, 0, 0, 0, 0), mask 选第 [1, 2, 3, 4, 5] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [4, 3, 2, 1, 0]; popcount 5）, h = (0, 1), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₁₃ₗ3 : Fin 1 → Fin 2 → Trit
A₁₃ₗ3 fzero fzero = T₀
A₁₃ₗ3 fzero (fsuc fzero) = T₁

M₁₃ₗ3 : Fin 5 → Fin 6
M₁₃ₗ3 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₁₃ₗ3 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₁₃ₗ3 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₁₃ₗ3 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₁₃ₗ3 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero

M₁₃ₗ3-inj : ∀ q q′ → M₁₃ₗ3 q ≡ M₁₃ₗ3 q′ → q ≡ q′
M₁₃ₗ3-inj fzero fzero refl = refl
M₁₃ₗ3-inj fzero (fsuc fzero) ()
M₁₃ₗ3-inj fzero (fsuc (fsuc fzero)) ()
M₁₃ₗ3-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₁₃ₗ3-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₃ₗ3-inj (fsuc fzero) fzero ()
M₁₃ₗ3-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₃ₗ3-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₃ₗ3-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₁₃ₗ3-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₃ₗ3-inj (fsuc (fsuc fzero)) fzero ()
M₁₃ₗ3-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₃ₗ3-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₁₃ₗ3-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₁₃ₗ3-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₃ₗ3-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₁₃ₗ3-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₁₃ₗ3-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₁₃ₗ3-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₁₃ₗ3-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₃ₗ3-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₁₃ₗ3-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₁₃ₗ3-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₁₃ₗ3-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₁₃ₗ3-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

orth₁₃ₗ3 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₁₃ₗ3 c k) ⊗ (ω₁₃ (path-nth ((((((ε ▷ (fsuc (fsuc fzero))) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₃ₗ3 q)) k)) ≡ T₀
orth₁₃ₗ3 fzero fzero = refl
orth₁₃ₗ3 fzero (fsuc fzero) = refl
orth₁₃ₗ3 fzero (fsuc (fsuc fzero)) = refl
orth₁₃ₗ3 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₁₃ₗ3 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl

hyp₁₃ₗ3 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₃ₗ3 c k) ⊗ (T₁₃ k y z))) r → 6 ≤ r
hyp₁₃ₗ3 = line-bound≡ B₁₃ A₁₃ₗ3 6 refl

--   叶子 4: 路径 (2, 1, 0, 0, 0, 0, 0), mask 选第 [2, 3, 4, 5, 6] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [4, 3, 2, 1, 0]; popcount 5）, h = (0, 1), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₁₃ₗ4 : Fin 1 → Fin 2 → Trit
A₁₃ₗ4 fzero fzero = T₀
A₁₃ₗ4 fzero (fsuc fzero) = T₁

M₁₃ₗ4 : Fin 5 → Fin 7
M₁₃ₗ4 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₁₃ₗ4 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₁₃ₗ4 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₁₃ₗ4 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₁₃ₗ4 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero

M₁₃ₗ4-inj : ∀ q q′ → M₁₃ₗ4 q ≡ M₁₃ₗ4 q′ → q ≡ q′
M₁₃ₗ4-inj fzero fzero refl = refl
M₁₃ₗ4-inj fzero (fsuc fzero) ()
M₁₃ₗ4-inj fzero (fsuc (fsuc fzero)) ()
M₁₃ₗ4-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₁₃ₗ4-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₃ₗ4-inj (fsuc fzero) fzero ()
M₁₃ₗ4-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₃ₗ4-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₃ₗ4-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₁₃ₗ4-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₃ₗ4-inj (fsuc (fsuc fzero)) fzero ()
M₁₃ₗ4-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₃ₗ4-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₁₃ₗ4-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₁₃ₗ4-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₃ₗ4-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₁₃ₗ4-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₁₃ₗ4-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₁₃ₗ4-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₁₃ₗ4-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₃ₗ4-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₁₃ₗ4-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₁₃ₗ4-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₁₃ₗ4-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₁₃ₗ4-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

orth₁₃ₗ4 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₁₃ₗ4 c k) ⊗ (ω₁₃ (path-nth (((((((ε ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₃ₗ4 q)) k)) ≡ T₀
orth₁₃ₗ4 fzero fzero = refl
orth₁₃ₗ4 fzero (fsuc fzero) = refl
orth₁₃ₗ4 fzero (fsuc (fsuc fzero)) = refl
orth₁₃ₗ4 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₁₃ₗ4 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl

hyp₁₃ₗ4 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₃ₗ4 c k) ⊗ (T₁₃ k y z))) r → 6 ≤ r
hyp₁₃ₗ4 = line-bound≡ B₁₃ A₁₃ₗ4 6 refl

--   叶子 5: 路径 (2, 1, 1), mask 选第 [1, 2] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [1, 0]; popcount 2）, h = (1, 0), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₃ₗ5 : Fin 1 → Fin 2 → Trit
A₁₃ₗ5 fzero fzero = T₁
A₁₃ₗ5 fzero (fsuc fzero) = T₀

M₁₃ₗ5 : Fin 2 → Fin 3
M₁₃ₗ5 fzero = (fsuc fzero)
M₁₃ₗ5 (fsuc fzero) = fzero

M₁₃ₗ5-inj : ∀ q q′ → M₁₃ₗ5 q ≡ M₁₃ₗ5 q′ → q ≡ q′
M₁₃ₗ5-inj fzero fzero refl = refl
M₁₃ₗ5-inj fzero (fsuc fzero) ()
M₁₃ₗ5-inj (fsuc fzero) fzero ()
M₁₃ₗ5-inj (fsuc fzero) (fsuc fzero) refl = refl

orth₁₃ₗ5 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₁₃ₗ5 c k) ⊗ (ω₁₃ (path-nth (((ε ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₁₃ₗ5 q)) k)) ≡ T₀
orth₁₃ₗ5 fzero fzero = refl
orth₁₃ₗ5 fzero (fsuc fzero) = refl

hyp₁₃ₗ5 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₃ₗ5 c k) ⊗ (T₁₃ k y z))) r → 9 ≤ r
hyp₁₃ₗ5 = line-bound≡ B₁₃ A₁₃ₗ5 9 refl

--   叶子 6: 路径 (2, 2), mask 选第 [0, 1] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [1, 0]; popcount 2）, h = (2, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₃ₗ6 : Fin 1 → Fin 2 → Trit
A₁₃ₗ6 fzero fzero = T₂
A₁₃ₗ6 fzero (fsuc fzero) = T₁

M₁₃ₗ6 : Fin 2 → Fin 2
M₁₃ₗ6 fzero = (fsuc fzero)
M₁₃ₗ6 (fsuc fzero) = fzero

M₁₃ₗ6-inj : ∀ q q′ → M₁₃ₗ6 q ≡ M₁₃ₗ6 q′ → q ≡ q′
M₁₃ₗ6-inj fzero fzero refl = refl
M₁₃ₗ6-inj fzero (fsuc fzero) ()
M₁₃ₗ6-inj (fsuc fzero) fzero ()
M₁₃ₗ6-inj (fsuc fzero) (fsuc fzero) refl = refl

orth₁₃ₗ6 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₁₃ₗ6 c k) ⊗ (ω₁₃ (path-nth ((ε ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (M₁₃ₗ6 q)) k)) ≡ T₀
orth₁₃ₗ6 fzero fzero = refl
orth₁₃ₗ6 fzero (fsuc fzero) = refl

hyp₁₃ₗ6 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₃ₗ6 c k) ⊗ (T₁₃ k y z))) r → 9 ≤ r
hyp₁₃ₗ6 = line-bound≡ B₁₃ A₁₃ₗ6 9 refl

--   叶子 7: 路径 (3, 0, 0, 0, 0, 0), mask 选第 [1, 2, 3, 4, 5] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [4, 3, 2, 1, 0]; popcount 5）, h = (0, 1), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₁₃ₗ7 : Fin 1 → Fin 2 → Trit
A₁₃ₗ7 fzero fzero = T₀
A₁₃ₗ7 fzero (fsuc fzero) = T₁

M₁₃ₗ7 : Fin 5 → Fin 6
M₁₃ₗ7 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₁₃ₗ7 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₁₃ₗ7 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₁₃ₗ7 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₁₃ₗ7 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero

M₁₃ₗ7-inj : ∀ q q′ → M₁₃ₗ7 q ≡ M₁₃ₗ7 q′ → q ≡ q′
M₁₃ₗ7-inj fzero fzero refl = refl
M₁₃ₗ7-inj fzero (fsuc fzero) ()
M₁₃ₗ7-inj fzero (fsuc (fsuc fzero)) ()
M₁₃ₗ7-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₁₃ₗ7-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₃ₗ7-inj (fsuc fzero) fzero ()
M₁₃ₗ7-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₃ₗ7-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₃ₗ7-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₁₃ₗ7-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₃ₗ7-inj (fsuc (fsuc fzero)) fzero ()
M₁₃ₗ7-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₃ₗ7-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₁₃ₗ7-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₁₃ₗ7-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₃ₗ7-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₁₃ₗ7-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₁₃ₗ7-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₁₃ₗ7-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₁₃ₗ7-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₃ₗ7-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₁₃ₗ7-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₁₃ₗ7-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₁₃ₗ7-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₁₃ₗ7-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

orth₁₃ₗ7 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₁₃ₗ7 c k) ⊗ (ω₁₃ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₃ₗ7 q)) k)) ≡ T₀
orth₁₃ₗ7 fzero fzero = refl
orth₁₃ₗ7 fzero (fsuc fzero) = refl
orth₁₃ₗ7 fzero (fsuc (fsuc fzero)) = refl
orth₁₃ₗ7 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₁₃ₗ7 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl

hyp₁₃ₗ7 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₃ₗ7 c k) ⊗ (T₁₃ k y z))) r → 6 ≤ r
hyp₁₃ₗ7 = line-bound≡ B₁₃ A₁₃ₗ7 6 refl

--   叶子 8: 路径 (3, 1, 0, 0, 0, 0, 0), mask 选第 [2, 3, 4, 5, 6] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [4, 3, 2, 1, 0]; popcount 5）, h = (0, 1), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₁₃ₗ8 : Fin 1 → Fin 2 → Trit
A₁₃ₗ8 fzero fzero = T₀
A₁₃ₗ8 fzero (fsuc fzero) = T₁

M₁₃ₗ8 : Fin 5 → Fin 7
M₁₃ₗ8 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₁₃ₗ8 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₁₃ₗ8 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₁₃ₗ8 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₁₃ₗ8 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero

M₁₃ₗ8-inj : ∀ q q′ → M₁₃ₗ8 q ≡ M₁₃ₗ8 q′ → q ≡ q′
M₁₃ₗ8-inj fzero fzero refl = refl
M₁₃ₗ8-inj fzero (fsuc fzero) ()
M₁₃ₗ8-inj fzero (fsuc (fsuc fzero)) ()
M₁₃ₗ8-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₁₃ₗ8-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₃ₗ8-inj (fsuc fzero) fzero ()
M₁₃ₗ8-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₃ₗ8-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₃ₗ8-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₁₃ₗ8-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₃ₗ8-inj (fsuc (fsuc fzero)) fzero ()
M₁₃ₗ8-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₃ₗ8-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₁₃ₗ8-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₁₃ₗ8-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₃ₗ8-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₁₃ₗ8-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₁₃ₗ8-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₁₃ₗ8-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₁₃ₗ8-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₃ₗ8-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₁₃ₗ8-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₁₃ₗ8-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₁₃ₗ8-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₁₃ₗ8-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

orth₁₃ₗ8 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₁₃ₗ8 c k) ⊗ (ω₁₃ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₃ₗ8 q)) k)) ≡ T₀
orth₁₃ₗ8 fzero fzero = refl
orth₁₃ₗ8 fzero (fsuc fzero) = refl
orth₁₃ₗ8 fzero (fsuc (fsuc fzero)) = refl
orth₁₃ₗ8 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₁₃ₗ8 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl

hyp₁₃ₗ8 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₃ₗ8 c k) ⊗ (T₁₃ k y z))) r → 6 ≤ r
hyp₁₃ₗ8 = line-bound≡ B₁₃ A₁₃ₗ8 6 refl

--   叶子 9: 路径 (3, 1, 1), mask 选第 [1, 2] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [1, 0]; popcount 2）, h = (1, 0), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₃ₗ9 : Fin 1 → Fin 2 → Trit
A₁₃ₗ9 fzero fzero = T₁
A₁₃ₗ9 fzero (fsuc fzero) = T₀

M₁₃ₗ9 : Fin 2 → Fin 3
M₁₃ₗ9 fzero = (fsuc fzero)
M₁₃ₗ9 (fsuc fzero) = fzero

M₁₃ₗ9-inj : ∀ q q′ → M₁₃ₗ9 q ≡ M₁₃ₗ9 q′ → q ≡ q′
M₁₃ₗ9-inj fzero fzero refl = refl
M₁₃ₗ9-inj fzero (fsuc fzero) ()
M₁₃ₗ9-inj (fsuc fzero) fzero ()
M₁₃ₗ9-inj (fsuc fzero) (fsuc fzero) refl = refl

orth₁₃ₗ9 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₁₃ₗ9 c k) ⊗ (ω₁₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₁₃ₗ9 q)) k)) ≡ T₀
orth₁₃ₗ9 fzero fzero = refl
orth₁₃ₗ9 fzero (fsuc fzero) = refl

hyp₁₃ₗ9 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₃ₗ9 c k) ⊗ (T₁₃ k y z))) r → 9 ≤ r
hyp₁₃ₗ9 = line-bound≡ B₁₃ A₁₃ₗ9 9 refl

--   叶子 10: 路径 (3, 2, 0, 0, 0, 0, 0), mask 选第 [2, 3, 4, 5, 6] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [4, 3, 2, 1, 0]; popcount 5）, h = (0, 1), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₁₃ₗ10 : Fin 1 → Fin 2 → Trit
A₁₃ₗ10 fzero fzero = T₀
A₁₃ₗ10 fzero (fsuc fzero) = T₁

M₁₃ₗ10 : Fin 5 → Fin 7
M₁₃ₗ10 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₁₃ₗ10 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₁₃ₗ10 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₁₃ₗ10 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₁₃ₗ10 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero

M₁₃ₗ10-inj : ∀ q q′ → M₁₃ₗ10 q ≡ M₁₃ₗ10 q′ → q ≡ q′
M₁₃ₗ10-inj fzero fzero refl = refl
M₁₃ₗ10-inj fzero (fsuc fzero) ()
M₁₃ₗ10-inj fzero (fsuc (fsuc fzero)) ()
M₁₃ₗ10-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₁₃ₗ10-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₃ₗ10-inj (fsuc fzero) fzero ()
M₁₃ₗ10-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₃ₗ10-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₃ₗ10-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₁₃ₗ10-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₃ₗ10-inj (fsuc (fsuc fzero)) fzero ()
M₁₃ₗ10-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₃ₗ10-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₁₃ₗ10-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₁₃ₗ10-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₃ₗ10-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₁₃ₗ10-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₁₃ₗ10-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₁₃ₗ10-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₁₃ₗ10-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₃ₗ10-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₁₃ₗ10-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₁₃ₗ10-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₁₃ₗ10-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₁₃ₗ10-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

orth₁₃ₗ10 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₁₃ₗ10 c k) ⊗ (ω₁₃ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₃ₗ10 q)) k)) ≡ T₀
orth₁₃ₗ10 fzero fzero = refl
orth₁₃ₗ10 fzero (fsuc fzero) = refl
orth₁₃ₗ10 fzero (fsuc (fsuc fzero)) = refl
orth₁₃ₗ10 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₁₃ₗ10 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl

hyp₁₃ₗ10 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₃ₗ10 c k) ⊗ (T₁₃ k y z))) r → 6 ≤ r
hyp₁₃ₗ10 = line-bound≡ B₁₃ A₁₃ₗ10 6 refl

--   叶子 11: 路径 (3, 2, 1, 0, 0, 0, 0, 0), mask 选第 [3, 4, 5, 6, 7] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [4, 3, 2, 1, 0]; popcount 5）, h = (0, 1), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₁₃ₗ11 : Fin 1 → Fin 2 → Trit
A₁₃ₗ11 fzero fzero = T₀
A₁₃ₗ11 fzero (fsuc fzero) = T₁

M₁₃ₗ11 : Fin 5 → Fin 8
M₁₃ₗ11 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₁₃ₗ11 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₁₃ₗ11 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₁₃ₗ11 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₁₃ₗ11 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero

M₁₃ₗ11-inj : ∀ q q′ → M₁₃ₗ11 q ≡ M₁₃ₗ11 q′ → q ≡ q′
M₁₃ₗ11-inj fzero fzero refl = refl
M₁₃ₗ11-inj fzero (fsuc fzero) ()
M₁₃ₗ11-inj fzero (fsuc (fsuc fzero)) ()
M₁₃ₗ11-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₁₃ₗ11-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₃ₗ11-inj (fsuc fzero) fzero ()
M₁₃ₗ11-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₃ₗ11-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₃ₗ11-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₁₃ₗ11-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₃ₗ11-inj (fsuc (fsuc fzero)) fzero ()
M₁₃ₗ11-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₃ₗ11-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₁₃ₗ11-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₁₃ₗ11-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₃ₗ11-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₁₃ₗ11-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₁₃ₗ11-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₁₃ₗ11-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₁₃ₗ11-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₃ₗ11-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₁₃ₗ11-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₁₃ₗ11-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₁₃ₗ11-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₁₃ₗ11-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

orth₁₃ₗ11 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₁₃ₗ11 c k) ⊗ (ω₁₃ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₃ₗ11 q)) k)) ≡ T₀
orth₁₃ₗ11 fzero fzero = refl
orth₁₃ₗ11 fzero (fsuc fzero) = refl
orth₁₃ₗ11 fzero (fsuc (fsuc fzero)) = refl
orth₁₃ₗ11 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₁₃ₗ11 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl

hyp₁₃ₗ11 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₃ₗ11 c k) ⊗ (T₁₃ k y z))) r → 6 ≤ r
hyp₁₃ₗ11 = line-bound≡ B₁₃ A₁₃ₗ11 6 refl

--   叶子 12: 路径 (3, 2, 1, 1), mask 选第 [2, 3] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [1, 0]; popcount 2）, h = (1, 0), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₃ₗ12 : Fin 1 → Fin 2 → Trit
A₁₃ₗ12 fzero fzero = T₁
A₁₃ₗ12 fzero (fsuc fzero) = T₀

M₁₃ₗ12 : Fin 2 → Fin 4
M₁₃ₗ12 fzero = (fsuc fzero)
M₁₃ₗ12 (fsuc fzero) = fzero

M₁₃ₗ12-inj : ∀ q q′ → M₁₃ₗ12 q ≡ M₁₃ₗ12 q′ → q ≡ q′
M₁₃ₗ12-inj fzero fzero refl = refl
M₁₃ₗ12-inj fzero (fsuc fzero) ()
M₁₃ₗ12-inj (fsuc fzero) fzero ()
M₁₃ₗ12-inj (fsuc fzero) (fsuc fzero) refl = refl

orth₁₃ₗ12 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₁₃ₗ12 c k) ⊗ (ω₁₃ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₁₃ₗ12 q)) k)) ≡ T₀
orth₁₃ₗ12 fzero fzero = refl
orth₁₃ₗ12 fzero (fsuc fzero) = refl

hyp₁₃ₗ12 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₃ₗ12 c k) ⊗ (T₁₃ k y z))) r → 9 ≤ r
hyp₁₃ₗ12 = line-bound≡ B₁₃ A₁₃ₗ12 9 refl

--   叶子 13: 路径 (3, 2, 2), mask 选第 [1, 2] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [1, 0]; popcount 2）, h = (2, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₃ₗ13 : Fin 1 → Fin 2 → Trit
A₁₃ₗ13 fzero fzero = T₂
A₁₃ₗ13 fzero (fsuc fzero) = T₁

M₁₃ₗ13 : Fin 2 → Fin 3
M₁₃ₗ13 fzero = (fsuc fzero)
M₁₃ₗ13 (fsuc fzero) = fzero

M₁₃ₗ13-inj : ∀ q q′ → M₁₃ₗ13 q ≡ M₁₃ₗ13 q′ → q ≡ q′
M₁₃ₗ13-inj fzero fzero refl = refl
M₁₃ₗ13-inj fzero (fsuc fzero) ()
M₁₃ₗ13-inj (fsuc fzero) fzero ()
M₁₃ₗ13-inj (fsuc fzero) (fsuc fzero) refl = refl

orth₁₃ₗ13 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₁₃ₗ13 c k) ⊗ (ω₁₃ (path-nth (((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (M₁₃ₗ13 q)) k)) ≡ T₀
orth₁₃ₗ13 fzero fzero = refl
orth₁₃ₗ13 fzero (fsuc fzero) = refl

hyp₁₃ₗ13 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₃ₗ13 c k) ⊗ (T₁₃ k y z))) r → 9 ≤ r
hyp₁₃ₗ13 = line-bound≡ B₁₃ A₁₃ₗ13 9 refl

--   叶子 14: 路径 (3, 3), mask 选第 [0, 1] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [1, 0]; popcount 2）, h = (1, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₃ₗ14 : Fin 1 → Fin 2 → Trit
A₁₃ₗ14 fzero fzero = T₁
A₁₃ₗ14 fzero (fsuc fzero) = T₁

M₁₃ₗ14 : Fin 2 → Fin 2
M₁₃ₗ14 fzero = (fsuc fzero)
M₁₃ₗ14 (fsuc fzero) = fzero

M₁₃ₗ14-inj : ∀ q q′ → M₁₃ₗ14 q ≡ M₁₃ₗ14 q′ → q ≡ q′
M₁₃ₗ14-inj fzero fzero refl = refl
M₁₃ₗ14-inj fzero (fsuc fzero) ()
M₁₃ₗ14-inj (fsuc fzero) fzero ()
M₁₃ₗ14-inj (fsuc fzero) (fsuc fzero) refl = refl

orth₁₃ₗ14 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₁₃ₗ14 c k) ⊗ (ω₁₃ (path-nth ((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (M₁₃ₗ14 q)) k)) ≡ T₀
orth₁₃ₗ14 fzero fzero = refl
orth₁₃ₗ14 fzero (fsuc fzero) = refl

hyp₁₃ₗ14 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₃ₗ14 c k) ⊗ (T₁₃ k y z))) r → 9 ≤ r
hyp₁₃ₗ14 = line-bound≡ B₁₃ A₁₃ₗ14 9 refl

-- 树（与验证端的 DFS 逐条一致）
tree₁₃ : BT 4 11 2 ω₁₃ (Pos 3) (Out 3) T₁₃ zero ε 4
tree₁₃ = node ((s≤s (s≤s z≤n)))
  (λ {
    fzero h → node ((s≤s (s≤s (s≤s z≤n))))
    (λ {
      fzero h → node ((s≤s (s≤s (s≤s (s≤s z≤n)))))
      (λ {
        fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → leaf 1 5 A₁₃ₗ0 M₁₃ₗ0 M₁₃ₗ0-inj orth₁₃ₗ0 6 hyp₁₃ₗ0 ≤-refl
            ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
           })
          ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
         })
        ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
        ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
        ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
       })
      ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
      ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
      ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
     })
    ; (fsuc fzero) h → node ((s≤s (s≤s (s≤s z≤n))))
    (λ {
      fzero h → node ((s≤s (s≤s (s≤s (s≤s z≤n)))))
      (λ {
        fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
            (λ {
              fzero h → leaf 1 5 A₁₃ₗ1 M₁₃ₗ1 M₁₃ₗ1-inj orth₁₃ₗ1 6 hyp₁₃ₗ1 ≤-refl
              ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
              ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
              ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
             })
            ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
           })
          ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
         })
        ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
        ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
        ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
       })
      ; (fsuc fzero) h → leaf 1 2 A₁₃ₗ2 M₁₃ₗ2 M₁₃ₗ2-inj orth₁₃ₗ2 9 hyp₁₃ₗ2 ≤-refl
      ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 2 2 (s≤s (s≤s z≤n)) h)
      ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 2 3 (s≤s (s≤s z≤n)) h)
     })
    ; (fsuc (fsuc fzero)) h → node ((s≤s (s≤s (s≤s z≤n))))
    (λ {
      fzero h → node ((s≤s (s≤s (s≤s (s≤s z≤n)))))
      (λ {
        fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
            (λ {
              fzero h → leaf 1 5 A₁₃ₗ3 M₁₃ₗ3 M₁₃ₗ3-inj orth₁₃ₗ3 6 hyp₁₃ₗ3 ≤-refl
              ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
              ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
              ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
             })
            ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
           })
          ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
         })
        ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
        ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
        ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
       })
      ; (fsuc fzero) h → node ((s≤s (s≤s (s≤s (s≤s z≤n)))))
      (λ {
        fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
            (λ {
              fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
              (λ {
                fzero h → leaf 1 5 A₁₃ₗ4 M₁₃ₗ4 M₁₃ₗ4-inj orth₁₃ₗ4 6 hyp₁₃ₗ4 ≤-refl
                ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
                ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
                ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
               })
              ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
              ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
              ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
             })
            ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
           })
          ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
         })
        ; (fsuc fzero) h → leaf 1 2 A₁₃ₗ5 M₁₃ₗ5 M₁₃ₗ5-inj orth₁₃ₗ5 9 hyp₁₃ₗ5 ≤-refl
        ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 2 2 (s≤s (s≤s z≤n)) h)
        ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 2 3 (s≤s (s≤s z≤n)) h)
       })
      ; (fsuc (fsuc fzero)) h → leaf 1 2 A₁₃ₗ6 M₁₃ₗ6 M₁₃ₗ6-inj orth₁₃ₗ6 9 hyp₁₃ₗ6 ≤-refl
      ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 3 3 (s≤s (s≤s (s≤s z≤n))) h)
     })
    ; (fsuc (fsuc (fsuc fzero))) h → node ((s≤s (s≤s (s≤s z≤n))))
    (λ {
      fzero h → node ((s≤s (s≤s (s≤s (s≤s z≤n)))))
      (λ {
        fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
            (λ {
              fzero h → leaf 1 5 A₁₃ₗ7 M₁₃ₗ7 M₁₃ₗ7-inj orth₁₃ₗ7 6 hyp₁₃ₗ7 ≤-refl
              ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
              ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
              ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
             })
            ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
           })
          ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
         })
        ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
        ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
        ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
       })
      ; (fsuc fzero) h → node ((s≤s (s≤s (s≤s (s≤s z≤n)))))
      (λ {
        fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
            (λ {
              fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
              (λ {
                fzero h → leaf 1 5 A₁₃ₗ8 M₁₃ₗ8 M₁₃ₗ8-inj orth₁₃ₗ8 6 hyp₁₃ₗ8 ≤-refl
                ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
                ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
                ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
               })
              ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
              ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
              ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
             })
            ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
           })
          ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
         })
        ; (fsuc fzero) h → leaf 1 2 A₁₃ₗ9 M₁₃ₗ9 M₁₃ₗ9-inj orth₁₃ₗ9 9 hyp₁₃ₗ9 ≤-refl
        ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 2 2 (s≤s (s≤s z≤n)) h)
        ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 2 3 (s≤s (s≤s z≤n)) h)
       })
      ; (fsuc (fsuc fzero)) h → node ((s≤s (s≤s (s≤s (s≤s z≤n)))))
      (λ {
        fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
            (λ {
              fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
              (λ {
                fzero h → leaf 1 5 A₁₃ₗ10 M₁₃ₗ10 M₁₃ₗ10-inj orth₁₃ₗ10 6 hyp₁₃ₗ10 ≤-refl
                ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
                ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
                ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
               })
              ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
              ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
              ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
             })
            ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
           })
          ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
         })
        ; (fsuc fzero) h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
            (λ {
              fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
              (λ {
                fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                (λ {
                  fzero h → leaf 1 5 A₁₃ₗ11 M₁₃ₗ11 M₁₃ₗ11-inj orth₁₃ₗ11 6 hyp₁₃ₗ11 ≤-refl
                  ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
                  ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
                  ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
                 })
                ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
                ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
                ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
               })
              ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
              ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
              ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
             })
            ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
           })
          ; (fsuc fzero) h → leaf 1 2 A₁₃ₗ12 M₁₃ₗ12 M₁₃ₗ12-inj orth₁₃ₗ12 9 hyp₁₃ₗ12 ≤-refl
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 2 2 (s≤s (s≤s z≤n)) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 2 3 (s≤s (s≤s z≤n)) h)
         })
        ; (fsuc (fsuc fzero)) h → leaf 1 2 A₁₃ₗ13 M₁₃ₗ13 M₁₃ₗ13-inj orth₁₃ₗ13 9 hyp₁₃ₗ13 ≤-refl
        ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 3 3 (s≤s (s≤s (s≤s z≤n))) h)
       })
      ; (fsuc (fsuc (fsuc fzero))) h → leaf 1 2 A₁₃ₗ14 M₁₃ₗ14 M₁₃ₗ14-inj orth₁₃ₗ14 9 hyp₁₃ₗ14 ≤-refl
     })
   })

-- ★★ 轨道 13 上的张量至少 11 项
V₁₃-bound : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₃) r → 11 ≤ r
V₁₃-bound r ρ = bt-sound ω₁₃ (Pos 3) (Out 3) T₁₃ fzero cov₁₃ tree₁₃ r (rank-ix B₁₃ ρ)

--------------------------------------------------------------------------------
-- §5 轨道 14: 002010000, 000002100, 界 10
--------------------------------------------------------------------------------

B₁₄ : Fin 2 → Mat₃
B₁₄ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))))
B₁₄ (fsuc fzero) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))

T₁₄ : Fin 2 → Pos 3 → Out 3 → Trit
T₁₄ = ix B₁₄

-- 四条候选限制到 V 上的泛函: (2, 0), (0, 2), (2, 2), (1, 2)
ω₁₄ : Fin 4 → Fin 2 → Trit
ω₁₄ fzero = vec₂ T₂ T₀
ω₁₄ (fsuc fzero) = vec₂ T₀ T₂
ω₁₄ (fsuc (fsuc fzero)) = vec₂ T₂ T₂
ω₁₄ (fsuc (fsuc (fsuc fzero))) = vec₂ T₁ T₂

-- 覆盖表: 8 个非零向量各自与哪条候选成比例
go₁₄ : (a₀ a₁ : Trit) → ∀ (a : Fin 2 → Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ →
  Σ (Fin 2) (λ k → (a k) ≢ T₀) → Σ (Fin 4) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₁₄ i k))))
go₁₄ T₀ T₀ a e₀ e₁ (k , hk) = ⊥-elim (hk (all-zero₂ a e₀ e₁ k))
go₁₄ T₀ T₁ a e₀ e₁ _ = ((fsuc fzero) , T₂ , λ k → trans (vec-ext₂ a T₀ T₁ e₀ e₁ k) (tab-eq₂ T₀ T₁ T₂ (ω₁₄ (fsuc fzero)) refl refl k))
go₁₄ T₀ T₂ a e₀ e₁ _ = ((fsuc fzero) , T₁ , λ k → trans (vec-ext₂ a T₀ T₂ e₀ e₁ k) (tab-eq₂ T₀ T₂ T₁ (ω₁₄ (fsuc fzero)) refl refl k))
go₁₄ T₁ T₀ a e₀ e₁ _ = (fzero , T₂ , λ k → trans (vec-ext₂ a T₁ T₀ e₀ e₁ k) (tab-eq₂ T₁ T₀ T₂ (ω₁₄ fzero) refl refl k))
go₁₄ T₁ T₁ a e₀ e₁ _ = ((fsuc (fsuc fzero)) , T₂ , λ k → trans (vec-ext₂ a T₁ T₁ e₀ e₁ k) (tab-eq₂ T₁ T₁ T₂ (ω₁₄ (fsuc (fsuc fzero))) refl refl k))
go₁₄ T₁ T₂ a e₀ e₁ _ = ((fsuc (fsuc (fsuc fzero))) , T₁ , λ k → trans (vec-ext₂ a T₁ T₂ e₀ e₁ k) (tab-eq₂ T₁ T₂ T₁ (ω₁₄ (fsuc (fsuc (fsuc fzero)))) refl refl k))
go₁₄ T₂ T₀ a e₀ e₁ _ = (fzero , T₁ , λ k → trans (vec-ext₂ a T₂ T₀ e₀ e₁ k) (tab-eq₂ T₂ T₀ T₁ (ω₁₄ fzero) refl refl k))
go₁₄ T₂ T₁ a e₀ e₁ _ = ((fsuc (fsuc (fsuc fzero))) , T₂ , λ k → trans (vec-ext₂ a T₂ T₁ e₀ e₁ k) (tab-eq₂ T₂ T₁ T₂ (ω₁₄ (fsuc (fsuc (fsuc fzero)))) refl refl k))
go₁₄ T₂ T₂ a e₀ e₁ _ = ((fsuc (fsuc fzero)) , T₁ , λ k → trans (vec-ext₂ a T₂ T₂ e₀ e₁ k) (tab-eq₂ T₂ T₂ T₁ (ω₁₄ (fsuc (fsuc fzero))) refl refl k))

cov₁₄ : ∀ (a : Fin 2 → Trit) → Σ (Fin 2) (λ k → (a k) ≢ T₀) → Σ (Fin 4) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₁₄ i k))))
cov₁₄ a (k , hk) = go₁₄ (a fzero) (a (fsuc fzero)) a refl refl (k , hk)

-- 叶子（7 片）: 路径、mask 选中的格、直线在 V 的基上的坐标 h、直线上的矩阵 M = h₀·B₀ + h₁·B₁ 的秩、界 = 3·秩
-- （证书里叶子的目标轨道与界一并写在注释里; 内核只用到 A 与 hyp）
--   叶子 0: 路径 (0, 0, 0, 0), mask 选第 [0, 1, 2, 3] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [3, 2, 1, 0]; popcount 4）, h = (0, 1), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₁₄ₗ0 : Fin 1 → Fin 2 → Trit
A₁₄ₗ0 fzero fzero = T₀
A₁₄ₗ0 fzero (fsuc fzero) = T₁

M₁₄ₗ0 : Fin 4 → Fin 4
M₁₄ₗ0 fzero = (fsuc (fsuc (fsuc fzero)))
M₁₄ₗ0 (fsuc fzero) = (fsuc (fsuc fzero))
M₁₄ₗ0 (fsuc (fsuc fzero)) = (fsuc fzero)
M₁₄ₗ0 (fsuc (fsuc (fsuc fzero))) = fzero

M₁₄ₗ0-inj : ∀ q q′ → M₁₄ₗ0 q ≡ M₁₄ₗ0 q′ → q ≡ q′
M₁₄ₗ0-inj fzero fzero refl = refl
M₁₄ₗ0-inj fzero (fsuc fzero) ()
M₁₄ₗ0-inj fzero (fsuc (fsuc fzero)) ()
M₁₄ₗ0-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₁₄ₗ0-inj (fsuc fzero) fzero ()
M₁₄ₗ0-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₄ₗ0-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₄ₗ0-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₁₄ₗ0-inj (fsuc (fsuc fzero)) fzero ()
M₁₄ₗ0-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₄ₗ0-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₁₄ₗ0-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₁₄ₗ0-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₁₄ₗ0-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₁₄ₗ0-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₁₄ₗ0-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl

orth₁₄ₗ0 : ∀ (c : Fin 1) (q : Fin 4) → sumFin (λ k → (A₁₄ₗ0 c k) ⊗ (ω₁₄ (path-nth ((((ε ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₄ₗ0 q)) k)) ≡ T₀
orth₁₄ₗ0 fzero fzero = refl
orth₁₄ₗ0 fzero (fsuc fzero) = refl
orth₁₄ₗ0 fzero (fsuc (fsuc fzero)) = refl
orth₁₄ₗ0 fzero (fsuc (fsuc (fsuc fzero))) = refl

hyp₁₄ₗ0 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₄ₗ0 c k) ⊗ (T₁₄ k y z))) r → 6 ≤ r
hyp₁₄ₗ0 = line-bound≡ B₁₄ A₁₄ₗ0 6 refl

--   叶子 1: 路径 (1, 0, 0, 0, 0), mask 选第 [1, 2, 3, 4] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [3, 2, 1, 0]; popcount 4）, h = (0, 1), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₁₄ₗ1 : Fin 1 → Fin 2 → Trit
A₁₄ₗ1 fzero fzero = T₀
A₁₄ₗ1 fzero (fsuc fzero) = T₁

M₁₄ₗ1 : Fin 4 → Fin 5
M₁₄ₗ1 fzero = (fsuc (fsuc (fsuc fzero)))
M₁₄ₗ1 (fsuc fzero) = (fsuc (fsuc fzero))
M₁₄ₗ1 (fsuc (fsuc fzero)) = (fsuc fzero)
M₁₄ₗ1 (fsuc (fsuc (fsuc fzero))) = fzero

M₁₄ₗ1-inj : ∀ q q′ → M₁₄ₗ1 q ≡ M₁₄ₗ1 q′ → q ≡ q′
M₁₄ₗ1-inj fzero fzero refl = refl
M₁₄ₗ1-inj fzero (fsuc fzero) ()
M₁₄ₗ1-inj fzero (fsuc (fsuc fzero)) ()
M₁₄ₗ1-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₁₄ₗ1-inj (fsuc fzero) fzero ()
M₁₄ₗ1-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₄ₗ1-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₄ₗ1-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₁₄ₗ1-inj (fsuc (fsuc fzero)) fzero ()
M₁₄ₗ1-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₄ₗ1-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₁₄ₗ1-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₁₄ₗ1-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₁₄ₗ1-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₁₄ₗ1-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₁₄ₗ1-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl

orth₁₄ₗ1 : ∀ (c : Fin 1) (q : Fin 4) → sumFin (λ k → (A₁₄ₗ1 c k) ⊗ (ω₁₄ (path-nth (((((ε ▷ (fsuc fzero)) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₄ₗ1 q)) k)) ≡ T₀
orth₁₄ₗ1 fzero fzero = refl
orth₁₄ₗ1 fzero (fsuc fzero) = refl
orth₁₄ₗ1 fzero (fsuc (fsuc fzero)) = refl
orth₁₄ₗ1 fzero (fsuc (fsuc (fsuc fzero))) = refl

hyp₁₄ₗ1 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₄ₗ1 c k) ⊗ (T₁₄ k y z))) r → 6 ≤ r
hyp₁₄ₗ1 = line-bound≡ B₁₄ A₁₄ₗ1 6 refl

--   叶子 2: 路径 (1, 1, 0, 0, 0, 0), mask 选第 [2, 3, 4, 5] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [3, 2, 1, 0]; popcount 4）, h = (0, 1), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₁₄ₗ2 : Fin 1 → Fin 2 → Trit
A₁₄ₗ2 fzero fzero = T₀
A₁₄ₗ2 fzero (fsuc fzero) = T₁

M₁₄ₗ2 : Fin 4 → Fin 6
M₁₄ₗ2 fzero = (fsuc (fsuc (fsuc fzero)))
M₁₄ₗ2 (fsuc fzero) = (fsuc (fsuc fzero))
M₁₄ₗ2 (fsuc (fsuc fzero)) = (fsuc fzero)
M₁₄ₗ2 (fsuc (fsuc (fsuc fzero))) = fzero

M₁₄ₗ2-inj : ∀ q q′ → M₁₄ₗ2 q ≡ M₁₄ₗ2 q′ → q ≡ q′
M₁₄ₗ2-inj fzero fzero refl = refl
M₁₄ₗ2-inj fzero (fsuc fzero) ()
M₁₄ₗ2-inj fzero (fsuc (fsuc fzero)) ()
M₁₄ₗ2-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₁₄ₗ2-inj (fsuc fzero) fzero ()
M₁₄ₗ2-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₄ₗ2-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₄ₗ2-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₁₄ₗ2-inj (fsuc (fsuc fzero)) fzero ()
M₁₄ₗ2-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₄ₗ2-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₁₄ₗ2-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₁₄ₗ2-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₁₄ₗ2-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₁₄ₗ2-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₁₄ₗ2-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl

orth₁₄ₗ2 : ∀ (c : Fin 1) (q : Fin 4) → sumFin (λ k → (A₁₄ₗ2 c k) ⊗ (ω₁₄ (path-nth ((((((ε ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₄ₗ2 q)) k)) ≡ T₀
orth₁₄ₗ2 fzero fzero = refl
orth₁₄ₗ2 fzero (fsuc fzero) = refl
orth₁₄ₗ2 fzero (fsuc (fsuc fzero)) = refl
orth₁₄ₗ2 fzero (fsuc (fsuc (fsuc fzero))) = refl

hyp₁₄ₗ2 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₄ₗ2 c k) ⊗ (T₁₄ k y z))) r → 6 ≤ r
hyp₁₄ₗ2 = line-bound≡ B₁₄ A₁₄ₗ2 6 refl

--   叶子 3: 路径 (1, 1, 1, 0, 0, 0, 0), mask 选第 [3, 4, 5, 6] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [3, 2, 1, 0]; popcount 4）, h = (0, 1), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₁₄ₗ3 : Fin 1 → Fin 2 → Trit
A₁₄ₗ3 fzero fzero = T₀
A₁₄ₗ3 fzero (fsuc fzero) = T₁

M₁₄ₗ3 : Fin 4 → Fin 7
M₁₄ₗ3 fzero = (fsuc (fsuc (fsuc fzero)))
M₁₄ₗ3 (fsuc fzero) = (fsuc (fsuc fzero))
M₁₄ₗ3 (fsuc (fsuc fzero)) = (fsuc fzero)
M₁₄ₗ3 (fsuc (fsuc (fsuc fzero))) = fzero

M₁₄ₗ3-inj : ∀ q q′ → M₁₄ₗ3 q ≡ M₁₄ₗ3 q′ → q ≡ q′
M₁₄ₗ3-inj fzero fzero refl = refl
M₁₄ₗ3-inj fzero (fsuc fzero) ()
M₁₄ₗ3-inj fzero (fsuc (fsuc fzero)) ()
M₁₄ₗ3-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₁₄ₗ3-inj (fsuc fzero) fzero ()
M₁₄ₗ3-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₄ₗ3-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₄ₗ3-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₁₄ₗ3-inj (fsuc (fsuc fzero)) fzero ()
M₁₄ₗ3-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₄ₗ3-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₁₄ₗ3-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₁₄ₗ3-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₁₄ₗ3-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₁₄ₗ3-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₁₄ₗ3-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl

orth₁₄ₗ3 : ∀ (c : Fin 1) (q : Fin 4) → sumFin (λ k → (A₁₄ₗ3 c k) ⊗ (ω₁₄ (path-nth (((((((ε ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₄ₗ3 q)) k)) ≡ T₀
orth₁₄ₗ3 fzero fzero = refl
orth₁₄ₗ3 fzero (fsuc fzero) = refl
orth₁₄ₗ3 fzero (fsuc (fsuc fzero)) = refl
orth₁₄ₗ3 fzero (fsuc (fsuc (fsuc fzero))) = refl

hyp₁₄ₗ3 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₄ₗ3 c k) ⊗ (T₁₄ k y z))) r → 6 ≤ r
hyp₁₄ₗ3 = line-bound≡ B₁₄ A₁₄ₗ3 6 refl

--   叶子 4: 路径 (1, 1, 1, 1), mask 选第 [0, 1, 2, 3] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [3, 2, 1, 0]; popcount 4）, h = (1, 0), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₁₄ₗ4 : Fin 1 → Fin 2 → Trit
A₁₄ₗ4 fzero fzero = T₁
A₁₄ₗ4 fzero (fsuc fzero) = T₀

M₁₄ₗ4 : Fin 4 → Fin 4
M₁₄ₗ4 fzero = (fsuc (fsuc (fsuc fzero)))
M₁₄ₗ4 (fsuc fzero) = (fsuc (fsuc fzero))
M₁₄ₗ4 (fsuc (fsuc fzero)) = (fsuc fzero)
M₁₄ₗ4 (fsuc (fsuc (fsuc fzero))) = fzero

M₁₄ₗ4-inj : ∀ q q′ → M₁₄ₗ4 q ≡ M₁₄ₗ4 q′ → q ≡ q′
M₁₄ₗ4-inj fzero fzero refl = refl
M₁₄ₗ4-inj fzero (fsuc fzero) ()
M₁₄ₗ4-inj fzero (fsuc (fsuc fzero)) ()
M₁₄ₗ4-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₁₄ₗ4-inj (fsuc fzero) fzero ()
M₁₄ₗ4-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₄ₗ4-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₄ₗ4-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₁₄ₗ4-inj (fsuc (fsuc fzero)) fzero ()
M₁₄ₗ4-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₄ₗ4-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₁₄ₗ4-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₁₄ₗ4-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₁₄ₗ4-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₁₄ₗ4-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₁₄ₗ4-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl

orth₁₄ₗ4 : ∀ (c : Fin 1) (q : Fin 4) → sumFin (λ k → (A₁₄ₗ4 c k) ⊗ (ω₁₄ (path-nth ((((ε ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₁₄ₗ4 q)) k)) ≡ T₀
orth₁₄ₗ4 fzero fzero = refl
orth₁₄ₗ4 fzero (fsuc fzero) = refl
orth₁₄ₗ4 fzero (fsuc (fsuc fzero)) = refl
orth₁₄ₗ4 fzero (fsuc (fsuc (fsuc fzero))) = refl

hyp₁₄ₗ4 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₄ₗ4 c k) ⊗ (T₁₄ k y z))) r → 6 ≤ r
hyp₁₄ₗ4 = line-bound≡ B₁₄ A₁₄ₗ4 6 refl

--   叶子 5: 路径 (2,), mask 选第 [0] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [0]; popcount 1）, h = (2, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₄ₗ5 : Fin 1 → Fin 2 → Trit
A₁₄ₗ5 fzero fzero = T₂
A₁₄ₗ5 fzero (fsuc fzero) = T₁

M₁₄ₗ5 : Fin 1 → Fin 1
M₁₄ₗ5 fzero = fzero

M₁₄ₗ5-inj : ∀ q q′ → M₁₄ₗ5 q ≡ M₁₄ₗ5 q′ → q ≡ q′
M₁₄ₗ5-inj fzero fzero refl = refl

orth₁₄ₗ5 : ∀ (c : Fin 1) (q : Fin 1) → sumFin (λ k → (A₁₄ₗ5 c k) ⊗ (ω₁₄ (path-nth (ε ▷ (fsuc (fsuc fzero))) (M₁₄ₗ5 q)) k)) ≡ T₀
orth₁₄ₗ5 fzero fzero = refl

hyp₁₄ₗ5 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₄ₗ5 c k) ⊗ (T₁₄ k y z))) r → 9 ≤ r
hyp₁₄ₗ5 = line-bound≡ B₁₄ A₁₄ₗ5 9 refl

--   叶子 6: 路径 (3,), mask 选第 [0] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [0]; popcount 1）, h = (1, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₄ₗ6 : Fin 1 → Fin 2 → Trit
A₁₄ₗ6 fzero fzero = T₁
A₁₄ₗ6 fzero (fsuc fzero) = T₁

M₁₄ₗ6 : Fin 1 → Fin 1
M₁₄ₗ6 fzero = fzero

M₁₄ₗ6-inj : ∀ q q′ → M₁₄ₗ6 q ≡ M₁₄ₗ6 q′ → q ≡ q′
M₁₄ₗ6-inj fzero fzero refl = refl

orth₁₄ₗ6 : ∀ (c : Fin 1) (q : Fin 1) → sumFin (λ k → (A₁₄ₗ6 c k) ⊗ (ω₁₄ (path-nth (ε ▷ (fsuc (fsuc (fsuc fzero)))) (M₁₄ₗ6 q)) k)) ≡ T₀
orth₁₄ₗ6 fzero fzero = refl

hyp₁₄ₗ6 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₄ₗ6 c k) ⊗ (T₁₄ k y z))) r → 9 ≤ r
hyp₁₄ₗ6 = line-bound≡ B₁₄ A₁₄ₗ6 9 refl

-- 树（与验证端的 DFS 逐条一致）
tree₁₄ : BT 4 10 2 ω₁₄ (Pos 3) (Out 3) T₁₄ zero ε 4
tree₁₄ = node ((s≤s (s≤s z≤n)))
  (λ {
    fzero h → node ((s≤s (s≤s (s≤s z≤n))))
    (λ {
      fzero h → node ((s≤s (s≤s (s≤s (s≤s z≤n)))))
      (λ {
        fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → leaf 1 4 A₁₄ₗ0 M₁₄ₗ0 M₁₄ₗ0-inj orth₁₄ₗ0 6 hyp₁₄ₗ0 ≤-refl
          ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
         })
        ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
        ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
        ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
       })
      ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
      ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
      ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
     })
    ; (fsuc fzero) h → node ((s≤s (s≤s (s≤s z≤n))))
    (λ {
      fzero h → node ((s≤s (s≤s (s≤s (s≤s z≤n)))))
      (λ {
        fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → leaf 1 4 A₁₄ₗ1 M₁₄ₗ1 M₁₄ₗ1-inj orth₁₄ₗ1 6 hyp₁₄ₗ1 ≤-refl
            ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
           })
          ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
         })
        ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
        ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
        ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
       })
      ; (fsuc fzero) h → node ((s≤s (s≤s (s≤s (s≤s z≤n)))))
      (λ {
        fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
            (λ {
              fzero h → leaf 1 4 A₁₄ₗ2 M₁₄ₗ2 M₁₄ₗ2-inj orth₁₄ₗ2 6 hyp₁₄ₗ2 ≤-refl
              ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
              ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
              ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
             })
            ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
           })
          ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
         })
        ; (fsuc fzero) h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
            (λ {
              fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
              (λ {
                fzero h → leaf 1 4 A₁₄ₗ3 M₁₄ₗ3 M₁₄ₗ3-inj orth₁₄ₗ3 6 hyp₁₄ₗ3 ≤-refl
                ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
                ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
                ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
               })
              ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
              ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
              ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
             })
            ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
           })
          ; (fsuc fzero) h → leaf 1 4 A₁₄ₗ4 M₁₄ₗ4 M₁₄ₗ4-inj orth₁₄ₗ4 6 hyp₁₄ₗ4 ≤-refl
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 2 2 (s≤s (s≤s z≤n)) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 2 3 (s≤s (s≤s z≤n)) h)
         })
        ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 2 2 (s≤s (s≤s z≤n)) h)
        ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 2 3 (s≤s (s≤s z≤n)) h)
       })
      ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 2 2 (s≤s (s≤s z≤n)) h)
      ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 2 3 (s≤s (s≤s z≤n)) h)
     })
    ; (fsuc (fsuc fzero)) h → leaf 1 1 A₁₄ₗ5 M₁₄ₗ5 M₁₄ₗ5-inj orth₁₄ₗ5 9 hyp₁₄ₗ5 ≤-refl
    ; (fsuc (fsuc (fsuc fzero))) h → leaf 1 1 A₁₄ₗ6 M₁₄ₗ6 M₁₄ₗ6-inj orth₁₄ₗ6 9 hyp₁₄ₗ6 ≤-refl
   })

-- ★★ 轨道 14 上的张量至少 10 项
V₁₄-bound : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₄) r → 10 ≤ r
V₁₄-bound r ρ = bt-sound ω₁₄ (Pos 3) (Out 3) T₁₄ fzero cov₁₄ tree₁₄ r (rank-ix B₁₄ ρ)

--------------------------------------------------------------------------------
-- §6 轨道 16: 000020100, 002100010, 界 11
--------------------------------------------------------------------------------

B₁₆ : Fin 2 → Mat₃
B₁₆ fzero i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₁₆ (fsuc fzero) i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))

T₁₆ : Fin 2 → Pos 3 → Out 3 → Trit
T₁₆ = ix B₁₆

-- 四条候选限制到 V 上的泛函: (0, 2), (2, 0), (2, 2), (2, 1)
ω₁₆ : Fin 4 → Fin 2 → Trit
ω₁₆ fzero = vec₂ T₀ T₂
ω₁₆ (fsuc fzero) = vec₂ T₂ T₀
ω₁₆ (fsuc (fsuc fzero)) = vec₂ T₂ T₂
ω₁₆ (fsuc (fsuc (fsuc fzero))) = vec₂ T₂ T₁

-- 覆盖表: 8 个非零向量各自与哪条候选成比例
go₁₆ : (a₀ a₁ : Trit) → ∀ (a : Fin 2 → Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ →
  Σ (Fin 2) (λ k → (a k) ≢ T₀) → Σ (Fin 4) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₁₆ i k))))
go₁₆ T₀ T₀ a e₀ e₁ (k , hk) = ⊥-elim (hk (all-zero₂ a e₀ e₁ k))
go₁₆ T₀ T₁ a e₀ e₁ _ = (fzero , T₂ , λ k → trans (vec-ext₂ a T₀ T₁ e₀ e₁ k) (tab-eq₂ T₀ T₁ T₂ (ω₁₆ fzero) refl refl k))
go₁₆ T₀ T₂ a e₀ e₁ _ = (fzero , T₁ , λ k → trans (vec-ext₂ a T₀ T₂ e₀ e₁ k) (tab-eq₂ T₀ T₂ T₁ (ω₁₆ fzero) refl refl k))
go₁₆ T₁ T₀ a e₀ e₁ _ = ((fsuc fzero) , T₂ , λ k → trans (vec-ext₂ a T₁ T₀ e₀ e₁ k) (tab-eq₂ T₁ T₀ T₂ (ω₁₆ (fsuc fzero)) refl refl k))
go₁₆ T₁ T₁ a e₀ e₁ _ = ((fsuc (fsuc fzero)) , T₂ , λ k → trans (vec-ext₂ a T₁ T₁ e₀ e₁ k) (tab-eq₂ T₁ T₁ T₂ (ω₁₆ (fsuc (fsuc fzero))) refl refl k))
go₁₆ T₁ T₂ a e₀ e₁ _ = ((fsuc (fsuc (fsuc fzero))) , T₂ , λ k → trans (vec-ext₂ a T₁ T₂ e₀ e₁ k) (tab-eq₂ T₁ T₂ T₂ (ω₁₆ (fsuc (fsuc (fsuc fzero)))) refl refl k))
go₁₆ T₂ T₀ a e₀ e₁ _ = ((fsuc fzero) , T₁ , λ k → trans (vec-ext₂ a T₂ T₀ e₀ e₁ k) (tab-eq₂ T₂ T₀ T₁ (ω₁₆ (fsuc fzero)) refl refl k))
go₁₆ T₂ T₁ a e₀ e₁ _ = ((fsuc (fsuc (fsuc fzero))) , T₁ , λ k → trans (vec-ext₂ a T₂ T₁ e₀ e₁ k) (tab-eq₂ T₂ T₁ T₁ (ω₁₆ (fsuc (fsuc (fsuc fzero)))) refl refl k))
go₁₆ T₂ T₂ a e₀ e₁ _ = ((fsuc (fsuc fzero)) , T₁ , λ k → trans (vec-ext₂ a T₂ T₂ e₀ e₁ k) (tab-eq₂ T₂ T₂ T₁ (ω₁₆ (fsuc (fsuc fzero))) refl refl k))

cov₁₆ : ∀ (a : Fin 2 → Trit) → Σ (Fin 2) (λ k → (a k) ≢ T₀) → Σ (Fin 4) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₁₆ i k))))
cov₁₆ a (k , hk) = go₁₆ (a fzero) (a (fsuc fzero)) a refl refl (k , hk)

-- 叶子（15 片）: 路径、mask 选中的格、直线在 V 的基上的坐标 h、直线上的矩阵 M = h₀·B₀ + h₁·B₁ 的秩、界 = 3·秩
-- （证书里叶子的目标轨道与界一并写在注释里; 内核只用到 A 与 hyp）
--   叶子 0: 路径 (0, 0, 0, 0, 0), mask 选第 [0, 1, 2, 3, 4] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [4, 3, 2, 1, 0]; popcount 5）, h = (1, 0), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₁₆ₗ0 : Fin 1 → Fin 2 → Trit
A₁₆ₗ0 fzero fzero = T₁
A₁₆ₗ0 fzero (fsuc fzero) = T₀

M₁₆ₗ0 : Fin 5 → Fin 5
M₁₆ₗ0 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₁₆ₗ0 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₁₆ₗ0 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₁₆ₗ0 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₁₆ₗ0 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero

M₁₆ₗ0-inj : ∀ q q′ → M₁₆ₗ0 q ≡ M₁₆ₗ0 q′ → q ≡ q′
M₁₆ₗ0-inj fzero fzero refl = refl
M₁₆ₗ0-inj fzero (fsuc fzero) ()
M₁₆ₗ0-inj fzero (fsuc (fsuc fzero)) ()
M₁₆ₗ0-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₁₆ₗ0-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₆ₗ0-inj (fsuc fzero) fzero ()
M₁₆ₗ0-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₆ₗ0-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₆ₗ0-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₁₆ₗ0-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₆ₗ0-inj (fsuc (fsuc fzero)) fzero ()
M₁₆ₗ0-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₆ₗ0-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₁₆ₗ0-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₁₆ₗ0-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₆ₗ0-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₁₆ₗ0-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₁₆ₗ0-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₁₆ₗ0-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₁₆ₗ0-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₆ₗ0-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₁₆ₗ0-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₁₆ₗ0-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₁₆ₗ0-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₁₆ₗ0-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

orth₁₆ₗ0 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₁₆ₗ0 c k) ⊗ (ω₁₆ (path-nth (((((ε ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₆ₗ0 q)) k)) ≡ T₀
orth₁₆ₗ0 fzero fzero = refl
orth₁₆ₗ0 fzero (fsuc fzero) = refl
orth₁₆ₗ0 fzero (fsuc (fsuc fzero)) = refl
orth₁₆ₗ0 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₁₆ₗ0 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl

hyp₁₆ₗ0 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₆ₗ0 c k) ⊗ (T₁₆ k y z))) r → 6 ≤ r
hyp₁₆ₗ0 = line-bound≡ B₁₆ A₁₆ₗ0 6 refl

--   叶子 1: 路径 (1, 0, 0, 0, 0, 0), mask 选第 [1, 2, 3, 4, 5] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [4, 3, 2, 1, 0]; popcount 5）, h = (1, 0), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₁₆ₗ1 : Fin 1 → Fin 2 → Trit
A₁₆ₗ1 fzero fzero = T₁
A₁₆ₗ1 fzero (fsuc fzero) = T₀

M₁₆ₗ1 : Fin 5 → Fin 6
M₁₆ₗ1 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₁₆ₗ1 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₁₆ₗ1 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₁₆ₗ1 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₁₆ₗ1 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero

M₁₆ₗ1-inj : ∀ q q′ → M₁₆ₗ1 q ≡ M₁₆ₗ1 q′ → q ≡ q′
M₁₆ₗ1-inj fzero fzero refl = refl
M₁₆ₗ1-inj fzero (fsuc fzero) ()
M₁₆ₗ1-inj fzero (fsuc (fsuc fzero)) ()
M₁₆ₗ1-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₁₆ₗ1-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₆ₗ1-inj (fsuc fzero) fzero ()
M₁₆ₗ1-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₆ₗ1-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₆ₗ1-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₁₆ₗ1-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₆ₗ1-inj (fsuc (fsuc fzero)) fzero ()
M₁₆ₗ1-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₆ₗ1-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₁₆ₗ1-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₁₆ₗ1-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₆ₗ1-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₁₆ₗ1-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₁₆ₗ1-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₁₆ₗ1-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₁₆ₗ1-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₆ₗ1-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₁₆ₗ1-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₁₆ₗ1-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₁₆ₗ1-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₁₆ₗ1-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

orth₁₆ₗ1 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₁₆ₗ1 c k) ⊗ (ω₁₆ (path-nth ((((((ε ▷ (fsuc fzero)) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₆ₗ1 q)) k)) ≡ T₀
orth₁₆ₗ1 fzero fzero = refl
orth₁₆ₗ1 fzero (fsuc fzero) = refl
orth₁₆ₗ1 fzero (fsuc (fsuc fzero)) = refl
orth₁₆ₗ1 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₁₆ₗ1 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl

hyp₁₆ₗ1 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₆ₗ1 c k) ⊗ (T₁₆ k y z))) r → 6 ≤ r
hyp₁₆ₗ1 = line-bound≡ B₁₆ A₁₆ₗ1 6 refl

--   叶子 2: 路径 (1, 1), mask 选第 [0, 1] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [1, 0]; popcount 2）, h = (0, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₆ₗ2 : Fin 1 → Fin 2 → Trit
A₁₆ₗ2 fzero fzero = T₀
A₁₆ₗ2 fzero (fsuc fzero) = T₁

M₁₆ₗ2 : Fin 2 → Fin 2
M₁₆ₗ2 fzero = (fsuc fzero)
M₁₆ₗ2 (fsuc fzero) = fzero

M₁₆ₗ2-inj : ∀ q q′ → M₁₆ₗ2 q ≡ M₁₆ₗ2 q′ → q ≡ q′
M₁₆ₗ2-inj fzero fzero refl = refl
M₁₆ₗ2-inj fzero (fsuc fzero) ()
M₁₆ₗ2-inj (fsuc fzero) fzero ()
M₁₆ₗ2-inj (fsuc fzero) (fsuc fzero) refl = refl

orth₁₆ₗ2 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₁₆ₗ2 c k) ⊗ (ω₁₆ (path-nth ((ε ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₁₆ₗ2 q)) k)) ≡ T₀
orth₁₆ₗ2 fzero fzero = refl
orth₁₆ₗ2 fzero (fsuc fzero) = refl

hyp₁₆ₗ2 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₆ₗ2 c k) ⊗ (T₁₆ k y z))) r → 9 ≤ r
hyp₁₆ₗ2 = line-bound≡ B₁₆ A₁₆ₗ2 9 refl

--   叶子 3: 路径 (2, 0, 0, 0, 0, 0), mask 选第 [1, 2, 3, 4, 5] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [4, 3, 2, 1, 0]; popcount 5）, h = (1, 0), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₁₆ₗ3 : Fin 1 → Fin 2 → Trit
A₁₆ₗ3 fzero fzero = T₁
A₁₆ₗ3 fzero (fsuc fzero) = T₀

M₁₆ₗ3 : Fin 5 → Fin 6
M₁₆ₗ3 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₁₆ₗ3 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₁₆ₗ3 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₁₆ₗ3 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₁₆ₗ3 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero

M₁₆ₗ3-inj : ∀ q q′ → M₁₆ₗ3 q ≡ M₁₆ₗ3 q′ → q ≡ q′
M₁₆ₗ3-inj fzero fzero refl = refl
M₁₆ₗ3-inj fzero (fsuc fzero) ()
M₁₆ₗ3-inj fzero (fsuc (fsuc fzero)) ()
M₁₆ₗ3-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₁₆ₗ3-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₆ₗ3-inj (fsuc fzero) fzero ()
M₁₆ₗ3-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₆ₗ3-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₆ₗ3-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₁₆ₗ3-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₆ₗ3-inj (fsuc (fsuc fzero)) fzero ()
M₁₆ₗ3-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₆ₗ3-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₁₆ₗ3-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₁₆ₗ3-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₆ₗ3-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₁₆ₗ3-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₁₆ₗ3-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₁₆ₗ3-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₁₆ₗ3-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₆ₗ3-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₁₆ₗ3-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₁₆ₗ3-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₁₆ₗ3-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₁₆ₗ3-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

orth₁₆ₗ3 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₁₆ₗ3 c k) ⊗ (ω₁₆ (path-nth ((((((ε ▷ (fsuc (fsuc fzero))) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₆ₗ3 q)) k)) ≡ T₀
orth₁₆ₗ3 fzero fzero = refl
orth₁₆ₗ3 fzero (fsuc fzero) = refl
orth₁₆ₗ3 fzero (fsuc (fsuc fzero)) = refl
orth₁₆ₗ3 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₁₆ₗ3 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl

hyp₁₆ₗ3 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₆ₗ3 c k) ⊗ (T₁₆ k y z))) r → 6 ≤ r
hyp₁₆ₗ3 = line-bound≡ B₁₆ A₁₆ₗ3 6 refl

--   叶子 4: 路径 (2, 1, 0, 0, 0, 0, 0), mask 选第 [2, 3, 4, 5, 6] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [4, 3, 2, 1, 0]; popcount 5）, h = (1, 0), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₁₆ₗ4 : Fin 1 → Fin 2 → Trit
A₁₆ₗ4 fzero fzero = T₁
A₁₆ₗ4 fzero (fsuc fzero) = T₀

M₁₆ₗ4 : Fin 5 → Fin 7
M₁₆ₗ4 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₁₆ₗ4 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₁₆ₗ4 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₁₆ₗ4 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₁₆ₗ4 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero

M₁₆ₗ4-inj : ∀ q q′ → M₁₆ₗ4 q ≡ M₁₆ₗ4 q′ → q ≡ q′
M₁₆ₗ4-inj fzero fzero refl = refl
M₁₆ₗ4-inj fzero (fsuc fzero) ()
M₁₆ₗ4-inj fzero (fsuc (fsuc fzero)) ()
M₁₆ₗ4-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₁₆ₗ4-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₆ₗ4-inj (fsuc fzero) fzero ()
M₁₆ₗ4-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₆ₗ4-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₆ₗ4-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₁₆ₗ4-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₆ₗ4-inj (fsuc (fsuc fzero)) fzero ()
M₁₆ₗ4-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₆ₗ4-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₁₆ₗ4-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₁₆ₗ4-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₆ₗ4-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₁₆ₗ4-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₁₆ₗ4-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₁₆ₗ4-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₁₆ₗ4-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₆ₗ4-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₁₆ₗ4-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₁₆ₗ4-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₁₆ₗ4-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₁₆ₗ4-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

orth₁₆ₗ4 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₁₆ₗ4 c k) ⊗ (ω₁₆ (path-nth (((((((ε ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₆ₗ4 q)) k)) ≡ T₀
orth₁₆ₗ4 fzero fzero = refl
orth₁₆ₗ4 fzero (fsuc fzero) = refl
orth₁₆ₗ4 fzero (fsuc (fsuc fzero)) = refl
orth₁₆ₗ4 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₁₆ₗ4 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl

hyp₁₆ₗ4 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₆ₗ4 c k) ⊗ (T₁₆ k y z))) r → 6 ≤ r
hyp₁₆ₗ4 = line-bound≡ B₁₆ A₁₆ₗ4 6 refl

--   叶子 5: 路径 (2, 1, 1), mask 选第 [1, 2] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [1, 0]; popcount 2）, h = (0, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₆ₗ5 : Fin 1 → Fin 2 → Trit
A₁₆ₗ5 fzero fzero = T₀
A₁₆ₗ5 fzero (fsuc fzero) = T₁

M₁₆ₗ5 : Fin 2 → Fin 3
M₁₆ₗ5 fzero = (fsuc fzero)
M₁₆ₗ5 (fsuc fzero) = fzero

M₁₆ₗ5-inj : ∀ q q′ → M₁₆ₗ5 q ≡ M₁₆ₗ5 q′ → q ≡ q′
M₁₆ₗ5-inj fzero fzero refl = refl
M₁₆ₗ5-inj fzero (fsuc fzero) ()
M₁₆ₗ5-inj (fsuc fzero) fzero ()
M₁₆ₗ5-inj (fsuc fzero) (fsuc fzero) refl = refl

orth₁₆ₗ5 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₁₆ₗ5 c k) ⊗ (ω₁₆ (path-nth (((ε ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₁₆ₗ5 q)) k)) ≡ T₀
orth₁₆ₗ5 fzero fzero = refl
orth₁₆ₗ5 fzero (fsuc fzero) = refl

hyp₁₆ₗ5 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₆ₗ5 c k) ⊗ (T₁₆ k y z))) r → 9 ≤ r
hyp₁₆ₗ5 = line-bound≡ B₁₆ A₁₆ₗ5 9 refl

--   叶子 6: 路径 (2, 2), mask 选第 [0, 1] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [1, 0]; popcount 2）, h = (2, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₆ₗ6 : Fin 1 → Fin 2 → Trit
A₁₆ₗ6 fzero fzero = T₂
A₁₆ₗ6 fzero (fsuc fzero) = T₁

M₁₆ₗ6 : Fin 2 → Fin 2
M₁₆ₗ6 fzero = (fsuc fzero)
M₁₆ₗ6 (fsuc fzero) = fzero

M₁₆ₗ6-inj : ∀ q q′ → M₁₆ₗ6 q ≡ M₁₆ₗ6 q′ → q ≡ q′
M₁₆ₗ6-inj fzero fzero refl = refl
M₁₆ₗ6-inj fzero (fsuc fzero) ()
M₁₆ₗ6-inj (fsuc fzero) fzero ()
M₁₆ₗ6-inj (fsuc fzero) (fsuc fzero) refl = refl

orth₁₆ₗ6 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₁₆ₗ6 c k) ⊗ (ω₁₆ (path-nth ((ε ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (M₁₆ₗ6 q)) k)) ≡ T₀
orth₁₆ₗ6 fzero fzero = refl
orth₁₆ₗ6 fzero (fsuc fzero) = refl

hyp₁₆ₗ6 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₆ₗ6 c k) ⊗ (T₁₆ k y z))) r → 9 ≤ r
hyp₁₆ₗ6 = line-bound≡ B₁₆ A₁₆ₗ6 9 refl

--   叶子 7: 路径 (3, 0, 0, 0, 0, 0), mask 选第 [1, 2, 3, 4, 5] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [4, 3, 2, 1, 0]; popcount 5）, h = (1, 0), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₁₆ₗ7 : Fin 1 → Fin 2 → Trit
A₁₆ₗ7 fzero fzero = T₁
A₁₆ₗ7 fzero (fsuc fzero) = T₀

M₁₆ₗ7 : Fin 5 → Fin 6
M₁₆ₗ7 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₁₆ₗ7 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₁₆ₗ7 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₁₆ₗ7 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₁₆ₗ7 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero

M₁₆ₗ7-inj : ∀ q q′ → M₁₆ₗ7 q ≡ M₁₆ₗ7 q′ → q ≡ q′
M₁₆ₗ7-inj fzero fzero refl = refl
M₁₆ₗ7-inj fzero (fsuc fzero) ()
M₁₆ₗ7-inj fzero (fsuc (fsuc fzero)) ()
M₁₆ₗ7-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₁₆ₗ7-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₆ₗ7-inj (fsuc fzero) fzero ()
M₁₆ₗ7-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₆ₗ7-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₆ₗ7-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₁₆ₗ7-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₆ₗ7-inj (fsuc (fsuc fzero)) fzero ()
M₁₆ₗ7-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₆ₗ7-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₁₆ₗ7-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₁₆ₗ7-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₆ₗ7-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₁₆ₗ7-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₁₆ₗ7-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₁₆ₗ7-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₁₆ₗ7-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₆ₗ7-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₁₆ₗ7-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₁₆ₗ7-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₁₆ₗ7-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₁₆ₗ7-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

orth₁₆ₗ7 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₁₆ₗ7 c k) ⊗ (ω₁₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₆ₗ7 q)) k)) ≡ T₀
orth₁₆ₗ7 fzero fzero = refl
orth₁₆ₗ7 fzero (fsuc fzero) = refl
orth₁₆ₗ7 fzero (fsuc (fsuc fzero)) = refl
orth₁₆ₗ7 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₁₆ₗ7 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl

hyp₁₆ₗ7 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₆ₗ7 c k) ⊗ (T₁₆ k y z))) r → 6 ≤ r
hyp₁₆ₗ7 = line-bound≡ B₁₆ A₁₆ₗ7 6 refl

--   叶子 8: 路径 (3, 1, 0, 0, 0, 0, 0), mask 选第 [2, 3, 4, 5, 6] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [4, 3, 2, 1, 0]; popcount 5）, h = (1, 0), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₁₆ₗ8 : Fin 1 → Fin 2 → Trit
A₁₆ₗ8 fzero fzero = T₁
A₁₆ₗ8 fzero (fsuc fzero) = T₀

M₁₆ₗ8 : Fin 5 → Fin 7
M₁₆ₗ8 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₁₆ₗ8 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₁₆ₗ8 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₁₆ₗ8 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₁₆ₗ8 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero

M₁₆ₗ8-inj : ∀ q q′ → M₁₆ₗ8 q ≡ M₁₆ₗ8 q′ → q ≡ q′
M₁₆ₗ8-inj fzero fzero refl = refl
M₁₆ₗ8-inj fzero (fsuc fzero) ()
M₁₆ₗ8-inj fzero (fsuc (fsuc fzero)) ()
M₁₆ₗ8-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₁₆ₗ8-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₆ₗ8-inj (fsuc fzero) fzero ()
M₁₆ₗ8-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₆ₗ8-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₆ₗ8-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₁₆ₗ8-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₆ₗ8-inj (fsuc (fsuc fzero)) fzero ()
M₁₆ₗ8-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₆ₗ8-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₁₆ₗ8-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₁₆ₗ8-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₆ₗ8-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₁₆ₗ8-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₁₆ₗ8-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₁₆ₗ8-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₁₆ₗ8-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₆ₗ8-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₁₆ₗ8-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₁₆ₗ8-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₁₆ₗ8-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₁₆ₗ8-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

orth₁₆ₗ8 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₁₆ₗ8 c k) ⊗ (ω₁₆ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₆ₗ8 q)) k)) ≡ T₀
orth₁₆ₗ8 fzero fzero = refl
orth₁₆ₗ8 fzero (fsuc fzero) = refl
orth₁₆ₗ8 fzero (fsuc (fsuc fzero)) = refl
orth₁₆ₗ8 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₁₆ₗ8 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl

hyp₁₆ₗ8 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₆ₗ8 c k) ⊗ (T₁₆ k y z))) r → 6 ≤ r
hyp₁₆ₗ8 = line-bound≡ B₁₆ A₁₆ₗ8 6 refl

--   叶子 9: 路径 (3, 1, 1), mask 选第 [1, 2] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [1, 0]; popcount 2）, h = (0, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₆ₗ9 : Fin 1 → Fin 2 → Trit
A₁₆ₗ9 fzero fzero = T₀
A₁₆ₗ9 fzero (fsuc fzero) = T₁

M₁₆ₗ9 : Fin 2 → Fin 3
M₁₆ₗ9 fzero = (fsuc fzero)
M₁₆ₗ9 (fsuc fzero) = fzero

M₁₆ₗ9-inj : ∀ q q′ → M₁₆ₗ9 q ≡ M₁₆ₗ9 q′ → q ≡ q′
M₁₆ₗ9-inj fzero fzero refl = refl
M₁₆ₗ9-inj fzero (fsuc fzero) ()
M₁₆ₗ9-inj (fsuc fzero) fzero ()
M₁₆ₗ9-inj (fsuc fzero) (fsuc fzero) refl = refl

orth₁₆ₗ9 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₁₆ₗ9 c k) ⊗ (ω₁₆ (path-nth (((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₁₆ₗ9 q)) k)) ≡ T₀
orth₁₆ₗ9 fzero fzero = refl
orth₁₆ₗ9 fzero (fsuc fzero) = refl

hyp₁₆ₗ9 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₆ₗ9 c k) ⊗ (T₁₆ k y z))) r → 9 ≤ r
hyp₁₆ₗ9 = line-bound≡ B₁₆ A₁₆ₗ9 9 refl

--   叶子 10: 路径 (3, 2, 0, 0, 0, 0, 0), mask 选第 [2, 3, 4, 5, 6] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [4, 3, 2, 1, 0]; popcount 5）, h = (1, 0), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₁₆ₗ10 : Fin 1 → Fin 2 → Trit
A₁₆ₗ10 fzero fzero = T₁
A₁₆ₗ10 fzero (fsuc fzero) = T₀

M₁₆ₗ10 : Fin 5 → Fin 7
M₁₆ₗ10 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₁₆ₗ10 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₁₆ₗ10 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₁₆ₗ10 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₁₆ₗ10 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero

M₁₆ₗ10-inj : ∀ q q′ → M₁₆ₗ10 q ≡ M₁₆ₗ10 q′ → q ≡ q′
M₁₆ₗ10-inj fzero fzero refl = refl
M₁₆ₗ10-inj fzero (fsuc fzero) ()
M₁₆ₗ10-inj fzero (fsuc (fsuc fzero)) ()
M₁₆ₗ10-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₁₆ₗ10-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₆ₗ10-inj (fsuc fzero) fzero ()
M₁₆ₗ10-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₆ₗ10-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₆ₗ10-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₁₆ₗ10-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₆ₗ10-inj (fsuc (fsuc fzero)) fzero ()
M₁₆ₗ10-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₆ₗ10-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₁₆ₗ10-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₁₆ₗ10-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₆ₗ10-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₁₆ₗ10-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₁₆ₗ10-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₁₆ₗ10-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₁₆ₗ10-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₆ₗ10-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₁₆ₗ10-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₁₆ₗ10-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₁₆ₗ10-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₁₆ₗ10-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

orth₁₆ₗ10 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₁₆ₗ10 c k) ⊗ (ω₁₆ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₆ₗ10 q)) k)) ≡ T₀
orth₁₆ₗ10 fzero fzero = refl
orth₁₆ₗ10 fzero (fsuc fzero) = refl
orth₁₆ₗ10 fzero (fsuc (fsuc fzero)) = refl
orth₁₆ₗ10 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₁₆ₗ10 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl

hyp₁₆ₗ10 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₆ₗ10 c k) ⊗ (T₁₆ k y z))) r → 6 ≤ r
hyp₁₆ₗ10 = line-bound≡ B₁₆ A₁₆ₗ10 6 refl

--   叶子 11: 路径 (3, 2, 1, 0, 0, 0, 0, 0), mask 选第 [3, 4, 5, 6, 7] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [4, 3, 2, 1, 0]; popcount 5）, h = (1, 0), rk(M) = 2 → 界 6; 证书: 轨道 2（flatten, 6）
A₁₆ₗ11 : Fin 1 → Fin 2 → Trit
A₁₆ₗ11 fzero fzero = T₁
A₁₆ₗ11 fzero (fsuc fzero) = T₀

M₁₆ₗ11 : Fin 5 → Fin 8
M₁₆ₗ11 fzero = (fsuc (fsuc (fsuc (fsuc fzero))))
M₁₆ₗ11 (fsuc fzero) = (fsuc (fsuc (fsuc fzero)))
M₁₆ₗ11 (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
M₁₆ₗ11 (fsuc (fsuc (fsuc fzero))) = (fsuc fzero)
M₁₆ₗ11 (fsuc (fsuc (fsuc (fsuc fzero)))) = fzero

M₁₆ₗ11-inj : ∀ q q′ → M₁₆ₗ11 q ≡ M₁₆ₗ11 q′ → q ≡ q′
M₁₆ₗ11-inj fzero fzero refl = refl
M₁₆ₗ11-inj fzero (fsuc fzero) ()
M₁₆ₗ11-inj fzero (fsuc (fsuc fzero)) ()
M₁₆ₗ11-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₁₆ₗ11-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₆ₗ11-inj (fsuc fzero) fzero ()
M₁₆ₗ11-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₆ₗ11-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₆ₗ11-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₁₆ₗ11-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₆ₗ11-inj (fsuc (fsuc fzero)) fzero ()
M₁₆ₗ11-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₆ₗ11-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₁₆ₗ11-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₁₆ₗ11-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₆ₗ11-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₁₆ₗ11-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₁₆ₗ11-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₁₆ₗ11-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₁₆ₗ11-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₁₆ₗ11-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₁₆ₗ11-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₁₆ₗ11-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₁₆ₗ11-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₁₆ₗ11-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl

orth₁₆ₗ11 : ∀ (c : Fin 1) (q : Fin 5) → sumFin (λ k → (A₁₆ₗ11 c k) ⊗ (ω₁₆ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₆ₗ11 q)) k)) ≡ T₀
orth₁₆ₗ11 fzero fzero = refl
orth₁₆ₗ11 fzero (fsuc fzero) = refl
orth₁₆ₗ11 fzero (fsuc (fsuc fzero)) = refl
orth₁₆ₗ11 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₁₆ₗ11 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl

hyp₁₆ₗ11 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₆ₗ11 c k) ⊗ (T₁₆ k y z))) r → 6 ≤ r
hyp₁₆ₗ11 = line-bound≡ B₁₆ A₁₆ₗ11 6 refl

--   叶子 12: 路径 (3, 2, 1, 1), mask 选第 [2, 3] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [1, 0]; popcount 2）, h = (0, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₆ₗ12 : Fin 1 → Fin 2 → Trit
A₁₆ₗ12 fzero fzero = T₀
A₁₆ₗ12 fzero (fsuc fzero) = T₁

M₁₆ₗ12 : Fin 2 → Fin 4
M₁₆ₗ12 fzero = (fsuc fzero)
M₁₆ₗ12 (fsuc fzero) = fzero

M₁₆ₗ12-inj : ∀ q q′ → M₁₆ₗ12 q ≡ M₁₆ₗ12 q′ → q ≡ q′
M₁₆ₗ12-inj fzero fzero refl = refl
M₁₆ₗ12-inj fzero (fsuc fzero) ()
M₁₆ₗ12-inj (fsuc fzero) fzero ()
M₁₆ₗ12-inj (fsuc fzero) (fsuc fzero) refl = refl

orth₁₆ₗ12 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₁₆ₗ12 c k) ⊗ (ω₁₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₁₆ₗ12 q)) k)) ≡ T₀
orth₁₆ₗ12 fzero fzero = refl
orth₁₆ₗ12 fzero (fsuc fzero) = refl

hyp₁₆ₗ12 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₆ₗ12 c k) ⊗ (T₁₆ k y z))) r → 9 ≤ r
hyp₁₆ₗ12 = line-bound≡ B₁₆ A₁₆ₗ12 9 refl

--   叶子 13: 路径 (3, 2, 2), mask 选第 [1, 2] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [1, 0]; popcount 2）, h = (2, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₆ₗ13 : Fin 1 → Fin 2 → Trit
A₁₆ₗ13 fzero fzero = T₂
A₁₆ₗ13 fzero (fsuc fzero) = T₁

M₁₆ₗ13 : Fin 2 → Fin 3
M₁₆ₗ13 fzero = (fsuc fzero)
M₁₆ₗ13 (fsuc fzero) = fzero

M₁₆ₗ13-inj : ∀ q q′ → M₁₆ₗ13 q ≡ M₁₆ₗ13 q′ → q ≡ q′
M₁₆ₗ13-inj fzero fzero refl = refl
M₁₆ₗ13-inj fzero (fsuc fzero) ()
M₁₆ₗ13-inj (fsuc fzero) fzero ()
M₁₆ₗ13-inj (fsuc fzero) (fsuc fzero) refl = refl

orth₁₆ₗ13 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₁₆ₗ13 c k) ⊗ (ω₁₆ (path-nth (((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (M₁₆ₗ13 q)) k)) ≡ T₀
orth₁₆ₗ13 fzero fzero = refl
orth₁₆ₗ13 fzero (fsuc fzero) = refl

hyp₁₆ₗ13 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₆ₗ13 c k) ⊗ (T₁₆ k y z))) r → 9 ≤ r
hyp₁₆ₗ13 = line-bound≡ B₁₆ A₁₆ₗ13 9 refl

--   叶子 14: 路径 (3, 3), mask 选第 [0, 1] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [1, 0]; popcount 2）, h = (1, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₆ₗ14 : Fin 1 → Fin 2 → Trit
A₁₆ₗ14 fzero fzero = T₁
A₁₆ₗ14 fzero (fsuc fzero) = T₁

M₁₆ₗ14 : Fin 2 → Fin 2
M₁₆ₗ14 fzero = (fsuc fzero)
M₁₆ₗ14 (fsuc fzero) = fzero

M₁₆ₗ14-inj : ∀ q q′ → M₁₆ₗ14 q ≡ M₁₆ₗ14 q′ → q ≡ q′
M₁₆ₗ14-inj fzero fzero refl = refl
M₁₆ₗ14-inj fzero (fsuc fzero) ()
M₁₆ₗ14-inj (fsuc fzero) fzero ()
M₁₆ₗ14-inj (fsuc fzero) (fsuc fzero) refl = refl

orth₁₆ₗ14 : ∀ (c : Fin 1) (q : Fin 2) → sumFin (λ k → (A₁₆ₗ14 c k) ⊗ (ω₁₆ (path-nth ((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (M₁₆ₗ14 q)) k)) ≡ T₀
orth₁₆ₗ14 fzero fzero = refl
orth₁₆ₗ14 fzero (fsuc fzero) = refl

hyp₁₆ₗ14 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₆ₗ14 c k) ⊗ (T₁₆ k y z))) r → 9 ≤ r
hyp₁₆ₗ14 = line-bound≡ B₁₆ A₁₆ₗ14 9 refl

-- 树（与验证端的 DFS 逐条一致）
tree₁₆ : BT 4 11 2 ω₁₆ (Pos 3) (Out 3) T₁₆ zero ε 4
tree₁₆ = node ((s≤s (s≤s z≤n)))
  (λ {
    fzero h → node ((s≤s (s≤s (s≤s z≤n))))
    (λ {
      fzero h → node ((s≤s (s≤s (s≤s (s≤s z≤n)))))
      (λ {
        fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → leaf 1 5 A₁₆ₗ0 M₁₆ₗ0 M₁₆ₗ0-inj orth₁₆ₗ0 6 hyp₁₆ₗ0 ≤-refl
            ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
           })
          ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
         })
        ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
        ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
        ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
       })
      ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
      ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
      ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
     })
    ; (fsuc fzero) h → node ((s≤s (s≤s (s≤s z≤n))))
    (λ {
      fzero h → node ((s≤s (s≤s (s≤s (s≤s z≤n)))))
      (λ {
        fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
            (λ {
              fzero h → leaf 1 5 A₁₆ₗ1 M₁₆ₗ1 M₁₆ₗ1-inj orth₁₆ₗ1 6 hyp₁₆ₗ1 ≤-refl
              ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
              ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
              ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
             })
            ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
           })
          ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
         })
        ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
        ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
        ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
       })
      ; (fsuc fzero) h → leaf 1 2 A₁₆ₗ2 M₁₆ₗ2 M₁₆ₗ2-inj orth₁₆ₗ2 9 hyp₁₆ₗ2 ≤-refl
      ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 2 2 (s≤s (s≤s z≤n)) h)
      ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 2 3 (s≤s (s≤s z≤n)) h)
     })
    ; (fsuc (fsuc fzero)) h → node ((s≤s (s≤s (s≤s z≤n))))
    (λ {
      fzero h → node ((s≤s (s≤s (s≤s (s≤s z≤n)))))
      (λ {
        fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
            (λ {
              fzero h → leaf 1 5 A₁₆ₗ3 M₁₆ₗ3 M₁₆ₗ3-inj orth₁₆ₗ3 6 hyp₁₆ₗ3 ≤-refl
              ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
              ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
              ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
             })
            ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
           })
          ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
         })
        ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
        ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
        ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
       })
      ; (fsuc fzero) h → node ((s≤s (s≤s (s≤s (s≤s z≤n)))))
      (λ {
        fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
            (λ {
              fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
              (λ {
                fzero h → leaf 1 5 A₁₆ₗ4 M₁₆ₗ4 M₁₆ₗ4-inj orth₁₆ₗ4 6 hyp₁₆ₗ4 ≤-refl
                ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
                ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
                ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
               })
              ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
              ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
              ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
             })
            ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
           })
          ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
         })
        ; (fsuc fzero) h → leaf 1 2 A₁₆ₗ5 M₁₆ₗ5 M₁₆ₗ5-inj orth₁₆ₗ5 9 hyp₁₆ₗ5 ≤-refl
        ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 2 2 (s≤s (s≤s z≤n)) h)
        ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 2 3 (s≤s (s≤s z≤n)) h)
       })
      ; (fsuc (fsuc fzero)) h → leaf 1 2 A₁₆ₗ6 M₁₆ₗ6 M₁₆ₗ6-inj orth₁₆ₗ6 9 hyp₁₆ₗ6 ≤-refl
      ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 3 3 (s≤s (s≤s (s≤s z≤n))) h)
     })
    ; (fsuc (fsuc (fsuc fzero))) h → node ((s≤s (s≤s (s≤s z≤n))))
    (λ {
      fzero h → node ((s≤s (s≤s (s≤s (s≤s z≤n)))))
      (λ {
        fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
            (λ {
              fzero h → leaf 1 5 A₁₆ₗ7 M₁₆ₗ7 M₁₆ₗ7-inj orth₁₆ₗ7 6 hyp₁₆ₗ7 ≤-refl
              ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
              ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
              ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
             })
            ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
           })
          ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
         })
        ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
        ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
        ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
       })
      ; (fsuc fzero) h → node ((s≤s (s≤s (s≤s (s≤s z≤n)))))
      (λ {
        fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
            (λ {
              fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
              (λ {
                fzero h → leaf 1 5 A₁₆ₗ8 M₁₆ₗ8 M₁₆ₗ8-inj orth₁₆ₗ8 6 hyp₁₆ₗ8 ≤-refl
                ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
                ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
                ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
               })
              ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
              ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
              ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
             })
            ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
           })
          ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
         })
        ; (fsuc fzero) h → leaf 1 2 A₁₆ₗ9 M₁₆ₗ9 M₁₆ₗ9-inj orth₁₆ₗ9 9 hyp₁₆ₗ9 ≤-refl
        ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 2 2 (s≤s (s≤s z≤n)) h)
        ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 2 3 (s≤s (s≤s z≤n)) h)
       })
      ; (fsuc (fsuc fzero)) h → node ((s≤s (s≤s (s≤s (s≤s z≤n)))))
      (λ {
        fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
            (λ {
              fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
              (λ {
                fzero h → leaf 1 5 A₁₆ₗ10 M₁₆ₗ10 M₁₆ₗ10-inj orth₁₆ₗ10 6 hyp₁₆ₗ10 ≤-refl
                ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
                ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
                ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
               })
              ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
              ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
              ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
             })
            ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
           })
          ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
         })
        ; (fsuc fzero) h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
            (λ {
              fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
              (λ {
                fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                (λ {
                  fzero h → leaf 1 5 A₁₆ₗ11 M₁₆ₗ11 M₁₆ₗ11-inj orth₁₆ₗ11 6 hyp₁₆ₗ11 ≤-refl
                  ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
                  ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
                  ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
                 })
                ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
                ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
                ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
               })
              ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
              ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
              ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
             })
            ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
           })
          ; (fsuc fzero) h → leaf 1 2 A₁₆ₗ12 M₁₆ₗ12 M₁₆ₗ12-inj orth₁₆ₗ12 9 hyp₁₆ₗ12 ≤-refl
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 2 2 (s≤s (s≤s z≤n)) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 2 3 (s≤s (s≤s z≤n)) h)
         })
        ; (fsuc (fsuc fzero)) h → leaf 1 2 A₁₆ₗ13 M₁₆ₗ13 M₁₆ₗ13-inj orth₁₆ₗ13 9 hyp₁₆ₗ13 ≤-refl
        ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 3 3 (s≤s (s≤s (s≤s z≤n))) h)
       })
      ; (fsuc (fsuc (fsuc fzero))) h → leaf 1 2 A₁₆ₗ14 M₁₆ₗ14 M₁₆ₗ14-inj orth₁₆ₗ14 9 hyp₁₆ₗ14 ≤-refl
     })
   })

-- ★★ 轨道 16 上的张量至少 11 项
V₁₆-bound : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₆) r → 11 ≤ r
V₁₆-bound r ρ = bt-sound ω₁₆ (Pos 3) (Out 3) T₁₆ fzero cov₁₆ tree₁₆ r (rank-ix B₁₆ ρ)

--------------------------------------------------------------------------------
-- §7 轨道 17: 022110100, 020100001, 界 12
--------------------------------------------------------------------------------

B₁₇ : Fin 2 → Mat₃
B₁₇ fzero i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₁₇ (fsuc fzero) i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

T₁₇ : Fin 2 → Pos 3 → Out 3 → Trit
T₁₇ = ix B₁₇

-- 四条候选限制到 V 上的泛函: (2, 2), (2, 0), (1, 2), (0, 1)
ω₁₇ : Fin 4 → Fin 2 → Trit
ω₁₇ fzero = vec₂ T₂ T₂
ω₁₇ (fsuc fzero) = vec₂ T₂ T₀
ω₁₇ (fsuc (fsuc fzero)) = vec₂ T₁ T₂
ω₁₇ (fsuc (fsuc (fsuc fzero))) = vec₂ T₀ T₁

-- 覆盖表: 8 个非零向量各自与哪条候选成比例
go₁₇ : (a₀ a₁ : Trit) → ∀ (a : Fin 2 → Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ →
  Σ (Fin 2) (λ k → (a k) ≢ T₀) → Σ (Fin 4) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₁₇ i k))))
go₁₇ T₀ T₀ a e₀ e₁ (k , hk) = ⊥-elim (hk (all-zero₂ a e₀ e₁ k))
go₁₇ T₀ T₁ a e₀ e₁ _ = ((fsuc (fsuc (fsuc fzero))) , T₁ , λ k → trans (vec-ext₂ a T₀ T₁ e₀ e₁ k) (tab-eq₂ T₀ T₁ T₁ (ω₁₇ (fsuc (fsuc (fsuc fzero)))) refl refl k))
go₁₇ T₀ T₂ a e₀ e₁ _ = ((fsuc (fsuc (fsuc fzero))) , T₂ , λ k → trans (vec-ext₂ a T₀ T₂ e₀ e₁ k) (tab-eq₂ T₀ T₂ T₂ (ω₁₇ (fsuc (fsuc (fsuc fzero)))) refl refl k))
go₁₇ T₁ T₀ a e₀ e₁ _ = ((fsuc fzero) , T₂ , λ k → trans (vec-ext₂ a T₁ T₀ e₀ e₁ k) (tab-eq₂ T₁ T₀ T₂ (ω₁₇ (fsuc fzero)) refl refl k))
go₁₇ T₁ T₁ a e₀ e₁ _ = (fzero , T₂ , λ k → trans (vec-ext₂ a T₁ T₁ e₀ e₁ k) (tab-eq₂ T₁ T₁ T₂ (ω₁₇ fzero) refl refl k))
go₁₇ T₁ T₂ a e₀ e₁ _ = ((fsuc (fsuc fzero)) , T₁ , λ k → trans (vec-ext₂ a T₁ T₂ e₀ e₁ k) (tab-eq₂ T₁ T₂ T₁ (ω₁₇ (fsuc (fsuc fzero))) refl refl k))
go₁₇ T₂ T₀ a e₀ e₁ _ = ((fsuc fzero) , T₁ , λ k → trans (vec-ext₂ a T₂ T₀ e₀ e₁ k) (tab-eq₂ T₂ T₀ T₁ (ω₁₇ (fsuc fzero)) refl refl k))
go₁₇ T₂ T₁ a e₀ e₁ _ = ((fsuc (fsuc fzero)) , T₂ , λ k → trans (vec-ext₂ a T₂ T₁ e₀ e₁ k) (tab-eq₂ T₂ T₁ T₂ (ω₁₇ (fsuc (fsuc fzero))) refl refl k))
go₁₇ T₂ T₂ a e₀ e₁ _ = (fzero , T₁ , λ k → trans (vec-ext₂ a T₂ T₂ e₀ e₁ k) (tab-eq₂ T₂ T₂ T₁ (ω₁₇ fzero) refl refl k))

cov₁₇ : ∀ (a : Fin 2 → Trit) → Σ (Fin 2) (λ k → (a k) ≢ T₀) → Σ (Fin 4) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₁₇ i k))))
cov₁₇ a (k , hk) = go₁₇ (a fzero) (a (fsuc fzero)) a refl refl (k , hk)

-- 叶子（40 片）: 路径、mask 选中的格、直线在 V 的基上的坐标 h、直线上的矩阵 M = h₀·B₀ + h₁·B₁ 的秩、界 = 3·秩
-- （证书里叶子的目标轨道与界一并写在注释里; 内核只用到 A 与 hyp）
--   叶子 0: 路径 (0, 0, 0), mask 选第 [0, 1, 2] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (2, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ0 : Fin 1 → Fin 2 → Trit
A₁₇ₗ0 fzero fzero = T₂
A₁₇ₗ0 fzero (fsuc fzero) = T₁

M₁₇ₗ0 : Fin 3 → Fin 3
M₁₇ₗ0 fzero = (fsuc (fsuc fzero))
M₁₇ₗ0 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ0 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ0-inj : ∀ q q′ → M₁₇ₗ0 q ≡ M₁₇ₗ0 q′ → q ≡ q′
M₁₇ₗ0-inj fzero fzero refl = refl
M₁₇ₗ0-inj fzero (fsuc fzero) ()
M₁₇ₗ0-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ0-inj (fsuc fzero) fzero ()
M₁₇ₗ0-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ0-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ0-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ0-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ0-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ0 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ0 c k) ⊗ (ω₁₇ (path-nth (((ε ▷ fzero) ▷ fzero) ▷ fzero) (M₁₇ₗ0 q)) k)) ≡ T₀
orth₁₇ₗ0 fzero fzero = refl
orth₁₇ₗ0 fzero (fsuc fzero) = refl
orth₁₇ₗ0 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ0 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ0 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ0 = line-bound≡ B₁₇ A₁₇ₗ0 9 refl

--   叶子 1: 路径 (1, 0, 0, 0), mask 选第 [1, 2, 3] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (2, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ1 : Fin 1 → Fin 2 → Trit
A₁₇ₗ1 fzero fzero = T₂
A₁₇ₗ1 fzero (fsuc fzero) = T₁

M₁₇ₗ1 : Fin 3 → Fin 4
M₁₇ₗ1 fzero = (fsuc (fsuc fzero))
M₁₇ₗ1 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ1 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ1-inj : ∀ q q′ → M₁₇ₗ1 q ≡ M₁₇ₗ1 q′ → q ≡ q′
M₁₇ₗ1-inj fzero fzero refl = refl
M₁₇ₗ1-inj fzero (fsuc fzero) ()
M₁₇ₗ1-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ1-inj (fsuc fzero) fzero ()
M₁₇ₗ1-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ1-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ1-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ1-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ1-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ1 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ1 c k) ⊗ (ω₁₇ (path-nth ((((ε ▷ (fsuc fzero)) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₇ₗ1 q)) k)) ≡ T₀
orth₁₇ₗ1 fzero fzero = refl
orth₁₇ₗ1 fzero (fsuc fzero) = refl
orth₁₇ₗ1 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ1 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ1 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ1 = line-bound≡ B₁₇ A₁₇ₗ1 9 refl

--   叶子 2: 路径 (1, 1, 0, 0, 0), mask 选第 [2, 3, 4] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (2, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ2 : Fin 1 → Fin 2 → Trit
A₁₇ₗ2 fzero fzero = T₂
A₁₇ₗ2 fzero (fsuc fzero) = T₁

M₁₇ₗ2 : Fin 3 → Fin 5
M₁₇ₗ2 fzero = (fsuc (fsuc fzero))
M₁₇ₗ2 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ2 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ2-inj : ∀ q q′ → M₁₇ₗ2 q ≡ M₁₇ₗ2 q′ → q ≡ q′
M₁₇ₗ2-inj fzero fzero refl = refl
M₁₇ₗ2-inj fzero (fsuc fzero) ()
M₁₇ₗ2-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ2-inj (fsuc fzero) fzero ()
M₁₇ₗ2-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ2-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ2-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ2-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ2-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ2 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ2 c k) ⊗ (ω₁₇ (path-nth (((((ε ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₇ₗ2 q)) k)) ≡ T₀
orth₁₇ₗ2 fzero fzero = refl
orth₁₇ₗ2 fzero (fsuc fzero) = refl
orth₁₇ₗ2 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ2 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ2 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ2 = line-bound≡ B₁₇ A₁₇ₗ2 9 refl

--   叶子 3: 路径 (1, 1, 1), mask 选第 [0, 1, 2] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (0, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ3 : Fin 1 → Fin 2 → Trit
A₁₇ₗ3 fzero fzero = T₀
A₁₇ₗ3 fzero (fsuc fzero) = T₁

M₁₇ₗ3 : Fin 3 → Fin 3
M₁₇ₗ3 fzero = (fsuc (fsuc fzero))
M₁₇ₗ3 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ3 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ3-inj : ∀ q q′ → M₁₇ₗ3 q ≡ M₁₇ₗ3 q′ → q ≡ q′
M₁₇ₗ3-inj fzero fzero refl = refl
M₁₇ₗ3-inj fzero (fsuc fzero) ()
M₁₇ₗ3-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ3-inj (fsuc fzero) fzero ()
M₁₇ₗ3-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ3-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ3-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ3-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ3-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ3 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ3 c k) ⊗ (ω₁₇ (path-nth (((ε ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₁₇ₗ3 q)) k)) ≡ T₀
orth₁₇ₗ3 fzero fzero = refl
orth₁₇ₗ3 fzero (fsuc fzero) = refl
orth₁₇ₗ3 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ3 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ3 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ3 = line-bound≡ B₁₇ A₁₇ₗ3 9 refl

--   叶子 4: 路径 (2, 0, 0, 0), mask 选第 [1, 2, 3] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (2, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ4 : Fin 1 → Fin 2 → Trit
A₁₇ₗ4 fzero fzero = T₂
A₁₇ₗ4 fzero (fsuc fzero) = T₁

M₁₇ₗ4 : Fin 3 → Fin 4
M₁₇ₗ4 fzero = (fsuc (fsuc fzero))
M₁₇ₗ4 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ4 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ4-inj : ∀ q q′ → M₁₇ₗ4 q ≡ M₁₇ₗ4 q′ → q ≡ q′
M₁₇ₗ4-inj fzero fzero refl = refl
M₁₇ₗ4-inj fzero (fsuc fzero) ()
M₁₇ₗ4-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ4-inj (fsuc fzero) fzero ()
M₁₇ₗ4-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ4-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ4-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ4-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ4-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ4 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ4 c k) ⊗ (ω₁₇ (path-nth ((((ε ▷ (fsuc (fsuc fzero))) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₇ₗ4 q)) k)) ≡ T₀
orth₁₇ₗ4 fzero fzero = refl
orth₁₇ₗ4 fzero (fsuc fzero) = refl
orth₁₇ₗ4 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ4 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ4 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ4 = line-bound≡ B₁₇ A₁₇ₗ4 9 refl

--   叶子 5: 路径 (2, 1, 0, 0, 0), mask 选第 [2, 3, 4] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (2, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ5 : Fin 1 → Fin 2 → Trit
A₁₇ₗ5 fzero fzero = T₂
A₁₇ₗ5 fzero (fsuc fzero) = T₁

M₁₇ₗ5 : Fin 3 → Fin 5
M₁₇ₗ5 fzero = (fsuc (fsuc fzero))
M₁₇ₗ5 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ5 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ5-inj : ∀ q q′ → M₁₇ₗ5 q ≡ M₁₇ₗ5 q′ → q ≡ q′
M₁₇ₗ5-inj fzero fzero refl = refl
M₁₇ₗ5-inj fzero (fsuc fzero) ()
M₁₇ₗ5-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ5-inj (fsuc fzero) fzero ()
M₁₇ₗ5-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ5-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ5-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ5-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ5-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ5 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ5 c k) ⊗ (ω₁₇ (path-nth (((((ε ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₇ₗ5 q)) k)) ≡ T₀
orth₁₇ₗ5 fzero fzero = refl
orth₁₇ₗ5 fzero (fsuc fzero) = refl
orth₁₇ₗ5 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ5 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ5 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ5 = line-bound≡ B₁₇ A₁₇ₗ5 9 refl

--   叶子 6: 路径 (2, 1, 1, 0, 0, 0), mask 选第 [3, 4, 5] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (2, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ6 : Fin 1 → Fin 2 → Trit
A₁₇ₗ6 fzero fzero = T₂
A₁₇ₗ6 fzero (fsuc fzero) = T₁

M₁₇ₗ6 : Fin 3 → Fin 6
M₁₇ₗ6 fzero = (fsuc (fsuc fzero))
M₁₇ₗ6 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ6 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ6-inj : ∀ q q′ → M₁₇ₗ6 q ≡ M₁₇ₗ6 q′ → q ≡ q′
M₁₇ₗ6-inj fzero fzero refl = refl
M₁₇ₗ6-inj fzero (fsuc fzero) ()
M₁₇ₗ6-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ6-inj (fsuc fzero) fzero ()
M₁₇ₗ6-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ6-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ6-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ6-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ6-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ6 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ6 c k) ⊗ (ω₁₇ (path-nth ((((((ε ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₇ₗ6 q)) k)) ≡ T₀
orth₁₇ₗ6 fzero fzero = refl
orth₁₇ₗ6 fzero (fsuc fzero) = refl
orth₁₇ₗ6 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ6 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ6 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ6 = line-bound≡ B₁₇ A₁₇ₗ6 9 refl

--   叶子 7: 路径 (2, 1, 1, 1), mask 选第 [1, 2, 3] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (0, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ7 : Fin 1 → Fin 2 → Trit
A₁₇ₗ7 fzero fzero = T₀
A₁₇ₗ7 fzero (fsuc fzero) = T₁

M₁₇ₗ7 : Fin 3 → Fin 4
M₁₇ₗ7 fzero = (fsuc (fsuc fzero))
M₁₇ₗ7 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ7 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ7-inj : ∀ q q′ → M₁₇ₗ7 q ≡ M₁₇ₗ7 q′ → q ≡ q′
M₁₇ₗ7-inj fzero fzero refl = refl
M₁₇ₗ7-inj fzero (fsuc fzero) ()
M₁₇ₗ7-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ7-inj (fsuc fzero) fzero ()
M₁₇ₗ7-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ7-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ7-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ7-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ7-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ7 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ7 c k) ⊗ (ω₁₇ (path-nth ((((ε ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₁₇ₗ7 q)) k)) ≡ T₀
orth₁₇ₗ7 fzero fzero = refl
orth₁₇ₗ7 fzero (fsuc fzero) = refl
orth₁₇ₗ7 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ7 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ7 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ7 = line-bound≡ B₁₇ A₁₇ₗ7 9 refl

--   叶子 8: 路径 (2, 2, 0, 0, 0), mask 选第 [2, 3, 4] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (2, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ8 : Fin 1 → Fin 2 → Trit
A₁₇ₗ8 fzero fzero = T₂
A₁₇ₗ8 fzero (fsuc fzero) = T₁

M₁₇ₗ8 : Fin 3 → Fin 5
M₁₇ₗ8 fzero = (fsuc (fsuc fzero))
M₁₇ₗ8 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ8 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ8-inj : ∀ q q′ → M₁₇ₗ8 q ≡ M₁₇ₗ8 q′ → q ≡ q′
M₁₇ₗ8-inj fzero fzero refl = refl
M₁₇ₗ8-inj fzero (fsuc fzero) ()
M₁₇ₗ8-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ8-inj (fsuc fzero) fzero ()
M₁₇ₗ8-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ8-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ8-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ8-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ8-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ8 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ8 c k) ⊗ (ω₁₇ (path-nth (((((ε ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₇ₗ8 q)) k)) ≡ T₀
orth₁₇ₗ8 fzero fzero = refl
orth₁₇ₗ8 fzero (fsuc fzero) = refl
orth₁₇ₗ8 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ8 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ8 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ8 = line-bound≡ B₁₇ A₁₇ₗ8 9 refl

--   叶子 9: 路径 (2, 2, 1, 0, 0, 0), mask 选第 [3, 4, 5] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (2, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ9 : Fin 1 → Fin 2 → Trit
A₁₇ₗ9 fzero fzero = T₂
A₁₇ₗ9 fzero (fsuc fzero) = T₁

M₁₇ₗ9 : Fin 3 → Fin 6
M₁₇ₗ9 fzero = (fsuc (fsuc fzero))
M₁₇ₗ9 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ9 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ9-inj : ∀ q q′ → M₁₇ₗ9 q ≡ M₁₇ₗ9 q′ → q ≡ q′
M₁₇ₗ9-inj fzero fzero refl = refl
M₁₇ₗ9-inj fzero (fsuc fzero) ()
M₁₇ₗ9-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ9-inj (fsuc fzero) fzero ()
M₁₇ₗ9-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ9-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ9-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ9-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ9-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ9 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ9 c k) ⊗ (ω₁₇ (path-nth ((((((ε ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₇ₗ9 q)) k)) ≡ T₀
orth₁₇ₗ9 fzero fzero = refl
orth₁₇ₗ9 fzero (fsuc fzero) = refl
orth₁₇ₗ9 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ9 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ9 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ9 = line-bound≡ B₁₇ A₁₇ₗ9 9 refl

--   叶子 10: 路径 (2, 2, 1, 1, 0, 0, 0), mask 选第 [4, 5, 6] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (2, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ10 : Fin 1 → Fin 2 → Trit
A₁₇ₗ10 fzero fzero = T₂
A₁₇ₗ10 fzero (fsuc fzero) = T₁

M₁₇ₗ10 : Fin 3 → Fin 7
M₁₇ₗ10 fzero = (fsuc (fsuc fzero))
M₁₇ₗ10 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ10 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ10-inj : ∀ q q′ → M₁₇ₗ10 q ≡ M₁₇ₗ10 q′ → q ≡ q′
M₁₇ₗ10-inj fzero fzero refl = refl
M₁₇ₗ10-inj fzero (fsuc fzero) ()
M₁₇ₗ10-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ10-inj (fsuc fzero) fzero ()
M₁₇ₗ10-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ10-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ10-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ10-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ10-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ10 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ10 c k) ⊗ (ω₁₇ (path-nth (((((((ε ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₇ₗ10 q)) k)) ≡ T₀
orth₁₇ₗ10 fzero fzero = refl
orth₁₇ₗ10 fzero (fsuc fzero) = refl
orth₁₇ₗ10 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ10 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ10 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ10 = line-bound≡ B₁₇ A₁₇ₗ10 9 refl

--   叶子 11: 路径 (2, 2, 1, 1, 1), mask 选第 [2, 3, 4] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (0, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ11 : Fin 1 → Fin 2 → Trit
A₁₇ₗ11 fzero fzero = T₀
A₁₇ₗ11 fzero (fsuc fzero) = T₁

M₁₇ₗ11 : Fin 3 → Fin 5
M₁₇ₗ11 fzero = (fsuc (fsuc fzero))
M₁₇ₗ11 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ11 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ11-inj : ∀ q q′ → M₁₇ₗ11 q ≡ M₁₇ₗ11 q′ → q ≡ q′
M₁₇ₗ11-inj fzero fzero refl = refl
M₁₇ₗ11-inj fzero (fsuc fzero) ()
M₁₇ₗ11-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ11-inj (fsuc fzero) fzero ()
M₁₇ₗ11-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ11-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ11-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ11-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ11-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ11 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ11 c k) ⊗ (ω₁₇ (path-nth (((((ε ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₁₇ₗ11 q)) k)) ≡ T₀
orth₁₇ₗ11 fzero fzero = refl
orth₁₇ₗ11 fzero (fsuc fzero) = refl
orth₁₇ₗ11 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ11 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ11 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ11 = line-bound≡ B₁₇ A₁₇ₗ11 9 refl

--   叶子 12: 路径 (2, 2, 2), mask 选第 [0, 1, 2] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (1, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ12 : Fin 1 → Fin 2 → Trit
A₁₇ₗ12 fzero fzero = T₁
A₁₇ₗ12 fzero (fsuc fzero) = T₁

M₁₇ₗ12 : Fin 3 → Fin 3
M₁₇ₗ12 fzero = (fsuc (fsuc fzero))
M₁₇ₗ12 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ12 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ12-inj : ∀ q q′ → M₁₇ₗ12 q ≡ M₁₇ₗ12 q′ → q ≡ q′
M₁₇ₗ12-inj fzero fzero refl = refl
M₁₇ₗ12-inj fzero (fsuc fzero) ()
M₁₇ₗ12-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ12-inj (fsuc fzero) fzero ()
M₁₇ₗ12-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ12-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ12-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ12-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ12-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ12 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ12 c k) ⊗ (ω₁₇ (path-nth (((ε ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (M₁₇ₗ12 q)) k)) ≡ T₀
orth₁₇ₗ12 fzero fzero = refl
orth₁₇ₗ12 fzero (fsuc fzero) = refl
orth₁₇ₗ12 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ12 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ12 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ12 = line-bound≡ B₁₇ A₁₇ₗ12 9 refl

--   叶子 13: 路径 (3, 0, 0, 0), mask 选第 [1, 2, 3] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (2, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ13 : Fin 1 → Fin 2 → Trit
A₁₇ₗ13 fzero fzero = T₂
A₁₇ₗ13 fzero (fsuc fzero) = T₁

M₁₇ₗ13 : Fin 3 → Fin 4
M₁₇ₗ13 fzero = (fsuc (fsuc fzero))
M₁₇ₗ13 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ13 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ13-inj : ∀ q q′ → M₁₇ₗ13 q ≡ M₁₇ₗ13 q′ → q ≡ q′
M₁₇ₗ13-inj fzero fzero refl = refl
M₁₇ₗ13-inj fzero (fsuc fzero) ()
M₁₇ₗ13-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ13-inj (fsuc fzero) fzero ()
M₁₇ₗ13-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ13-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ13-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ13-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ13-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ13 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ13 c k) ⊗ (ω₁₇ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₇ₗ13 q)) k)) ≡ T₀
orth₁₇ₗ13 fzero fzero = refl
orth₁₇ₗ13 fzero (fsuc fzero) = refl
orth₁₇ₗ13 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ13 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ13 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ13 = line-bound≡ B₁₇ A₁₇ₗ13 9 refl

--   叶子 14: 路径 (3, 1, 0, 0, 0), mask 选第 [2, 3, 4] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (2, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ14 : Fin 1 → Fin 2 → Trit
A₁₇ₗ14 fzero fzero = T₂
A₁₇ₗ14 fzero (fsuc fzero) = T₁

M₁₇ₗ14 : Fin 3 → Fin 5
M₁₇ₗ14 fzero = (fsuc (fsuc fzero))
M₁₇ₗ14 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ14 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ14-inj : ∀ q q′ → M₁₇ₗ14 q ≡ M₁₇ₗ14 q′ → q ≡ q′
M₁₇ₗ14-inj fzero fzero refl = refl
M₁₇ₗ14-inj fzero (fsuc fzero) ()
M₁₇ₗ14-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ14-inj (fsuc fzero) fzero ()
M₁₇ₗ14-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ14-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ14-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ14-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ14-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ14 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ14 c k) ⊗ (ω₁₇ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₇ₗ14 q)) k)) ≡ T₀
orth₁₇ₗ14 fzero fzero = refl
orth₁₇ₗ14 fzero (fsuc fzero) = refl
orth₁₇ₗ14 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ14 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ14 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ14 = line-bound≡ B₁₇ A₁₇ₗ14 9 refl

--   叶子 15: 路径 (3, 1, 1, 0, 0, 0), mask 选第 [3, 4, 5] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (2, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ15 : Fin 1 → Fin 2 → Trit
A₁₇ₗ15 fzero fzero = T₂
A₁₇ₗ15 fzero (fsuc fzero) = T₁

M₁₇ₗ15 : Fin 3 → Fin 6
M₁₇ₗ15 fzero = (fsuc (fsuc fzero))
M₁₇ₗ15 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ15 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ15-inj : ∀ q q′ → M₁₇ₗ15 q ≡ M₁₇ₗ15 q′ → q ≡ q′
M₁₇ₗ15-inj fzero fzero refl = refl
M₁₇ₗ15-inj fzero (fsuc fzero) ()
M₁₇ₗ15-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ15-inj (fsuc fzero) fzero ()
M₁₇ₗ15-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ15-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ15-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ15-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ15-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ15 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ15 c k) ⊗ (ω₁₇ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₇ₗ15 q)) k)) ≡ T₀
orth₁₇ₗ15 fzero fzero = refl
orth₁₇ₗ15 fzero (fsuc fzero) = refl
orth₁₇ₗ15 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ15 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ15 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ15 = line-bound≡ B₁₇ A₁₇ₗ15 9 refl

--   叶子 16: 路径 (3, 1, 1, 1), mask 选第 [1, 2, 3] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (0, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ16 : Fin 1 → Fin 2 → Trit
A₁₇ₗ16 fzero fzero = T₀
A₁₇ₗ16 fzero (fsuc fzero) = T₁

M₁₇ₗ16 : Fin 3 → Fin 4
M₁₇ₗ16 fzero = (fsuc (fsuc fzero))
M₁₇ₗ16 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ16 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ16-inj : ∀ q q′ → M₁₇ₗ16 q ≡ M₁₇ₗ16 q′ → q ≡ q′
M₁₇ₗ16-inj fzero fzero refl = refl
M₁₇ₗ16-inj fzero (fsuc fzero) ()
M₁₇ₗ16-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ16-inj (fsuc fzero) fzero ()
M₁₇ₗ16-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ16-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ16-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ16-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ16-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ16 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ16 c k) ⊗ (ω₁₇ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₁₇ₗ16 q)) k)) ≡ T₀
orth₁₇ₗ16 fzero fzero = refl
orth₁₇ₗ16 fzero (fsuc fzero) = refl
orth₁₇ₗ16 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ16 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ16 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ16 = line-bound≡ B₁₇ A₁₇ₗ16 9 refl

--   叶子 17: 路径 (3, 2, 0, 0, 0), mask 选第 [2, 3, 4] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (2, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ17 : Fin 1 → Fin 2 → Trit
A₁₇ₗ17 fzero fzero = T₂
A₁₇ₗ17 fzero (fsuc fzero) = T₁

M₁₇ₗ17 : Fin 3 → Fin 5
M₁₇ₗ17 fzero = (fsuc (fsuc fzero))
M₁₇ₗ17 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ17 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ17-inj : ∀ q q′ → M₁₇ₗ17 q ≡ M₁₇ₗ17 q′ → q ≡ q′
M₁₇ₗ17-inj fzero fzero refl = refl
M₁₇ₗ17-inj fzero (fsuc fzero) ()
M₁₇ₗ17-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ17-inj (fsuc fzero) fzero ()
M₁₇ₗ17-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ17-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ17-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ17-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ17-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ17 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ17 c k) ⊗ (ω₁₇ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₇ₗ17 q)) k)) ≡ T₀
orth₁₇ₗ17 fzero fzero = refl
orth₁₇ₗ17 fzero (fsuc fzero) = refl
orth₁₇ₗ17 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ17 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ17 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ17 = line-bound≡ B₁₇ A₁₇ₗ17 9 refl

--   叶子 18: 路径 (3, 2, 1, 0, 0, 0), mask 选第 [3, 4, 5] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (2, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ18 : Fin 1 → Fin 2 → Trit
A₁₇ₗ18 fzero fzero = T₂
A₁₇ₗ18 fzero (fsuc fzero) = T₁

M₁₇ₗ18 : Fin 3 → Fin 6
M₁₇ₗ18 fzero = (fsuc (fsuc fzero))
M₁₇ₗ18 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ18 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ18-inj : ∀ q q′ → M₁₇ₗ18 q ≡ M₁₇ₗ18 q′ → q ≡ q′
M₁₇ₗ18-inj fzero fzero refl = refl
M₁₇ₗ18-inj fzero (fsuc fzero) ()
M₁₇ₗ18-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ18-inj (fsuc fzero) fzero ()
M₁₇ₗ18-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ18-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ18-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ18-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ18-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ18 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ18 c k) ⊗ (ω₁₇ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₇ₗ18 q)) k)) ≡ T₀
orth₁₇ₗ18 fzero fzero = refl
orth₁₇ₗ18 fzero (fsuc fzero) = refl
orth₁₇ₗ18 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ18 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ18 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ18 = line-bound≡ B₁₇ A₁₇ₗ18 9 refl

--   叶子 19: 路径 (3, 2, 1, 1, 0, 0, 0), mask 选第 [4, 5, 6] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (2, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ19 : Fin 1 → Fin 2 → Trit
A₁₇ₗ19 fzero fzero = T₂
A₁₇ₗ19 fzero (fsuc fzero) = T₁

M₁₇ₗ19 : Fin 3 → Fin 7
M₁₇ₗ19 fzero = (fsuc (fsuc fzero))
M₁₇ₗ19 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ19 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ19-inj : ∀ q q′ → M₁₇ₗ19 q ≡ M₁₇ₗ19 q′ → q ≡ q′
M₁₇ₗ19-inj fzero fzero refl = refl
M₁₇ₗ19-inj fzero (fsuc fzero) ()
M₁₇ₗ19-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ19-inj (fsuc fzero) fzero ()
M₁₇ₗ19-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ19-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ19-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ19-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ19-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ19 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ19 c k) ⊗ (ω₁₇ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₇ₗ19 q)) k)) ≡ T₀
orth₁₇ₗ19 fzero fzero = refl
orth₁₇ₗ19 fzero (fsuc fzero) = refl
orth₁₇ₗ19 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ19 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ19 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ19 = line-bound≡ B₁₇ A₁₇ₗ19 9 refl

--   叶子 20: 路径 (3, 2, 1, 1, 1), mask 选第 [2, 3, 4] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (0, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ20 : Fin 1 → Fin 2 → Trit
A₁₇ₗ20 fzero fzero = T₀
A₁₇ₗ20 fzero (fsuc fzero) = T₁

M₁₇ₗ20 : Fin 3 → Fin 5
M₁₇ₗ20 fzero = (fsuc (fsuc fzero))
M₁₇ₗ20 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ20 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ20-inj : ∀ q q′ → M₁₇ₗ20 q ≡ M₁₇ₗ20 q′ → q ≡ q′
M₁₇ₗ20-inj fzero fzero refl = refl
M₁₇ₗ20-inj fzero (fsuc fzero) ()
M₁₇ₗ20-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ20-inj (fsuc fzero) fzero ()
M₁₇ₗ20-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ20-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ20-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ20-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ20-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ20 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ20 c k) ⊗ (ω₁₇ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₁₇ₗ20 q)) k)) ≡ T₀
orth₁₇ₗ20 fzero fzero = refl
orth₁₇ₗ20 fzero (fsuc fzero) = refl
orth₁₇ₗ20 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ20 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ20 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ20 = line-bound≡ B₁₇ A₁₇ₗ20 9 refl

--   叶子 21: 路径 (3, 2, 2, 0, 0, 0), mask 选第 [3, 4, 5] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (2, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ21 : Fin 1 → Fin 2 → Trit
A₁₇ₗ21 fzero fzero = T₂
A₁₇ₗ21 fzero (fsuc fzero) = T₁

M₁₇ₗ21 : Fin 3 → Fin 6
M₁₇ₗ21 fzero = (fsuc (fsuc fzero))
M₁₇ₗ21 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ21 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ21-inj : ∀ q q′ → M₁₇ₗ21 q ≡ M₁₇ₗ21 q′ → q ≡ q′
M₁₇ₗ21-inj fzero fzero refl = refl
M₁₇ₗ21-inj fzero (fsuc fzero) ()
M₁₇ₗ21-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ21-inj (fsuc fzero) fzero ()
M₁₇ₗ21-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ21-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ21-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ21-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ21-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ21 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ21 c k) ⊗ (ω₁₇ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₇ₗ21 q)) k)) ≡ T₀
orth₁₇ₗ21 fzero fzero = refl
orth₁₇ₗ21 fzero (fsuc fzero) = refl
orth₁₇ₗ21 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ21 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ21 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ21 = line-bound≡ B₁₇ A₁₇ₗ21 9 refl

--   叶子 22: 路径 (3, 2, 2, 1, 0, 0, 0), mask 选第 [4, 5, 6] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (2, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ22 : Fin 1 → Fin 2 → Trit
A₁₇ₗ22 fzero fzero = T₂
A₁₇ₗ22 fzero (fsuc fzero) = T₁

M₁₇ₗ22 : Fin 3 → Fin 7
M₁₇ₗ22 fzero = (fsuc (fsuc fzero))
M₁₇ₗ22 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ22 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ22-inj : ∀ q q′ → M₁₇ₗ22 q ≡ M₁₇ₗ22 q′ → q ≡ q′
M₁₇ₗ22-inj fzero fzero refl = refl
M₁₇ₗ22-inj fzero (fsuc fzero) ()
M₁₇ₗ22-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ22-inj (fsuc fzero) fzero ()
M₁₇ₗ22-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ22-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ22-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ22-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ22-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ22 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ22 c k) ⊗ (ω₁₇ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₇ₗ22 q)) k)) ≡ T₀
orth₁₇ₗ22 fzero fzero = refl
orth₁₇ₗ22 fzero (fsuc fzero) = refl
orth₁₇ₗ22 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ22 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ22 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ22 = line-bound≡ B₁₇ A₁₇ₗ22 9 refl

--   叶子 23: 路径 (3, 2, 2, 1, 1, 0, 0, 0), mask 选第 [5, 6, 7] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (2, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ23 : Fin 1 → Fin 2 → Trit
A₁₇ₗ23 fzero fzero = T₂
A₁₇ₗ23 fzero (fsuc fzero) = T₁

M₁₇ₗ23 : Fin 3 → Fin 8
M₁₇ₗ23 fzero = (fsuc (fsuc fzero))
M₁₇ₗ23 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ23 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ23-inj : ∀ q q′ → M₁₇ₗ23 q ≡ M₁₇ₗ23 q′ → q ≡ q′
M₁₇ₗ23-inj fzero fzero refl = refl
M₁₇ₗ23-inj fzero (fsuc fzero) ()
M₁₇ₗ23-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ23-inj (fsuc fzero) fzero ()
M₁₇ₗ23-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ23-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ23-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ23-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ23-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ23 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ23 c k) ⊗ (ω₁₇ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₇ₗ23 q)) k)) ≡ T₀
orth₁₇ₗ23 fzero fzero = refl
orth₁₇ₗ23 fzero (fsuc fzero) = refl
orth₁₇ₗ23 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ23 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ23 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ23 = line-bound≡ B₁₇ A₁₇ₗ23 9 refl

--   叶子 24: 路径 (3, 2, 2, 1, 1, 1), mask 选第 [3, 4, 5] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (0, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ24 : Fin 1 → Fin 2 → Trit
A₁₇ₗ24 fzero fzero = T₀
A₁₇ₗ24 fzero (fsuc fzero) = T₁

M₁₇ₗ24 : Fin 3 → Fin 6
M₁₇ₗ24 fzero = (fsuc (fsuc fzero))
M₁₇ₗ24 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ24 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ24-inj : ∀ q q′ → M₁₇ₗ24 q ≡ M₁₇ₗ24 q′ → q ≡ q′
M₁₇ₗ24-inj fzero fzero refl = refl
M₁₇ₗ24-inj fzero (fsuc fzero) ()
M₁₇ₗ24-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ24-inj (fsuc fzero) fzero ()
M₁₇ₗ24-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ24-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ24-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ24-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ24-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ24 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ24 c k) ⊗ (ω₁₇ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₁₇ₗ24 q)) k)) ≡ T₀
orth₁₇ₗ24 fzero fzero = refl
orth₁₇ₗ24 fzero (fsuc fzero) = refl
orth₁₇ₗ24 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ24 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ24 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ24 = line-bound≡ B₁₇ A₁₇ₗ24 9 refl

--   叶子 25: 路径 (3, 2, 2, 2), mask 选第 [1, 2, 3] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (1, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ25 : Fin 1 → Fin 2 → Trit
A₁₇ₗ25 fzero fzero = T₁
A₁₇ₗ25 fzero (fsuc fzero) = T₁

M₁₇ₗ25 : Fin 3 → Fin 4
M₁₇ₗ25 fzero = (fsuc (fsuc fzero))
M₁₇ₗ25 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ25 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ25-inj : ∀ q q′ → M₁₇ₗ25 q ≡ M₁₇ₗ25 q′ → q ≡ q′
M₁₇ₗ25-inj fzero fzero refl = refl
M₁₇ₗ25-inj fzero (fsuc fzero) ()
M₁₇ₗ25-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ25-inj (fsuc fzero) fzero ()
M₁₇ₗ25-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ25-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ25-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ25-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ25-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ25 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ25 c k) ⊗ (ω₁₇ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (M₁₇ₗ25 q)) k)) ≡ T₀
orth₁₇ₗ25 fzero fzero = refl
orth₁₇ₗ25 fzero (fsuc fzero) = refl
orth₁₇ₗ25 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ25 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ25 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ25 = line-bound≡ B₁₇ A₁₇ₗ25 9 refl

--   叶子 26: 路径 (3, 3, 0, 0, 0), mask 选第 [2, 3, 4] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (2, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ26 : Fin 1 → Fin 2 → Trit
A₁₇ₗ26 fzero fzero = T₂
A₁₇ₗ26 fzero (fsuc fzero) = T₁

M₁₇ₗ26 : Fin 3 → Fin 5
M₁₇ₗ26 fzero = (fsuc (fsuc fzero))
M₁₇ₗ26 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ26 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ26-inj : ∀ q q′ → M₁₇ₗ26 q ≡ M₁₇ₗ26 q′ → q ≡ q′
M₁₇ₗ26-inj fzero fzero refl = refl
M₁₇ₗ26-inj fzero (fsuc fzero) ()
M₁₇ₗ26-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ26-inj (fsuc fzero) fzero ()
M₁₇ₗ26-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ26-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ26-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ26-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ26-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ26 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ26 c k) ⊗ (ω₁₇ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₇ₗ26 q)) k)) ≡ T₀
orth₁₇ₗ26 fzero fzero = refl
orth₁₇ₗ26 fzero (fsuc fzero) = refl
orth₁₇ₗ26 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ26 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ26 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ26 = line-bound≡ B₁₇ A₁₇ₗ26 9 refl

--   叶子 27: 路径 (3, 3, 1, 0, 0, 0), mask 选第 [3, 4, 5] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (2, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ27 : Fin 1 → Fin 2 → Trit
A₁₇ₗ27 fzero fzero = T₂
A₁₇ₗ27 fzero (fsuc fzero) = T₁

M₁₇ₗ27 : Fin 3 → Fin 6
M₁₇ₗ27 fzero = (fsuc (fsuc fzero))
M₁₇ₗ27 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ27 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ27-inj : ∀ q q′ → M₁₇ₗ27 q ≡ M₁₇ₗ27 q′ → q ≡ q′
M₁₇ₗ27-inj fzero fzero refl = refl
M₁₇ₗ27-inj fzero (fsuc fzero) ()
M₁₇ₗ27-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ27-inj (fsuc fzero) fzero ()
M₁₇ₗ27-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ27-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ27-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ27-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ27-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ27 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ27 c k) ⊗ (ω₁₇ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₇ₗ27 q)) k)) ≡ T₀
orth₁₇ₗ27 fzero fzero = refl
orth₁₇ₗ27 fzero (fsuc fzero) = refl
orth₁₇ₗ27 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ27 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ27 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ27 = line-bound≡ B₁₇ A₁₇ₗ27 9 refl

--   叶子 28: 路径 (3, 3, 1, 1, 0, 0, 0), mask 选第 [4, 5, 6] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (2, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ28 : Fin 1 → Fin 2 → Trit
A₁₇ₗ28 fzero fzero = T₂
A₁₇ₗ28 fzero (fsuc fzero) = T₁

M₁₇ₗ28 : Fin 3 → Fin 7
M₁₇ₗ28 fzero = (fsuc (fsuc fzero))
M₁₇ₗ28 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ28 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ28-inj : ∀ q q′ → M₁₇ₗ28 q ≡ M₁₇ₗ28 q′ → q ≡ q′
M₁₇ₗ28-inj fzero fzero refl = refl
M₁₇ₗ28-inj fzero (fsuc fzero) ()
M₁₇ₗ28-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ28-inj (fsuc fzero) fzero ()
M₁₇ₗ28-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ28-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ28-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ28-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ28-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ28 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ28 c k) ⊗ (ω₁₇ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₇ₗ28 q)) k)) ≡ T₀
orth₁₇ₗ28 fzero fzero = refl
orth₁₇ₗ28 fzero (fsuc fzero) = refl
orth₁₇ₗ28 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ28 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ28 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ28 = line-bound≡ B₁₇ A₁₇ₗ28 9 refl

--   叶子 29: 路径 (3, 3, 1, 1, 1), mask 选第 [2, 3, 4] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (0, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ29 : Fin 1 → Fin 2 → Trit
A₁₇ₗ29 fzero fzero = T₀
A₁₇ₗ29 fzero (fsuc fzero) = T₁

M₁₇ₗ29 : Fin 3 → Fin 5
M₁₇ₗ29 fzero = (fsuc (fsuc fzero))
M₁₇ₗ29 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ29 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ29-inj : ∀ q q′ → M₁₇ₗ29 q ≡ M₁₇ₗ29 q′ → q ≡ q′
M₁₇ₗ29-inj fzero fzero refl = refl
M₁₇ₗ29-inj fzero (fsuc fzero) ()
M₁₇ₗ29-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ29-inj (fsuc fzero) fzero ()
M₁₇ₗ29-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ29-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ29-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ29-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ29-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ29 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ29 c k) ⊗ (ω₁₇ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₁₇ₗ29 q)) k)) ≡ T₀
orth₁₇ₗ29 fzero fzero = refl
orth₁₇ₗ29 fzero (fsuc fzero) = refl
orth₁₇ₗ29 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ29 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ29 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ29 = line-bound≡ B₁₇ A₁₇ₗ29 9 refl

--   叶子 30: 路径 (3, 3, 2, 0, 0, 0), mask 选第 [3, 4, 5] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (2, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ30 : Fin 1 → Fin 2 → Trit
A₁₇ₗ30 fzero fzero = T₂
A₁₇ₗ30 fzero (fsuc fzero) = T₁

M₁₇ₗ30 : Fin 3 → Fin 6
M₁₇ₗ30 fzero = (fsuc (fsuc fzero))
M₁₇ₗ30 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ30 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ30-inj : ∀ q q′ → M₁₇ₗ30 q ≡ M₁₇ₗ30 q′ → q ≡ q′
M₁₇ₗ30-inj fzero fzero refl = refl
M₁₇ₗ30-inj fzero (fsuc fzero) ()
M₁₇ₗ30-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ30-inj (fsuc fzero) fzero ()
M₁₇ₗ30-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ30-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ30-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ30-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ30-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ30 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ30 c k) ⊗ (ω₁₇ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₇ₗ30 q)) k)) ≡ T₀
orth₁₇ₗ30 fzero fzero = refl
orth₁₇ₗ30 fzero (fsuc fzero) = refl
orth₁₇ₗ30 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ30 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ30 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ30 = line-bound≡ B₁₇ A₁₇ₗ30 9 refl

--   叶子 31: 路径 (3, 3, 2, 1, 0, 0, 0), mask 选第 [4, 5, 6] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (2, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ31 : Fin 1 → Fin 2 → Trit
A₁₇ₗ31 fzero fzero = T₂
A₁₇ₗ31 fzero (fsuc fzero) = T₁

M₁₇ₗ31 : Fin 3 → Fin 7
M₁₇ₗ31 fzero = (fsuc (fsuc fzero))
M₁₇ₗ31 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ31 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ31-inj : ∀ q q′ → M₁₇ₗ31 q ≡ M₁₇ₗ31 q′ → q ≡ q′
M₁₇ₗ31-inj fzero fzero refl = refl
M₁₇ₗ31-inj fzero (fsuc fzero) ()
M₁₇ₗ31-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ31-inj (fsuc fzero) fzero ()
M₁₇ₗ31-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ31-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ31-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ31-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ31-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ31 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ31 c k) ⊗ (ω₁₇ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₇ₗ31 q)) k)) ≡ T₀
orth₁₇ₗ31 fzero fzero = refl
orth₁₇ₗ31 fzero (fsuc fzero) = refl
orth₁₇ₗ31 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ31 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ31 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ31 = line-bound≡ B₁₇ A₁₇ₗ31 9 refl

--   叶子 32: 路径 (3, 3, 2, 1, 1, 0, 0, 0), mask 选第 [5, 6, 7] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (2, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ32 : Fin 1 → Fin 2 → Trit
A₁₇ₗ32 fzero fzero = T₂
A₁₇ₗ32 fzero (fsuc fzero) = T₁

M₁₇ₗ32 : Fin 3 → Fin 8
M₁₇ₗ32 fzero = (fsuc (fsuc fzero))
M₁₇ₗ32 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ32 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ32-inj : ∀ q q′ → M₁₇ₗ32 q ≡ M₁₇ₗ32 q′ → q ≡ q′
M₁₇ₗ32-inj fzero fzero refl = refl
M₁₇ₗ32-inj fzero (fsuc fzero) ()
M₁₇ₗ32-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ32-inj (fsuc fzero) fzero ()
M₁₇ₗ32-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ32-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ32-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ32-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ32-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ32 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ32 c k) ⊗ (ω₁₇ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₇ₗ32 q)) k)) ≡ T₀
orth₁₇ₗ32 fzero fzero = refl
orth₁₇ₗ32 fzero (fsuc fzero) = refl
orth₁₇ₗ32 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ32 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ32 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ32 = line-bound≡ B₁₇ A₁₇ₗ32 9 refl

--   叶子 33: 路径 (3, 3, 2, 1, 1, 1), mask 选第 [3, 4, 5] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (0, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ33 : Fin 1 → Fin 2 → Trit
A₁₇ₗ33 fzero fzero = T₀
A₁₇ₗ33 fzero (fsuc fzero) = T₁

M₁₇ₗ33 : Fin 3 → Fin 6
M₁₇ₗ33 fzero = (fsuc (fsuc fzero))
M₁₇ₗ33 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ33 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ33-inj : ∀ q q′ → M₁₇ₗ33 q ≡ M₁₇ₗ33 q′ → q ≡ q′
M₁₇ₗ33-inj fzero fzero refl = refl
M₁₇ₗ33-inj fzero (fsuc fzero) ()
M₁₇ₗ33-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ33-inj (fsuc fzero) fzero ()
M₁₇ₗ33-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ33-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ33-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ33-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ33-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ33 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ33 c k) ⊗ (ω₁₇ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₁₇ₗ33 q)) k)) ≡ T₀
orth₁₇ₗ33 fzero fzero = refl
orth₁₇ₗ33 fzero (fsuc fzero) = refl
orth₁₇ₗ33 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ33 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ33 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ33 = line-bound≡ B₁₇ A₁₇ₗ33 9 refl

--   叶子 34: 路径 (3, 3, 2, 2, 0, 0, 0), mask 选第 [4, 5, 6] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (2, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ34 : Fin 1 → Fin 2 → Trit
A₁₇ₗ34 fzero fzero = T₂
A₁₇ₗ34 fzero (fsuc fzero) = T₁

M₁₇ₗ34 : Fin 3 → Fin 7
M₁₇ₗ34 fzero = (fsuc (fsuc fzero))
M₁₇ₗ34 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ34 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ34-inj : ∀ q q′ → M₁₇ₗ34 q ≡ M₁₇ₗ34 q′ → q ≡ q′
M₁₇ₗ34-inj fzero fzero refl = refl
M₁₇ₗ34-inj fzero (fsuc fzero) ()
M₁₇ₗ34-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ34-inj (fsuc fzero) fzero ()
M₁₇ₗ34-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ34-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ34-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ34-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ34-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ34 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ34 c k) ⊗ (ω₁₇ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₇ₗ34 q)) k)) ≡ T₀
orth₁₇ₗ34 fzero fzero = refl
orth₁₇ₗ34 fzero (fsuc fzero) = refl
orth₁₇ₗ34 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ34 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ34 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ34 = line-bound≡ B₁₇ A₁₇ₗ34 9 refl

--   叶子 35: 路径 (3, 3, 2, 2, 1, 0, 0, 0), mask 选第 [5, 6, 7] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (2, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ35 : Fin 1 → Fin 2 → Trit
A₁₇ₗ35 fzero fzero = T₂
A₁₇ₗ35 fzero (fsuc fzero) = T₁

M₁₇ₗ35 : Fin 3 → Fin 8
M₁₇ₗ35 fzero = (fsuc (fsuc fzero))
M₁₇ₗ35 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ35 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ35-inj : ∀ q q′ → M₁₇ₗ35 q ≡ M₁₇ₗ35 q′ → q ≡ q′
M₁₇ₗ35-inj fzero fzero refl = refl
M₁₇ₗ35-inj fzero (fsuc fzero) ()
M₁₇ₗ35-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ35-inj (fsuc fzero) fzero ()
M₁₇ₗ35-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ35-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ35-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ35-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ35-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ35 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ35 c k) ⊗ (ω₁₇ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₇ₗ35 q)) k)) ≡ T₀
orth₁₇ₗ35 fzero fzero = refl
orth₁₇ₗ35 fzero (fsuc fzero) = refl
orth₁₇ₗ35 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ35 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ35 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ35 = line-bound≡ B₁₇ A₁₇ₗ35 9 refl

--   叶子 36: 路径 (3, 3, 2, 2, 1, 1, 0, 0, 0), mask 选第 [6, 7, 8] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (2, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ36 : Fin 1 → Fin 2 → Trit
A₁₇ₗ36 fzero fzero = T₂
A₁₇ₗ36 fzero (fsuc fzero) = T₁

M₁₇ₗ36 : Fin 3 → Fin 9
M₁₇ₗ36 fzero = (fsuc (fsuc fzero))
M₁₇ₗ36 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ36 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ36-inj : ∀ q q′ → M₁₇ₗ36 q ≡ M₁₇ₗ36 q′ → q ≡ q′
M₁₇ₗ36-inj fzero fzero refl = refl
M₁₇ₗ36-inj fzero (fsuc fzero) ()
M₁₇ₗ36-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ36-inj (fsuc fzero) fzero ()
M₁₇ₗ36-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ36-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ36-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ36-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ36-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ36 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ36 c k) ⊗ (ω₁₇ (path-nth (((((((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ fzero) ▷ fzero) ▷ fzero) (M₁₇ₗ36 q)) k)) ≡ T₀
orth₁₇ₗ36 fzero fzero = refl
orth₁₇ₗ36 fzero (fsuc fzero) = refl
orth₁₇ₗ36 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ36 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ36 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ36 = line-bound≡ B₁₇ A₁₇ₗ36 9 refl

--   叶子 37: 路径 (3, 3, 2, 2, 1, 1, 1), mask 选第 [4, 5, 6] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (0, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ37 : Fin 1 → Fin 2 → Trit
A₁₇ₗ37 fzero fzero = T₀
A₁₇ₗ37 fzero (fsuc fzero) = T₁

M₁₇ₗ37 : Fin 3 → Fin 7
M₁₇ₗ37 fzero = (fsuc (fsuc fzero))
M₁₇ₗ37 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ37 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ37-inj : ∀ q q′ → M₁₇ₗ37 q ≡ M₁₇ₗ37 q′ → q ≡ q′
M₁₇ₗ37-inj fzero fzero refl = refl
M₁₇ₗ37-inj fzero (fsuc fzero) ()
M₁₇ₗ37-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ37-inj (fsuc fzero) fzero ()
M₁₇ₗ37-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ37-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ37-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ37-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ37-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ37 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ37 c k) ⊗ (ω₁₇ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₁₇ₗ37 q)) k)) ≡ T₀
orth₁₇ₗ37 fzero fzero = refl
orth₁₇ₗ37 fzero (fsuc fzero) = refl
orth₁₇ₗ37 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ37 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ37 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ37 = line-bound≡ B₁₇ A₁₇ₗ37 9 refl

--   叶子 38: 路径 (3, 3, 2, 2, 2), mask 选第 [2, 3, 4] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (1, 1), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ38 : Fin 1 → Fin 2 → Trit
A₁₇ₗ38 fzero fzero = T₁
A₁₇ₗ38 fzero (fsuc fzero) = T₁

M₁₇ₗ38 : Fin 3 → Fin 5
M₁₇ₗ38 fzero = (fsuc (fsuc fzero))
M₁₇ₗ38 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ38 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ38-inj : ∀ q q′ → M₁₇ₗ38 q ≡ M₁₇ₗ38 q′ → q ≡ q′
M₁₇ₗ38-inj fzero fzero refl = refl
M₁₇ₗ38-inj fzero (fsuc fzero) ()
M₁₇ₗ38-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ38-inj (fsuc fzero) fzero ()
M₁₇ₗ38-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ38-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ38-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ38-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ38-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ38 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ38 c k) ⊗ (ω₁₇ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (M₁₇ₗ38 q)) k)) ≡ T₀
orth₁₇ₗ38 fzero fzero = refl
orth₁₇ₗ38 fzero (fsuc fzero) = refl
orth₁₇ₗ38 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ38 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ38 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ38 = line-bound≡ B₁₇ A₁₇ₗ38 9 refl

--   叶子 39: 路径 (3, 3, 3), mask 选第 [0, 1, 2] 格（从最早的一格数起; 内核的 path-nth 从最新数起, 所以 M 取 [2, 1, 0]; popcount 3）, h = (1, 0), rk(M) = 3 → 界 9; 证书: 轨道 3（flatten, 9）
A₁₇ₗ39 : Fin 1 → Fin 2 → Trit
A₁₇ₗ39 fzero fzero = T₁
A₁₇ₗ39 fzero (fsuc fzero) = T₀

M₁₇ₗ39 : Fin 3 → Fin 3
M₁₇ₗ39 fzero = (fsuc (fsuc fzero))
M₁₇ₗ39 (fsuc fzero) = (fsuc fzero)
M₁₇ₗ39 (fsuc (fsuc fzero)) = fzero

M₁₇ₗ39-inj : ∀ q q′ → M₁₇ₗ39 q ≡ M₁₇ₗ39 q′ → q ≡ q′
M₁₇ₗ39-inj fzero fzero refl = refl
M₁₇ₗ39-inj fzero (fsuc fzero) ()
M₁₇ₗ39-inj fzero (fsuc (fsuc fzero)) ()
M₁₇ₗ39-inj (fsuc fzero) fzero ()
M₁₇ₗ39-inj (fsuc fzero) (fsuc fzero) refl = refl
M₁₇ₗ39-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₁₇ₗ39-inj (fsuc (fsuc fzero)) fzero ()
M₁₇ₗ39-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₁₇ₗ39-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl

orth₁₇ₗ39 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₁₇ₗ39 c k) ⊗ (ω₁₇ (path-nth (((ε ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (M₁₇ₗ39 q)) k)) ≡ T₀
orth₁₇ₗ39 fzero fzero = refl
orth₁₇ₗ39 fzero (fsuc fzero) = refl
orth₁₇ₗ39 fzero (fsuc (fsuc fzero)) = refl

hyp₁₇ₗ39 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₇ₗ39 c k) ⊗ (T₁₇ k y z))) r → 9 ≤ r
hyp₁₇ₗ39 = line-bound≡ B₁₇ A₁₇ₗ39 9 refl

-- 树（与验证端的 DFS 逐条一致）
tree₁₇ : BT 4 12 2 ω₁₇ (Pos 3) (Out 3) T₁₇ zero ε 4
tree₁₇ = node ((s≤s (s≤s z≤n)))
  (λ {
    fzero h → node ((s≤s (s≤s (s≤s z≤n))))
    (λ {
      fzero h → node ((s≤s (s≤s (s≤s (s≤s z≤n)))))
      (λ {
        fzero h → leaf 1 3 A₁₇ₗ0 M₁₇ₗ0 M₁₇ₗ0-inj orth₁₇ₗ0 9 hyp₁₇ₗ0 ≤-refl
        ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
        ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
        ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
       })
      ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
      ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
      ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
     })
    ; (fsuc fzero) h → node ((s≤s (s≤s (s≤s z≤n))))
    (λ {
      fzero h → node ((s≤s (s≤s (s≤s (s≤s z≤n)))))
      (λ {
        fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → leaf 1 3 A₁₇ₗ1 M₁₇ₗ1 M₁₇ₗ1-inj orth₁₇ₗ1 9 hyp₁₇ₗ1 ≤-refl
          ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
         })
        ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
        ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
        ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
       })
      ; (fsuc fzero) h → node ((s≤s (s≤s (s≤s (s≤s z≤n)))))
      (λ {
        fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → leaf 1 3 A₁₇ₗ2 M₁₇ₗ2 M₁₇ₗ2-inj orth₁₇ₗ2 9 hyp₁₇ₗ2 ≤-refl
            ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
           })
          ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
         })
        ; (fsuc fzero) h → leaf 1 3 A₁₇ₗ3 M₁₇ₗ3 M₁₇ₗ3-inj orth₁₇ₗ3 9 hyp₁₇ₗ3 ≤-refl
        ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 2 2 (s≤s (s≤s z≤n)) h)
        ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 2 3 (s≤s (s≤s z≤n)) h)
       })
      ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 2 2 (s≤s (s≤s z≤n)) h)
      ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 2 3 (s≤s (s≤s z≤n)) h)
     })
    ; (fsuc (fsuc fzero)) h → node ((s≤s (s≤s (s≤s z≤n))))
    (λ {
      fzero h → node ((s≤s (s≤s (s≤s (s≤s z≤n)))))
      (λ {
        fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → leaf 1 3 A₁₇ₗ4 M₁₇ₗ4 M₁₇ₗ4-inj orth₁₇ₗ4 9 hyp₁₇ₗ4 ≤-refl
          ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
         })
        ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
        ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
        ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
       })
      ; (fsuc fzero) h → node ((s≤s (s≤s (s≤s (s≤s z≤n)))))
      (λ {
        fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → leaf 1 3 A₁₇ₗ5 M₁₇ₗ5 M₁₇ₗ5-inj orth₁₇ₗ5 9 hyp₁₇ₗ5 ≤-refl
            ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
           })
          ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
         })
        ; (fsuc fzero) h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
            (λ {
              fzero h → leaf 1 3 A₁₇ₗ6 M₁₇ₗ6 M₁₇ₗ6-inj orth₁₇ₗ6 9 hyp₁₇ₗ6 ≤-refl
              ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
              ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
              ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
             })
            ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
           })
          ; (fsuc fzero) h → leaf 1 3 A₁₇ₗ7 M₁₇ₗ7 M₁₇ₗ7-inj orth₁₇ₗ7 9 hyp₁₇ₗ7 ≤-refl
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 2 2 (s≤s (s≤s z≤n)) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 2 3 (s≤s (s≤s z≤n)) h)
         })
        ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 2 2 (s≤s (s≤s z≤n)) h)
        ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 2 3 (s≤s (s≤s z≤n)) h)
       })
      ; (fsuc (fsuc fzero)) h → node ((s≤s (s≤s (s≤s (s≤s z≤n)))))
      (λ {
        fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → leaf 1 3 A₁₇ₗ8 M₁₇ₗ8 M₁₇ₗ8-inj orth₁₇ₗ8 9 hyp₁₇ₗ8 ≤-refl
            ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
           })
          ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
         })
        ; (fsuc fzero) h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
            (λ {
              fzero h → leaf 1 3 A₁₇ₗ9 M₁₇ₗ9 M₁₇ₗ9-inj orth₁₇ₗ9 9 hyp₁₇ₗ9 ≤-refl
              ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
              ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
              ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
             })
            ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
           })
          ; (fsuc fzero) h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
            (λ {
              fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
              (λ {
                fzero h → leaf 1 3 A₁₇ₗ10 M₁₇ₗ10 M₁₇ₗ10-inj orth₁₇ₗ10 9 hyp₁₇ₗ10 ≤-refl
                ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
                ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
                ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
               })
              ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
              ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
              ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
             })
            ; (fsuc fzero) h → leaf 1 3 A₁₇ₗ11 M₁₇ₗ11 M₁₇ₗ11-inj orth₁₇ₗ11 9 hyp₁₇ₗ11 ≤-refl
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 2 2 (s≤s (s≤s z≤n)) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 2 3 (s≤s (s≤s z≤n)) h)
           })
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 2 2 (s≤s (s≤s z≤n)) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 2 3 (s≤s (s≤s z≤n)) h)
         })
        ; (fsuc (fsuc fzero)) h → leaf 1 3 A₁₇ₗ12 M₁₇ₗ12 M₁₇ₗ12-inj orth₁₇ₗ12 9 hyp₁₇ₗ12 ≤-refl
        ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 3 3 (s≤s (s≤s (s≤s z≤n))) h)
       })
      ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 3 3 (s≤s (s≤s (s≤s z≤n))) h)
     })
    ; (fsuc (fsuc (fsuc fzero))) h → node ((s≤s (s≤s (s≤s z≤n))))
    (λ {
      fzero h → node ((s≤s (s≤s (s≤s (s≤s z≤n)))))
      (λ {
        fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → leaf 1 3 A₁₇ₗ13 M₁₇ₗ13 M₁₇ₗ13-inj orth₁₇ₗ13 9 hyp₁₇ₗ13 ≤-refl
          ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
         })
        ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
        ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
        ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
       })
      ; (fsuc fzero) h → node ((s≤s (s≤s (s≤s (s≤s z≤n)))))
      (λ {
        fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → leaf 1 3 A₁₇ₗ14 M₁₇ₗ14 M₁₇ₗ14-inj orth₁₇ₗ14 9 hyp₁₇ₗ14 ≤-refl
            ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
           })
          ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
         })
        ; (fsuc fzero) h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
            (λ {
              fzero h → leaf 1 3 A₁₇ₗ15 M₁₇ₗ15 M₁₇ₗ15-inj orth₁₇ₗ15 9 hyp₁₇ₗ15 ≤-refl
              ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
              ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
              ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
             })
            ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
           })
          ; (fsuc fzero) h → leaf 1 3 A₁₇ₗ16 M₁₇ₗ16 M₁₇ₗ16-inj orth₁₇ₗ16 9 hyp₁₇ₗ16 ≤-refl
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 2 2 (s≤s (s≤s z≤n)) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 2 3 (s≤s (s≤s z≤n)) h)
         })
        ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 2 2 (s≤s (s≤s z≤n)) h)
        ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 2 3 (s≤s (s≤s z≤n)) h)
       })
      ; (fsuc (fsuc fzero)) h → node ((s≤s (s≤s (s≤s (s≤s z≤n)))))
      (λ {
        fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → leaf 1 3 A₁₇ₗ17 M₁₇ₗ17 M₁₇ₗ17-inj orth₁₇ₗ17 9 hyp₁₇ₗ17 ≤-refl
            ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
           })
          ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
         })
        ; (fsuc fzero) h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
            (λ {
              fzero h → leaf 1 3 A₁₇ₗ18 M₁₇ₗ18 M₁₇ₗ18-inj orth₁₇ₗ18 9 hyp₁₇ₗ18 ≤-refl
              ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
              ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
              ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
             })
            ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
           })
          ; (fsuc fzero) h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
            (λ {
              fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
              (λ {
                fzero h → leaf 1 3 A₁₇ₗ19 M₁₇ₗ19 M₁₇ₗ19-inj orth₁₇ₗ19 9 hyp₁₇ₗ19 ≤-refl
                ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
                ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
                ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
               })
              ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
              ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
              ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
             })
            ; (fsuc fzero) h → leaf 1 3 A₁₇ₗ20 M₁₇ₗ20 M₁₇ₗ20-inj orth₁₇ₗ20 9 hyp₁₇ₗ20 ≤-refl
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 2 2 (s≤s (s≤s z≤n)) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 2 3 (s≤s (s≤s z≤n)) h)
           })
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 2 2 (s≤s (s≤s z≤n)) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 2 3 (s≤s (s≤s z≤n)) h)
         })
        ; (fsuc (fsuc fzero)) h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
            (λ {
              fzero h → leaf 1 3 A₁₇ₗ21 M₁₇ₗ21 M₁₇ₗ21-inj orth₁₇ₗ21 9 hyp₁₇ₗ21 ≤-refl
              ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
              ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
              ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
             })
            ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
           })
          ; (fsuc fzero) h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
            (λ {
              fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
              (λ {
                fzero h → leaf 1 3 A₁₇ₗ22 M₁₇ₗ22 M₁₇ₗ22-inj orth₁₇ₗ22 9 hyp₁₇ₗ22 ≤-refl
                ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
                ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
                ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
               })
              ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
              ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
              ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
             })
            ; (fsuc fzero) h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
            (λ {
              fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
              (λ {
                fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                (λ {
                  fzero h → leaf 1 3 A₁₇ₗ23 M₁₇ₗ23 M₁₇ₗ23-inj orth₁₇ₗ23 9 hyp₁₇ₗ23 ≤-refl
                  ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
                  ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
                  ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
                 })
                ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
                ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
                ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
               })
              ; (fsuc fzero) h → leaf 1 3 A₁₇ₗ24 M₁₇ₗ24 M₁₇ₗ24-inj orth₁₇ₗ24 9 hyp₁₇ₗ24 ≤-refl
              ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 2 2 (s≤s (s≤s z≤n)) h)
              ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 2 3 (s≤s (s≤s z≤n)) h)
             })
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 2 2 (s≤s (s≤s z≤n)) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 2 3 (s≤s (s≤s z≤n)) h)
           })
          ; (fsuc (fsuc fzero)) h → leaf 1 3 A₁₇ₗ25 M₁₇ₗ25 M₁₇ₗ25-inj orth₁₇ₗ25 9 hyp₁₇ₗ25 ≤-refl
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 3 3 (s≤s (s≤s (s≤s z≤n))) h)
         })
        ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 3 3 (s≤s (s≤s (s≤s z≤n))) h)
       })
      ; (fsuc (fsuc (fsuc fzero))) h → node ((s≤s (s≤s (s≤s (s≤s z≤n)))))
      (λ {
        fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → leaf 1 3 A₁₇ₗ26 M₁₇ₗ26 M₁₇ₗ26-inj orth₁₇ₗ26 9 hyp₁₇ₗ26 ≤-refl
            ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
           })
          ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
         })
        ; (fsuc fzero) h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
            (λ {
              fzero h → leaf 1 3 A₁₇ₗ27 M₁₇ₗ27 M₁₇ₗ27-inj orth₁₇ₗ27 9 hyp₁₇ₗ27 ≤-refl
              ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
              ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
              ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
             })
            ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
           })
          ; (fsuc fzero) h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
            (λ {
              fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
              (λ {
                fzero h → leaf 1 3 A₁₇ₗ28 M₁₇ₗ28 M₁₇ₗ28-inj orth₁₇ₗ28 9 hyp₁₇ₗ28 ≤-refl
                ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
                ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
                ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
               })
              ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
              ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
              ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
             })
            ; (fsuc fzero) h → leaf 1 3 A₁₇ₗ29 M₁₇ₗ29 M₁₇ₗ29-inj orth₁₇ₗ29 9 hyp₁₇ₗ29 ≤-refl
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 2 2 (s≤s (s≤s z≤n)) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 2 3 (s≤s (s≤s z≤n)) h)
           })
          ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 2 2 (s≤s (s≤s z≤n)) h)
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 2 3 (s≤s (s≤s z≤n)) h)
         })
        ; (fsuc (fsuc fzero)) h → node ((s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
        (λ {
          fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
            (λ {
              fzero h → leaf 1 3 A₁₇ₗ30 M₁₇ₗ30 M₁₇ₗ30-inj orth₁₇ₗ30 9 hyp₁₇ₗ30 ≤-refl
              ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
              ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
              ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
             })
            ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
           })
          ; (fsuc fzero) h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
            (λ {
              fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
              (λ {
                fzero h → leaf 1 3 A₁₇ₗ31 M₁₇ₗ31 M₁₇ₗ31-inj orth₁₇ₗ31 9 hyp₁₇ₗ31 ≤-refl
                ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
                ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
                ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
               })
              ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
              ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
              ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
             })
            ; (fsuc fzero) h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
            (λ {
              fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
              (λ {
                fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                (λ {
                  fzero h → leaf 1 3 A₁₇ₗ32 M₁₇ₗ32 M₁₇ₗ32-inj orth₁₇ₗ32 9 hyp₁₇ₗ32 ≤-refl
                  ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
                  ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
                  ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
                 })
                ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
                ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
                ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
               })
              ; (fsuc fzero) h → leaf 1 3 A₁₇ₗ33 M₁₇ₗ33 M₁₇ₗ33-inj orth₁₇ₗ33 9 hyp₁₇ₗ33 ≤-refl
              ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 2 2 (s≤s (s≤s z≤n)) h)
              ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 2 3 (s≤s (s≤s z≤n)) h)
             })
            ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 2 2 (s≤s (s≤s z≤n)) h)
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 2 3 (s≤s (s≤s z≤n)) h)
           })
          ; (fsuc (fsuc fzero)) h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
          (λ {
            fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
            (λ {
              fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
              (λ {
                fzero h → leaf 1 3 A₁₇ₗ34 M₁₇ₗ34 M₁₇ₗ34-inj orth₁₇ₗ34 9 hyp₁₇ₗ34 ≤-refl
                ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
                ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
                ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
               })
              ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
              ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
              ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
             })
            ; (fsuc fzero) h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
            (λ {
              fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
              (λ {
                fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                (λ {
                  fzero h → leaf 1 3 A₁₇ₗ35 M₁₇ₗ35 M₁₇ₗ35-inj orth₁₇ₗ35 9 hyp₁₇ₗ35 ≤-refl
                  ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
                  ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
                  ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
                 })
                ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
                ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
                ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
               })
              ; (fsuc fzero) h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
              (λ {
                fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                (λ {
                  fzero h → node ((s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                  (λ {
                    fzero h → leaf 1 3 A₁₇ₗ36 M₁₇ₗ36 M₁₇ₗ36-inj orth₁₇ₗ36 9 hyp₁₇ₗ36 ≤-refl
                    ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
                    ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
                    ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
                   })
                  ; (fsuc fzero) h → ⊥-elim (idx-absurd 1 1 (s≤s z≤n) h)
                  ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 1 2 (s≤s z≤n) h)
                  ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 1 3 (s≤s z≤n) h)
                 })
                ; (fsuc fzero) h → leaf 1 3 A₁₇ₗ37 M₁₇ₗ37 M₁₇ₗ37-inj orth₁₇ₗ37 9 hyp₁₇ₗ37 ≤-refl
                ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 2 2 (s≤s (s≤s z≤n)) h)
                ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 2 3 (s≤s (s≤s z≤n)) h)
               })
              ; (fsuc (fsuc fzero)) h → ⊥-elim (idx-absurd 2 2 (s≤s (s≤s z≤n)) h)
              ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 2 3 (s≤s (s≤s z≤n)) h)
             })
            ; (fsuc (fsuc fzero)) h → leaf 1 3 A₁₇ₗ38 M₁₇ₗ38 M₁₇ₗ38-inj orth₁₇ₗ38 9 hyp₁₇ₗ38 ≤-refl
            ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 3 3 (s≤s (s≤s (s≤s z≤n))) h)
           })
          ; (fsuc (fsuc (fsuc fzero))) h → ⊥-elim (idx-absurd 3 3 (s≤s (s≤s (s≤s z≤n))) h)
         })
        ; (fsuc (fsuc (fsuc fzero))) h → leaf 1 3 A₁₇ₗ39 M₁₇ₗ39 M₁₇ₗ39-inj orth₁₇ₗ39 9 hyp₁₇ₗ39 ≤-refl
       })
     })
   })

-- ★★ 轨道 17 上的张量至少 12 项
V₁₇-bound : ∀ r → RankLE (Fin 2 → Trit) (Pos 3) (Out 3) (TB B₁₇) r → 12 ≤ r
V₁₇-bound r ρ = bt-sound ω₁₇ (Pos 3) (Out 3) T₁₇ fzero cov₁₇ tree₁₇ r (rank-ix B₁₇ ρ)
