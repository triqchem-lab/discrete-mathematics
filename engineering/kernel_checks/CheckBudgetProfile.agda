{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckBudgetProfile —— M26 / M27 独立检查件（TensorRankBudgetGF3 / TensorRankProfileGF3）, exit=0 即通过。
--   ① 主签名逐字重述;
--   ② 端到端哨兵: Strassen 的 7 个首因子拆成 8 个秩一片块（6 个秩一矩阵 + 单位阵拆 2 片）,
--      rank-budget 给出 2³ ≤ 8（取等）——片块的拼装等式由内核归约核对;
--   ③ 负对照: 如果有人能把同样的首因子拼成 3 个片块, rank-budget 会给出 8 ≤ 3, 矛盾;
--   ④ profiles-19 / profiles-23 的实例读法。
module CheckBudgetProfile where

open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (<⇒≱; ≤-refl)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (Dec; ¬_)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out; mm; oneIf; RankLE₃; rank-strassen)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE; rankLE₃→idx)
open import Sovereign.Algebra.LinearAlgebra.TensorRankBudgetGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankProfileGF3

open RankLE using (ra)
open Pieces using (ℓ; rv; own; assemble)

--------------------------------------------------------------------------------
-- ① 主签名逐字重述
--------------------------------------------------------------------------------

chk-rank-budget-type :
  ∀ n r N (ρ : RankLE (Pos n) (Pos n) (Out n) (mm n) r) →
  Pieces n N r (ra ρ) → n * n * n ≤ N
chk-rank-budget-type = rank-budget

chk-profiles-19-type :
  ∀ n₁ n₂ n₃ → n₁ + n₂ + n₃ ≡ 19 → n₁ + 2 * n₂ + 3 * n₃ ≡ 27 →
  (n₁ ≡ 11 × n₂ ≡ 8 × n₃ ≡ 0) ⊎
  (n₁ ≡ 12 × n₂ ≡ 6 × n₃ ≡ 1) ⊎
  (n₁ ≡ 13 × n₂ ≡ 4 × n₃ ≡ 2) ⊎
  (n₁ ≡ 14 × n₂ ≡ 2 × n₃ ≡ 3) ⊎
  (n₁ ≡ 15 × n₂ ≡ 0 × n₃ ≡ 4)
chk-profiles-19-type = profiles-19

chk-profiles-23-type :
  ∀ n₁ n₂ n₃ → n₁ + n₂ + n₃ ≡ 23 → n₁ + 2 * n₂ + 3 * n₃ ≡ 27 →
  (n₁ ≡ 19 × n₂ ≡ 4 × n₃ ≡ 0) ⊎
  (n₁ ≡ 20 × n₂ ≡ 2 × n₃ ≡ 1) ⊎
  (n₁ ≡ 21 × n₂ ≡ 0 × n₃ ≡ 2)
chk-profiles-23-type = profiles-23

-- Pieces 记录的四个字段（读法）
chk-pieces-ℓ : ∀ {n N r} {a : Fin r → Pos n → Trit} → Pieces n N r a → Fin N → Fin n → Trit
chk-pieces-ℓ = ℓ
chk-pieces-rv : ∀ {n N r} {a : Fin r → Pos n → Trit} → Pieces n N r a → Fin N → Fin n → Trit
chk-pieces-rv = rv
chk-pieces-own : ∀ {n N r} {a : Fin r → Pos n → Trit} → Pieces n N r a → Fin N → Fin r
chk-pieces-own = own
chk-pieces-assemble : ∀ {n N r} {a : Fin r → Pos n → Trit} (pc : Pieces n N r a) t i j →
  a t (i , j) ≡ sumFin (λ u → oneIf (own pc u) t ⊗ ((ℓ pc u i) ⊗ (rv pc u j)))
chk-pieces-assemble pc = assemble pc

--------------------------------------------------------------------------------
-- ② 端到端哨兵: Strassen 的首因子拆成 8 个片块
--------------------------------------------------------------------------------

ρS : RankLE (Pos 2) (Pos 2) (Out 2) (mm 2) 7
ρS = rankLE₃→idx 2 7 rank-strassen

-- 2 维向量
e₁ : Fin 2 → Trit
e₁ fzero = T₁
e₁ (fsuc fzero) = T₀

e₂ : Fin 2 → Trit
e₂ fzero = T₀
e₂ (fsuc fzero) = T₁

u₁₁ : Fin 2 → Trit            -- (1, 1)
u₁₁ _ = T₁

u₂₁ : Fin 2 → Trit            -- (−1, 1)
u₂₁ fzero = T₂
u₂₁ (fsuc fzero) = T₁

u₁₂ : Fin 2 → Trit            -- (1, −1)
u₁₂ fzero = T₁
u₁₂ (fsuc fzero) = T₂

o₁ : Fin 2 → Trit             -- (0, 1)
o₁ fzero = T₀
o₁ (fsuc fzero) = T₁

-- Fin 7 的前七项
t₀ t₁ t₂ t₃ t₄ t₅ t₆ : Fin 7
t₀ = fzero
t₁ = fsuc fzero
t₂ = fsuc (fsuc fzero)
t₃ = fsuc (fsuc (fsuc fzero))
t₄ = fsuc (fsuc (fsuc (fsuc fzero)))
t₅ = fsuc (fsuc (fsuc (fsuc (fsuc fzero))))
t₆ = fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))

-- 8 个片块: 左向量、右向量、所属的项
--   t₀: [[1,0],[0,1]] = e₁⊗e₁ + e₂⊗e₂ (两片)        t₁: [[0,0],[1,1]] = e₂⊗u₁₁
--   t₂: [[1,0],[0,0]] = e₁⊗e₁                        t₃: [[0,0],[0,1]] = e₂⊗e₂
--   t₄: [[1,1],[0,0]] = e₁⊗u₁₁                       t₅: [[−1,0],[1,0]] = u₂₁⊗e₁
--   t₆: [[0,1],[0,−1]] = u₁₂⊗o₁
ℓS : Fin 8 → Fin 2 → Trit
ℓS fzero = e₁
ℓS (fsuc fzero) = e₂
ℓS (fsuc (fsuc fzero)) = e₂
ℓS (fsuc (fsuc (fsuc fzero))) = e₁
ℓS (fsuc (fsuc (fsuc (fsuc fzero)))) = e₂
ℓS (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = e₁
ℓS (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = u₂₁
ℓS (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = u₁₂

rvS : Fin 8 → Fin 2 → Trit
rvS fzero = e₁
rvS (fsuc fzero) = e₂
rvS (fsuc (fsuc fzero)) = u₁₁
rvS (fsuc (fsuc (fsuc fzero))) = e₁
rvS (fsuc (fsuc (fsuc (fsuc fzero)))) = e₂
rvS (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = u₁₁
rvS (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = e₁
rvS (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = o₁

ownS : Fin 8 → Fin 7
ownS fzero = t₀
ownS (fsuc fzero) = t₀
ownS (fsuc (fsuc fzero)) = t₁
ownS (fsuc (fsuc (fsuc fzero))) = t₂
ownS (fsuc (fsuc (fsuc (fsuc fzero)))) = t₃
ownS (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = t₄
ownS (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = t₅
ownS (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = t₆

-- 拼装等式: 指标是构造子时两边才归约, 所以按 7 × 4 = 28 种情形逐一写 refl（由脚本展开）。
-- 注意左边必须写构造子并套括号: 写 t₀ 会被当成一个名叫 t₀ 的新变量; 复合模式不套括号会被拆开。
assembleS : ∀ t i j → ra ρS t (i , j) ≡ sumFin (λ u → oneIf (ownS u) t ⊗ (ℓS u i ⊗ rvS u j))
assembleS (fzero) fzero fzero = refl
assembleS (fzero) fzero (fsuc fzero) = refl
assembleS (fzero) (fsuc fzero) fzero = refl
assembleS (fzero) (fsuc fzero) (fsuc fzero) = refl
assembleS (fsuc fzero) fzero fzero = refl
assembleS (fsuc fzero) fzero (fsuc fzero) = refl
assembleS (fsuc fzero) (fsuc fzero) fzero = refl
assembleS (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
assembleS (fsuc (fsuc (fzero))) fzero fzero = refl
assembleS (fsuc (fsuc (fzero))) fzero (fsuc fzero) = refl
assembleS (fsuc (fsuc (fzero))) (fsuc fzero) fzero = refl
assembleS (fsuc (fsuc (fzero))) (fsuc fzero) (fsuc fzero) = refl
assembleS (fsuc (fsuc (fsuc (fzero)))) fzero fzero = refl
assembleS (fsuc (fsuc (fsuc (fzero)))) fzero (fsuc fzero) = refl
assembleS (fsuc (fsuc (fsuc (fzero)))) (fsuc fzero) fzero = refl
assembleS (fsuc (fsuc (fsuc (fzero)))) (fsuc fzero) (fsuc fzero) = refl
assembleS (fsuc (fsuc (fsuc (fsuc (fzero))))) fzero fzero = refl
assembleS (fsuc (fsuc (fsuc (fsuc (fzero))))) fzero (fsuc fzero) = refl
assembleS (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc fzero) fzero = refl
assembleS (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc fzero) (fsuc fzero) = refl
assembleS (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) fzero fzero = refl
assembleS (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) fzero (fsuc fzero) = refl
assembleS (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc fzero) fzero = refl
assembleS (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc fzero) (fsuc fzero) = refl
assembleS (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) fzero fzero = refl
assembleS (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) fzero (fsuc fzero) = refl
assembleS (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc fzero) fzero = refl
assembleS (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc fzero) (fsuc fzero) = refl
assembleS (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc ()))))))) i j

pieces-strassen : Pieces 2 8 7 (ra ρS)
pieces-strassen = record { ℓ = ℓS ; rv = rvS ; own = ownS ; assemble = assembleS }

-- ★ 秩预算在 Strassen 上取等: 8 ≤ 8
budget-strassen : 2 * 2 * 2 ≤ 8
budget-strassen = rank-budget 2 7 8 ρS pieces-strassen

--------------------------------------------------------------------------------
-- ③ 负对照: 3 个片块拼不出这 7 个首因子
--------------------------------------------------------------------------------

-- 8 ≤ 3 要用「3 < 8」来否: 字面量 8 ≤ 3 对覆盖检查器不是空类型
8≤3→⊥ : 8 ≤ 3 → ⊥
8≤3→⊥ = <⇒≱ (s≤s (s≤s (s≤s (s≤s z≤n))))

fake-pieces-absurd : Pieces 2 3 7 (ra ρS) → ⊥
fake-pieces-absurd pc = 8≤3→⊥ (rank-budget 2 7 3 ρS pc)

-- 同理 7 个片块也不行（Strassen 的 Σ 秩恰是 8, 一个都省不掉）
8≤7→⊥ : 8 ≤ 7 → ⊥
8≤7→⊥ = <⇒≱ (s≤s ≤-refl)

seven-pieces-absurd : Pieces 2 7 7 (ra ρS) → ⊥
seven-pieces-absurd pc = 8≤7→⊥ (rank-budget 2 7 7 ρS pc)

--------------------------------------------------------------------------------
-- ④ 剖面的读法
--------------------------------------------------------------------------------

-- (11,8,0) 是合法的剖面: 代入 profiles-19 得到五支之一
chk-11-8-0 :
  (11 ≡ 11 × 8 ≡ 8 × 0 ≡ 0) ⊎
  (11 ≡ 12 × 8 ≡ 6 × 0 ≡ 1) ⊎
  (11 ≡ 13 × 8 ≡ 4 × 0 ≡ 2) ⊎
  (11 ≡ 14 × 8 ≡ 2 × 0 ≡ 3) ⊎
  (11 ≡ 15 × 8 ≡ 0 × 0 ≡ 4)
chk-11-8-0 = profiles-19 11 8 0 refl refl

-- (10,9,0) 的 Σ 秩是 28, 第二个前提写不出来; 强行代入时让内核用一个荒谬等式来消解
chk-10-9-0-needs-27 : 10 + 2 * 9 + 3 * 0 ≡ 27 → (10 ≡ 11 × 9 ≡ 8 × 0 ≡ 0) ⊎ _
chk-10-9-0-needs-27 e = profiles-19 10 9 0 refl e

-- r = 19、Σ 秩 = 28（Δ = 1）的 (10,9,0) 不满足 profiles-19 的前提
chk-Δ1-not-premise : ¬ (10 + 2 * 9 + 3 * 0 ≡ 27)
chk-Δ1-not-premise ()
