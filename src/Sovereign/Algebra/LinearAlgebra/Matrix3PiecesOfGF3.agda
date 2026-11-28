{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.Matrix3PiecesOfGF3
-- M35（5c 余下一步）: 把每一项的秩一分解拼成一个 Pieces, 接上 M27 的秩预算 ⟹ 真实分解的 Σ 秩 ≥ n³（2026-11-28 登记）。
--
-- 数学背景
--   M27（秩预算）: 首因子由 N 个片拼成 ⟹ n³ ≤ N。M33: 每个首因子 a t 都能写成 rk (a t) 个秩一片（RankF 的 upper）。
--   把这 r 组片拼成一张表（共 Σ rk 片）, 就得到片数恰为 Σ rk 的 Pieces; 代入 M27:
--       n³ ≤ Σₜ rk (a t)        —— 对真实分解说的「Σ 秩 ≥ n³」。
--   与 M34（Σ 秩 ≤ N）合起来: 对任何片数为 N 的拼法, n³ ≤ Σ 秩 ≤ N。
--   拼接 pieces-cons: 把一项的 k 片接在已有的 N 片前面, 索引取 Fin (k + N), 用 splitAt k 分流;
--   求和用库内的 sumFin-↑ 拆成前后两段（低段是这一项的片, 高段是原有的片）。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   · fsuc-inj′、oneIf-fsuc、Pieces-cong（项点态相等可换）、consA;
--   · ★ pieces-cons（一项的 k 片接在 N 片前面）、★ piecesOf（对项数归纳, 拼成 Σℕ k 片的 Pieces）;
--   · ★★★ Σ-rank-budget : 27 ≤ Σₜ rk (ra ρ t)（对 ⟨3,3,3⟩ 的任何 r 项分解）;
--   · ★ Σ-between : Pieces 3 N r (ra ρ) ⟹ 27 ≤ Σ 秩 ≤ N; ★ laderman-Σrk-between : 27 ≤ Σ rk (raL t) ≤ 31。
--
-- 诚实边界
--   · 不改进任何下界数字。Σ 秩 ≥ 27 对每个首因子秩 ≤ 3 的分解只给出 r ≥ 9（3·r ≥ 27）, 与展平下界 9 相同;
--     对 Laderman 分解得到 27 ≤ Σ 秩 ≤ 31。「19 项分解若 Σ 秩 = 27 则剖面是五种之一」是条件命题（M26）, 本件不提供 Σ 秩 = 27 的分解。
--   · 「秩」是 M33 的「最少片数」; 没有其它等价刻画。
--
-- 复用（先查后写）: splitAt / splitAt-↑ˡ / splitAt-↑ʳ / _↑ˡ_ / _↑ʳ_（Data.Fin）; sumFin-↑（TensorRankPowGF3）;
--   oneIf-yes / oneIf-no（同上）; sumFin-zero'（GF3Slice）; Pieces / rank-budget（TensorRankBudgetGF3, M27）;
--   SumOf（Matrix3SumOfGF3）; RankF（Matrix3RankGF3, M33）; Σℕ / matP / Σ-rank（Matrix3SigmaRankGF3, M34）; dec⊎（M32）。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.Matrix3PiecesOfGF3 where

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
open import Data.Fin using (Fin; splitAt; _↑ˡ_; _↑ʳ_) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (_≟_; splitAt-↑ˡ; splitAt-↑ʳ)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; _⊕_; _⊗_; ⊕-identityˡ; ⊕-identityʳ; ⊗-identityˡ; ⊗-zeroˡ)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin; sumFin-cong)
open import Sovereign.Algebra.LinearAlgebra.GF3Slice using (sumFin-zero')
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; oneIf; Out; mm)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPowGF3 using (oneIf-yes; oneIf-no; sumFin-↑)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.TensorRankBudgetGF3 using (Pieces; rank-budget)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanPiecesGF3 using (ρL; pieces-laderman)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SumOfGF3
open import Sovereign.Algebra.LinearAlgebra.Matrix3RankGF3
open import Sovereign.Algebra.LinearAlgebra.Matrix3Factor23GF3 using (dec⊎)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SigmaRankGF3 using (Σℕ; matP; Σ-rank)

open Pieces using (own; assemble) renaming (ℓ to ℓP; rv to rvP)
open SumOf using (ℓ; rv; isSum)
open RankLE using (ra)

--------------------------------------------------------------------------------
-- §1 小引理
--------------------------------------------------------------------------------

-- fsuc u ≡ fsuc v ⟹ u ≡ v（按构造子分四种情形; 不用 stdlib 的 pred）
fsuc-inj′ : ∀ {d} {u v : Fin d} → fsuc u ≡ fsuc v → u ≡ v
fsuc-inj′ {u = fzero} {v = fzero} refl = refl
fsuc-inj′ {u = fzero} {v = fsuc v} ()
fsuc-inj′ {u = fsuc u} {v = fzero} ()
fsuc-inj′ {u = fsuc u} {v = fsuc v} refl = refl

-- oneIf 对 fsuc 不变
oneIf-fsuc : ∀ {d} (u v : Fin d) → oneIf (fsuc u) (fsuc v) ≡ oneIf u v
oneIf-fsuc u v = go (dec⊎ (u ≟ v))
  where
  go : (u ≡ v) ⊎ (u ≢ v) → oneIf (fsuc u) (fsuc v) ≡ oneIf u v
  go (inj₁ refl) = trans (oneIf-yes (fsuc u) (fsuc u) refl) (sym (oneIf-yes u u refl))
  go (inj₂ ne) = trans (oneIf-no (fsuc u) (fsuc v) (λ e → ne (fsuc-inj′ e))) (sym (oneIf-no u v ne))

-- 项点态相等, Pieces 可以换到另一族项上
Pieces-cong : ∀ {n N r} {a b : Fin r → Pos n → Trit} → (∀ t p → (a t p) ≡ (b t p)) → Pieces n N r a → Pieces n N r b
Pieces-cong h pc =
  record { ℓ = ℓP pc ; rv = rvP pc ; own = own pc ; assemble = λ t i j → trans (sym (h t (i , j))) (assemble pc t i j) }

-- 新的首因子族: 第 0 项是 a₀, 其余是 a
consA : ∀ {r} (a₀ : Pos 3 → Trit) (a : Fin r → Pos 3 → Trit) → Fin (suc r) → Pos 3 → Trit
consA a₀ a fzero = a₀
consA a₀ a (fsuc t) = a t

--------------------------------------------------------------------------------
-- §2 ★ 拼接: 一项的 k 片接在 N 片前面
--------------------------------------------------------------------------------

pieces-cons : ∀ {k N r} {a : Fin r → Pos 3 → Trit} (a₀ : Pos 3 → Trit) (s : SumOf k (λ i j → a₀ (i , j))) (pc : Pieces 3 N r a) →
              Pieces 3 (k + N) (suc r) (consA a₀ a)
pieces-cons {k} {N} {r} {a} a₀ s pc = record { ℓ = ℓ' ; rv = rv' ; own = own' ; assemble = asm }
  where
  -- 按 splitAt k 分流: 低段是这一项（s）的片, 高段是原有的片（pc）
  go-o : (Fin k ⊎ Fin N) → Fin (suc r)
  go-o (inj₁ v) = fzero
  go-o (inj₂ w) = fsuc (own pc w)
  go-ℓ : (Fin k ⊎ Fin N) → Fin 3 → Trit
  go-ℓ (inj₁ v) = ℓ s v
  go-ℓ (inj₂ w) = ℓP pc w
  go-rv : (Fin k ⊎ Fin N) → Fin 3 → Trit
  go-rv (inj₁ v) = rv s v
  go-rv (inj₂ w) = rvP pc w

  own' : Fin (k + N) → Fin (suc r)
  own' u = go-o (splitAt k u)
  ℓ' : Fin (k + N) → Fin 3 → Trit
  ℓ' u = go-ℓ (splitAt k u)
  rv' : Fin (k + N) → Fin 3 → Trit
  rv' u = go-rv (splitAt k u)

  -- 低段上的读法
  own-↑ˡ : ∀ v → own' (v ↑ˡ N) ≡ fzero
  own-↑ˡ v = cong go-o (splitAt-↑ˡ k v N)
  ℓ-↑ˡ : ∀ v → ℓ' (v ↑ˡ N) ≡ ℓ s v
  ℓ-↑ˡ v = cong go-ℓ (splitAt-↑ˡ k v N)
  rv-↑ˡ : ∀ v → rv' (v ↑ˡ N) ≡ rv s v
  rv-↑ˡ v = cong go-rv (splitAt-↑ˡ k v N)
  -- 高段上的读法
  own-↑ʳ : ∀ w → own' (k ↑ʳ w) ≡ fsuc (own pc w)
  own-↑ʳ w = cong go-o (splitAt-↑ʳ k N w)
  ℓ-↑ʳ : ∀ w → ℓ' (k ↑ʳ w) ≡ ℓP pc w
  ℓ-↑ʳ w = cong go-ℓ (splitAt-↑ʳ k N w)
  rv-↑ʳ : ∀ w → rv' (k ↑ʳ w) ≡ rvP pc w
  rv-↑ʳ w = cong go-rv (splitAt-↑ʳ k N w)

  -- 第 0 项: 低段上 oneIf (own' u) fzero = 1, 片就是 s 的片
  part₁ : ∀ i j → sumFin (λ v → (oneIf (own' (v ↑ˡ N)) fzero) ⊗ ((ℓ' (v ↑ˡ N) i) ⊗ (rv' (v ↑ˡ N) j))) ≡
                   sumFin (λ v → ((ℓ s v) i) ⊗ ((rv s v) j))
  part₁ i j = sumFin-cong λ v →
    (trans
      (cong (λ o → (oneIf o fzero) ⊗ ((ℓ' (v ↑ˡ N) i) ⊗ (rv' (v ↑ˡ N) j))) (own-↑ˡ v))
      (trans (cong (λ x → (x ⊗ ((ℓ' (v ↑ˡ N) i) ⊗ (rv' (v ↑ˡ N) j)))) (oneIf-yes {suc r} fzero fzero refl))
        (trans (cong (λ y → (T₁ ⊗ (y ⊗ (rv' (v ↑ˡ N) j))))
            (cong (λ g → (g i)) (ℓ-↑ˡ v)))
          (trans (cong (λ y → (T₁ ⊗ (((ℓ s v) i) ⊗ y)))
              (cong (λ g → (g j)) (rv-↑ˡ v))) (⊗-identityˡ (((ℓ s v) i) ⊗ ((rv s v) j)))))))

  -- 高段上的项全是零: oneIf (fsuc _) fzero = 0
  part₂ : ∀ i j → sumFin (λ w → (oneIf (own' (k ↑ʳ w)) fzero) ⊗ ((ℓ' (k ↑ʳ w) i) ⊗ (rv' (k ↑ʳ w) j))) ≡ T₀
  part₂ i j = sumFin-zero' _ λ w →
    (trans
      (cong (λ o → (oneIf o fzero) ⊗ ((ℓ' (k ↑ʳ w) i) ⊗ (rv' (k ↑ʳ w) j))) (own-↑ʳ w))
      (trans (cong (λ x → (x ⊗ ((ℓ' (k ↑ʳ w) i) ⊗ (rv' (k ↑ʳ w) j)))) (oneIf-no (fsuc (own pc w)) fzero (λ ()))) (⊗-zeroˡ ((ℓ' (k ↑ʳ w) i) ⊗ (rv' (k ↑ʳ w) j)))))

  -- 低段上的项全是零: oneIf fzero (fsuc t′) = 0
  part₃ : ∀ t′ i j → sumFin (λ v → (oneIf (own' (v ↑ˡ N)) (fsuc t′)) ⊗ ((ℓ' (v ↑ˡ N) i) ⊗ (rv' (v ↑ˡ N) j))) ≡ T₀
  part₃ t′ i j = sumFin-zero' _ λ v →
    (trans
      (cong (λ o → (oneIf o (fsuc t′)) ⊗ ((ℓ' (v ↑ˡ N) i) ⊗ (rv' (v ↑ˡ N) j))) (own-↑ˡ v))
      (trans (cong (λ x → (x ⊗ ((ℓ' (v ↑ˡ N) i) ⊗ (rv' (v ↑ˡ N) j)))) (oneIf-no fzero (fsuc t′) (λ ()))) (⊗-zeroˡ ((ℓ' (v ↑ˡ N) i) ⊗ (rv' (v ↑ˡ N) j)))))

  -- 高段上就是原有的片
  part₄ : ∀ t′ i j → sumFin (λ w → (oneIf (own' (k ↑ʳ w)) (fsuc t′)) ⊗ ((ℓ' (k ↑ʳ w) i) ⊗ (rv' (k ↑ʳ w) j))) ≡
                   sumFin (λ w → (oneIf (own pc w) t′) ⊗ ((ℓP pc w i) ⊗ (rvP pc w j)))
  part₄ t′ i j = sumFin-cong λ w →
    (trans
      (cong (λ o → (oneIf o (fsuc t′)) ⊗ ((ℓ' (k ↑ʳ w) i) ⊗ (rv' (k ↑ʳ w) j))) (own-↑ʳ w))
      (trans (cong (λ x → (x ⊗ ((ℓ' (k ↑ʳ w) i) ⊗ (rv' (k ↑ʳ w) j)))) (oneIf-fsuc (own pc w) t′))
        (trans (cong (λ y → ((oneIf (own pc w) t′) ⊗ (y ⊗ (rv' (k ↑ʳ w) j))))
            (cong (λ g → (g i)) (ℓ-↑ʳ w)))
          (cong (λ y → ((oneIf (own pc w) t′) ⊗ (((ℓP pc w) i) ⊗ y)))
            (cong (λ g → (g j)) (rv-↑ʳ w))))))

  -- 拼装等式: 用 sumFin-↑ 把和拆成低段 ⊕ 高段, 低段、高段各由上面的四段给出
  asm : ∀ t i j → (consA a₀ a t) (i , j) ≡ sumFin (λ u → (oneIf (own' u) t) ⊗ ((ℓ' u i) ⊗ (rv' u j)))
  -- 第 0 项: sumFin G ≡ S₁ ⊕ T₀ ≡ S₁ ≡ Σ (s 的片) ≡ a₀ (i, j), 再取 sym
  asm fzero i j = sym
    (trans (sumFin-↑ k N (λ u → (oneIf (own' u) fzero) ⊗ ((ℓ' u i) ⊗ (rv' u j))))
      (trans (cong (λ y → (sumFin (λ v → (oneIf (own' (v ↑ˡ N)) fzero) ⊗ ((ℓ' (v ↑ˡ N) i) ⊗ (rv' (v ↑ˡ N) j)))) ⊕ y) (part₂ i j))
        (trans (⊕-identityʳ (sumFin (λ v → (oneIf (own' (v ↑ˡ N)) fzero) ⊗ ((ℓ' (v ↑ˡ N) i) ⊗ (rv' (v ↑ˡ N) j)))))
          (trans (part₁ i j)
            (sym (isSum s i j))))))
  -- 其余的项: sumFin G′ ≡ T₀ ⊕ (原有的片之和) ≡ T₀ ⊕ a t′ (i, j) ≡ a t′ (i, j), 再取 sym
  asm (fsuc t′) i j = sym
    (trans (sumFin-↑ k N (λ u → (oneIf (own' u) (fsuc t′)) ⊗ ((ℓ' u i) ⊗ (rv' u j))))
      (trans (cong₂ (λ p q → (p ⊕ q)) (part₃ t′ i j) (part₄ t′ i j))
        (trans (cong (λ y → (T₀ ⊕ y))
            (sym (assemble pc t′ i j))) (⊕-identityˡ (a t′ (i , j))))))

--------------------------------------------------------------------------------
-- §3 ★ 对项数归纳: 拼成 Σℕ k 片的 Pieces
--------------------------------------------------------------------------------

piecesOf : ∀ {r} (k : Fin r → ℕ) (a : Fin r → Pos 3 → Trit) → (∀ t → SumOf (k t) (matP a t)) → Pieces 3 (Σℕ k) r a
piecesOf {zero} k a s = record { ℓ = (λ ()) ; rv = (λ ()) ; own = (λ ()) ; assemble = (λ ()) }
piecesOf {suc r} k a s =
  Pieces-cong shape
    (pieces-cons (a fzero) (s fzero) (piecesOf (λ t → k (fsuc t)) (λ t → a (fsuc t)) (λ t → s (fsuc t))))
  where
  shape : ∀ t p → (consA (a fzero) (λ t → a (fsuc t)) t p) ≡ (a t p)
  shape fzero p = refl
  shape (fsuc t) p = refl

--------------------------------------------------------------------------------
-- §4 ★★★ 真实分解的 Σ 秩 ≥ n³
--------------------------------------------------------------------------------

Σ-rank-budget : ∀ {r} (ρ : RankLE (Pos 3) (Pos 3) (Out 3) (mm 3) r) →
                27 ≤ Σℕ (λ t → rk (rankF (matP (ra ρ) t)))
Σ-rank-budget {r} ρ =
  rank-budget 3 r (Σℕ (λ t → rk (rankF (matP (ra ρ) t)))) ρ
    (piecesOf (λ t → rk (rankF (matP (ra ρ) t))) (ra ρ) (λ t → upper (rankF (matP (ra ρ) t))))

-- 对任何片数为 N 的拼法: 27 ≤ Σ 秩 ≤ N
Σ-between : ∀ N {r} (ρ : RankLE (Pos 3) (Pos 3) (Out 3) (mm 3) r) (pc : Pieces 3 N r (ra ρ)) →
            (27 ≤ Σℕ (λ t → rk (rankF (matP (ra ρ) t)))) × (Σℕ (λ t → rk (rankF (matP (ra ρ) t))) ≤ N)
Σ-between N ρ pc = Σ-rank-budget ρ , Σ-rank N (ra ρ) pc

-- ★ Laderman 分解: 27 ≤ Σ 秩 ≤ 31
laderman-Σrk-between :
  (27 ≤ Σℕ (λ t → rk (rankF (matP (ra ρL) t)))) × (Σℕ (λ t → rk (rankF (matP (ra ρL) t))) ≤ 31)
laderman-Σrk-between = Σ-between 31 ρL pieces-laderman
