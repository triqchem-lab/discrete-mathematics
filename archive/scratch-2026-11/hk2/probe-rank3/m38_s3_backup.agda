{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3
-- M38（F-T6c）: 一般子空间的限制引理与容量不等式（2026-11-28 登记）。
--
-- 数学背景
--   M36 把 ⟨3,3,3⟩ 的首因子读成矩阵 ν、取切片 SL ν, 对「投影到超平面」证了至少 10 项; M37 对全空间证了至少 11 项。
--   两者的鸽笼论证是一样的, 只差「被限制的子空间怎么参数化」。本件把它参数化:
--     · SliceSum A m: 矩阵 A 的切片至多是 m 个秩一项之和（记录）;
--     · par B c = Σₖ cₖ·Bₖ: 由一族矩阵 B 参数化的线性映射（系数向量 ↦ 矩阵）;
--     · ★ sub-le: 若 par B 的每个非零取值至少需要 n+1 个秩一项, 则张量 (c, y, z) ↦ SL (par B c) y z 至少 (u + 1) + n 项,
--       其中 u + 1 是参数个数。证明: k 项分解里取「后 k − n 项的系数」; 两个系数向量给出相同的系数时,
--       差分只剩前 n 项, 是 n 个秩一项之和, 故差为零矩阵, 由 par B 单射得系数向量相等; 鸽笼给 u + 1 ≤ k − n。
--     · ★★ cap-sub: 对 ⟨3,3,3⟩ 的 r 项分解, 设 W 由 w 张成、par B 的像落在 W^⊥ 里、P 是「首因子落在 W 里」的可判定判据,
--       则 #{P-项} + (u + 1 + n) ≤ r。n = 2（M36 的 ★ SL-not-2）时就是 M25 capacity-bound 的具体化:
--       N(W) + (dim V + 2) ≤ r, 其中 V ⊇ par B 的像。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   · §1 SliceSum、slice-0、slice-pad（补零）、nonzero-slice≥3（★ SL-not-2 的转述）;
--   · §2 lin-dim（单射 (Fin k → Trit) → (Fin m → Trit) ⟹ k ≤ m）;
--   · §3 par、par-lin;
--   · §4 ★ sub-le、sub-le₃（n = 2 的版本）、full-le11′（M37 的 11 经由本件重新得到）;
--   · §5 sumX-fubini（双重和交换）、par-at₃（读法桥接）、par-orth（像与 W 正交）、★★ cap-sub、cap₃、cap₃-plane（dim W = 2: N + 9 ≤ r）。
--
-- 诚实边界
--   · 本件只是骨架: 具体子空间的参数化 B、单射性与「至少 n+1 项」都要调用方给。只用 M36 的构件时（n = 2）,
--     一般容量不等式只给出 N(W) + (dim V + 2) ≤ r: 直线 10（= M36）、余维 2 是 9。
--     （2026-11-28 追记: n = 3·rk − 1 已由 M39 `Matrix3SliceRankGF3` 的 ★★ SL-sum-rank 给出, 可逆矩阵的切片至少 9 项;
--     具体的高最小秩子空间（Matrix3F27GF3）未做。）
--   · 对 W 的维数 ≥ 2, 「首因子落在 W 里」的可判定判据本件不提供（M36 只给了直线的 LineProp）。
--   · full-le11′ 与 M37 的 full-le11 是同一个鸽笼论证的两个排版, 不是独立的证明。
--
-- 复用（先查后写）: SL·SL-not-2·SL-diff·SL-cong·SL-zero·SL-sumX·rank-slice·at₃·dot₃·⊕T₂·neg≡T₂⊗·
--   sumX-cong·sumX-scale₃(Matrix3HyperplaneGF3, M36) / rank-drops·yesCnt·yesCnt≤·LowerBound·inSpan(TensorRankCapacityGF3, M25) /
--   rank-cong·sumFin-scale(TensorRankAlgebraGF3) / sumX·sumX-swap·sumFin-scale₃(TensorRankFlattenGF3) /
--   sumFin-↑·combine·remQuot·remQuot-combine(TensorRankPowGF3) / splitAt·splitAt-↑ˡ·splitAt-↑ʳ(stdlib Data.Fin) /
--   injective⇒≤·combine-surjective(stdlib Data.Fin.Properties) / fromFun·toFun·fromFun-toFun·toFun-fromFun(GF3Count) /
--   fromFun-cong(GF3BasisCount) / 3^-mono-<(GF3RankNullity) / δc·sumFin-δ(GF3Dim) / find₂(Matrix3RankGF3, M33) /
--   ⊖-zero→≡(Matrix3Factor2GF3, M31) / T₀≢T₁(NumberTheory/DiscreteFibonacci) / sumFin·sumFin-cong·sumFin-zero(GF3LaplacianN) /
--   sumFin-zero'(GF3Slice) / TritSolver。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 where

open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _≤_; _<_; _^_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; <⇒≱; ≮⇒≥; ≰⇒>; ≤-trans; m≤m+n; m∸n+n≡m; +-comm; +-monoˡ-≤; +-monoʳ-≤; +-suc; ≤?)
open import Data.Fin using (Fin; splitAt; combine; remQuot; _↑ˡ_; _↑ʳ_) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (injective⇒≤; combine-surjective; splitAt-↑ˡ; splitAt-↑ʳ; remQuot-combine)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Function.Definitions using (Injective)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (Dec; yes; no; ¬_)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; negate; ⊕-identityʳ; ⊕-comm; ⊗-assoc; ⊗-comm;
  ⊗-identityˡ; ⊗-identityʳ; ⊗-zeroˡ; ⊗-zeroʳ; ⊗-distribʳ-⊕)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver)
open TritSolver using (_:=_; _:+_; _:*_; :-_)
open import Sovereign.Algebra.NumberTheory.DiscreteFibonacci using (T₀≢T₁)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin; sumFin-cong; sumFin-zero)
open import Sovereign.Algebra.LinearAlgebra.GF3Slice using (sumFin-zero')
open import Sovereign.Algebra.LinearAlgebra.GF3RankNullity using (sumFin-add; 3^-mono-<)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc; sumFin-δ)
open import Sovereign.Algebra.LinearAlgebra.GF3Count using (fromFun; toFun; fromFun-toFun; toFun-fromFun)
open import Sovereign.Algebra.LinearAlgebra.GF3BasisCount using (fromFun-cong)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out; mm)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (rank-cong; sumFin-scale)
open import Sovereign.Algebra.LinearAlgebra.TensorRankFlattenGF3 using (sumX; sumX-swap; sumFin-scale₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPowGF3 using (sumFin-↑; sumFin-combine)
open import Sovereign.Algebra.LinearAlgebra.TensorRankCapacityGF3 using (yesCnt; yesCnt≤; rank-drops; LowerBound; inSpan)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3Factor2GF3 using (⊖-zero→≡)
open import Sovereign.Algebra.LinearAlgebra.Matrix3RankGF3 using (find₂)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3
  using (SL; SL-not-2; SL-diff; SL-cong; SL-zero; rank-slice; SL-sumX; at₃; basis-mat; dot₃; ⊕T₂; neg≡T₂⊗; sumX-cong; sumX-scale₃)

-- record 字段不随模块按名字导出, 本地打开泛型 record
open RankLE using (ra; rb; rc; rank-eq)

--------------------------------------------------------------------------------
-- §1 「切片至多 m 个秩一项」
--------------------------------------------------------------------------------

-- A 的切片 SL A 是至多 m 个秩一项之和: 权 sb、左右向量
record SliceSum (A : Mat₃) (m : ℕ) : Set where
  field
    sb : Fin m → Pos 3 → Trit
    sc : Fin m → Out 3 → Trit
    slice-eq : ∀ y z → SL A y z ≡ sumFin (λ i → (sb i y) ⊗ (sc i z))

open SliceSum using (sb; sc; slice-eq) public

-- 非零矩阵: 有一个元素不为零（与 M33 的 find₂ 同一形状）
NonZero : Mat₃ → Set
NonZero A = Σ (Fin 3 × Fin 3) (λ (i , j) → A i j ≢ T₀)

-- 零矩阵的切片: 0 项
slice-0 : ∀ {A} → (∀ i j → A i j ≡ T₀) → SliceSum A zero
slice-0 {A} h = record { sb = λ () ; sc = λ () ; slice-eq = eq }
  where
  eq : ∀ y z → SL A y z ≡ T₀
  eq y z = trans (SL-cong A (λ _ _ → T₀) y z h) (SL-zero y z)

-- 补零（下标形状 m + n）: 至多 m 项的切片也是至多 m + n 项（下标经 splitAt 分流, 高段全是零）
slice-pad′ : ∀ {A m} → SliceSum A m → ∀ n → SliceSum A (m + n)
slice-pad′ {A} {m} s n = record { sb = sb′ ; sc = sc′ ; slice-eq = eq }
  where
  pickb : Fin m ⊎ Fin n → Pos 3 → Trit
  pickb (inj₁ j) = sb s j
  pickb (inj₂ _) = λ _ → T₀
  pickc : Fin m ⊎ Fin n → Out 3 → Trit
  pickc (inj₁ j) = sc s j
  pickc (inj₂ _) = λ _ → T₀
  sb′ : Fin (m + n) → Pos 3 → Trit
  sb′ i = pickb (splitAt m i)
  sc′ : Fin (m + n) → Out 3 → Trit
  sc′ i = pickc (splitAt m i)
  -- 低段上就是原来的项
  low : ∀ y z v → ((sb′ (v ↑ˡ n) y) ⊗ (sc′ (v ↑ˡ n) z)) ≡ ((sb s v y) ⊗ (sc s v z))
  low y z v =
    trans (cong (λ p → (p y) ⊗ (sc′ (v ↑ˡ n) z)) (cong pickb (splitAt-↑ˡ m v n)))
          (cong (λ q → ((sb s v) y) ⊗ (q z)) (cong pickc (splitAt-↑ˡ m v n)))
  -- 高段上全是零
  high : ∀ y z → sumFin (λ w → ((sb′ (m ↑ʳ w) y) ⊗ (sc′ (m ↑ʳ w) z))) ≡ T₀
  high y z = sumFin-zero' _ λ w →
    trans (cong (λ p → (p y) ⊗ (sc′ (m ↑ʳ w) z)) (cong pickb (splitAt-↑ʳ m n w)))
          (trans (cong (λ q → T₀ ⊗ (q z)) (cong pickc (splitAt-↑ʳ m n w))) refl)
  eq : ∀ y z → SL A y z ≡ sumFin (λ i → ((sb′ i y) ⊗ (sc′ i z)))
  eq y z =
    trans (slice-eq s y z)
          (sym (trans (sumFin-↑ m n (λ i → ((sb′ i y) ⊗ (sc′ i z))))
                      (trans (cong (λ v → v ⊕ sumFin (λ w → ((sb′ (m ↑ʳ w) y) ⊗ (sc′ (m ↑ʳ w) z))))
                                  (sumFin-cong (low y z)))
                            (trans (cong (λ v → (sumFin (λ v → ((sb s v y) ⊗ (sc s v z)))) ⊕ v) (high y z))
                                  (⊕-identityʳ (sumFin (λ v → ((sb s v y) ⊗ (sc s v z)))))))))

-- 补零: m ≤ m′ 时, 至多 m 项的切片也是至多 m′ 项（先补到 m + (m′ ∸ m), 再按 m′ ≡ m + (m′ ∸ m) 搬过去）
slice-pad : ∀ {A m} → SliceSum A m → ∀ m′ → m ≤ m′ → SliceSum A m′
slice-pad {A} {m} s m′ le =
  subst (SliceSum A) (sym (trans (sym (m∸n+n≡m le)) (+-comm (m′ ∸ m) m))) (slice-pad′ s (m′ ∸ m))

-- SliceSum 换成 M36 的 SL-not-2 要的形状「权 ⊗ (左 ⊗ 右)」（权取 T₁）
slice-eq′ : ∀ {A m} (s : SliceSum A m) → ∀ y z → SL A y z ≡ sumFin (λ u → (T₁ ⊗ ((sb s u y) ⊗ (sc s u z))))
slice-eq′ s y z =
  trans (slice-eq s y z) (sym (sumFin-cong (λ u → ⊗-identityˡ ((sb s u y) ⊗ (sc s u z)))))

-- 由 ★ SL-not-2: 非零矩阵的切片不是至多 2 个秩一项
nonzero-slice≥3 : ∀ A m → m ≤ 2 → NonZero A → SliceSum A m → ⊥
nonzero-slice≥3 A m le (x , a≢0) s =
  a≢0 (SL-not-2 A (λ _ → T₁) (sb s₂) (sc s₂) (slice-eq′ s₂) (proj₁ x) (proj₂ x))
  where
  s₂ : SliceSum A 2
  s₂ = slice-pad s 2 le

--------------------------------------------------------------------------------
-- §2 单射 ⟹ 维数不等（计数）
--------------------------------------------------------------------------------

-- 映射 (Fin k → Trit) → (Fin m → Trit) 逐点单射 ⟹ k ≤ m（编码后是 Fin (3ᵏ) → Fin (3ᵐ) 的单射）
lin-dim : ∀ {k m} (f : (Fin k → Trit) → (Fin m → Trit)) →
  (∀ x x' → (∀ i → (f x) i ≡ (f x') i) → ∀ t → x t ≡ x' t) → k ≤ m
lin-dim {k} {m} f inj = inj′ (injective⇒≤ φ-injective)
  where
  φ : Fin (3 ^ k) → Fin (3 ^ m)
  φ κ = fromFun m (f (toFun k κ))
  φ-injective : Injective _≡_ _≡_ φ
  φ-injective {κ} {κ'} h =
    trans (sym (fromFun-toFun k κ))
      (trans (fromFun-cong k (toFun k κ) (toFun k κ') point)
             (fromFun-toFun k κ'))
    where
    point : ∀ t → (toFun k κ) t ≡ (toFun k κ') t
    point t = inj (toFun k κ) (toFun k κ') step t
      where
      step : ∀ i → (f (toFun k κ)) i ≡ (f (toFun k κ')) i
      step i = trans (sym (toFun-fromFun m (f (toFun k κ)) i))
                     (trans (cong (λ z → (toFun m z) i) h)
                            (toFun-fromFun m (f (toFun k κ')) i))
  inj′ : 3 ^ k ≤ 3 ^ m → k ≤ m
  inj′ le = ≮⇒≥ (λ lt → <⇒≱ (3^-mono-< lt) le)

--------------------------------------------------------------------------------
-- §3 线性参数化
--------------------------------------------------------------------------------

-- 系数向量 ↦ 矩阵: Σₖ cₖ·Bₖ
par : ∀ {u} (B : Fin u → Mat₃) (c : Fin u → Trit) → Mat₃
par B c i j = sumFin (λ k → (c k) ⊗ (B k i j))

-- 线性
par-lin : ∀ {u} (B : Fin u → Mat₃) (c c' : Fin u → Trit) (i j : Fin 3) →
  par B (λ k → (c k) ⊕ (T₂ ⊗ (c' k))) i j ≡ (par B c i j) ⊕ (T₂ ⊗ (par B c' i j))
par-lin B c c' i j =
  trans (sumFin-cong (λ k → trans (⊗-distribʳ-⊕ (c k) (T₂ ⊗ (c' k)) (B k i j))
                                  (cong (λ v → ((c k) ⊗ (B k i j)) ⊕ v) (⊗-assoc T₂ (c' k) (B k i j)))))
        (trans (sumFin-add (λ k → (c k) ⊗ (B k i j)) (λ k → (T₂ ⊗ ((c' k) ⊗ (B k i j)))))
              (cong (λ v → (sumFin (λ k → (c k) ⊗ (B k i j))) ⊕ v) (sumFin-scale T₂ (λ k → (c' k) ⊗ (B k i j)))))

-- 参数化子空间上的切片张量
TB : ∀ {u} (B : Fin u → Mat₃) → (Fin u → Trit) → Pos 3 → Out 3 → Trit
TB B c y z = SL (par B c) y z
