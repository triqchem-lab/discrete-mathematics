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
open import Data.Nat.Properties using (≤-refl; <⇒≱; ≮⇒≥; ≰⇒>; ≤-trans; m≤m+n; m∸n+n≡m; +-comm; +-monoˡ-≤; +-monoʳ-≤; +-suc; _≤?_)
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
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE; rank-pull)
open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (rank-cong; sumFin-scale)
open import Sovereign.Algebra.LinearAlgebra.TensorRankFlattenGF3 using (sumX; sumX-swap; sumFin-scale₃; δc-sym; sumFin-swap₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPowGF3 using (sumFin-↑; sumFin-combine)
open import Sovereign.Algebra.LinearAlgebra.TensorRankCapacityGF3 using (yesCnt; yesCnt≤; rank-drops; LowerBound; inSpan)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3Factor2GF3 using (⊖-zero→≡)
open import Sovereign.Algebra.LinearAlgebra.Matrix3RankGF3 using (find₂)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLower11GF3 using (FT)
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

--------------------------------------------------------------------------------
-- §4 ★ 一般子空间的限制引理
--------------------------------------------------------------------------------

-- 一项的差分并成一项: a·(c·d) + 2·(a′·(c·d)) ≡ ((a + 2a′)·c)·d
merge-term : ∀ (a a' : Trit) (c : Pos 3 → Trit) (d : Out 3 → Trit) y z →
  ((a ⊗ ((c y) ⊗ (d z))) ⊕ (T₂ ⊗ (a' ⊗ ((c y) ⊗ (d z))))) ≡ (((a ⊕ (T₂ ⊗ a')) ⊗ (c y)) ⊗ (d z))
merge-term a a' c d y z =

  (trans ((sym ((trans (⊗-distribʳ-⊕ a (T₂ ⊗ a') ((c y) ⊗ (d z)))
            (cong (λ v → (a ⊗ ((c y) ⊗ (d z))) ⊕ v) (⊗-assoc T₂ a' ((c y) ⊗ (d z)))))))) ((sym (⊗-assoc (a ⊕ (T₂ ⊗ a')) (c y) (d z)))))

-- ★ 一般子空间的限制引理: par B 的每个非零取值至少 n + 1 个秩一项 ⟹ 切片族 TB B 至少 (u + 1) + n 项
sub-le : ∀ (u n : ℕ) (B : Fin (suc u) → Mat₃) →
  (∀ c → (∀ i j → (par B c) i j ≡ T₀) → ∀ k → c k ≡ T₀) →
  (∀ c m → m ≤ n → NonZero (par B c) → SliceSum (par B c) m → ⊥) →
  LowerBound (TB B) (suc u + n)
sub-le u n B inj H k ρ = step (k ≤? n)
  where
  -- 项数 ≤ n: 整个分解就是一个至多 n 项的切片, 取 c₀ = δ₀（非零: par B 单射）即与假设矛盾
  c₀ : Fin (suc u) → Trit
  c₀ = δc fzero
  nz₀ : NonZero (par B c₀)
  nz₀ with find₂ (par B c₀)
  ... | inj₁ nz = nz
  ... | inj₂ z = ⊥-elim (T₀≢T₁ (sym (inj c₀ z fzero)))
  decomp-slice : ∀ c → SliceSum (par B c) k
  decomp-slice c = record
    { sb = λ t y → (ra ρ t c) ⊗ (rb ρ t y)
    ; sc = rc ρ
    ; slice-eq = λ y z → trans (sym (rank-eq ρ c y z)) (sumFin-cong (λ t → sym (⊗-assoc (ra ρ t c) (rb ρ t y) (rc ρ t z)))) }
  step : Dec (k ≤ n) → suc u + n ≤ k
  step (yes le) = ⊥-elim (H c₀ k le nz₀ (decomp-slice c₀))
  -- 项数 > n: 丢掉前 n 项, 后面的系数单射, 鸽笼
  step (no nle) = done
    where
    n<k : n < k
    n<k = ≰⇒> nle
    j : ℕ
    j = k ∸ suc n
    e : k ≡ n + suc j
    e = trans (sym (m∸n+n≡m n<k)) (trans (+-suc j n) (trans (cong suc (+-comm j n)) (sym (+-suc n j))))
    ρ′ : RankLE (Fin (suc u) → Trit) (Pos 3) (Out 3) (TB B) (n + suc j)
    ρ′ = subst (λ M → RankLE (Fin (suc u) → Trit) (Pos 3) (Out 3) (TB B) M) e ρ
    -- 前 n 项的记号
    A₀ : (Fin (suc u) → Trit) → Fin n → Trit
    A₀ c t = ra ρ′ (t ↑ˡ suc j) c
    B₀ : Fin n → Pos 3 → Trit
    B₀ t = rb ρ′ (t ↑ˡ suc j)
    C₀ : Fin n → Out 3 → Trit
    C₀ t = rc ρ′ (t ↑ˡ suc j)
    hd : ∀ (c : Fin (suc u) → Trit) (y : Pos 3) (z : Out 3) → Trit
    hd c y z = sumFin (λ t → (A₀ c t) ⊗ ((B₀ t y) ⊗ (C₀ t z)))
    tl : ∀ (c : Fin (suc u) → Trit) (y : Pos 3) (z : Out 3) → Trit
    tl c y z = sumFin (λ i → (ra ρ′ (n ↑ʳ i) c) ⊗ ((rb ρ′ (n ↑ʳ i) y) ⊗ (rc ρ′ (n ↑ʳ i) z)))
    split : ∀ (c : Fin (suc u) → Trit) (y : Pos 3) (z : Out 3) → (TB B c y z) ≡ ((hd c y z) ⊕ (tl c y z))
    split c y z = trans (sym (rank-eq ρ′ c y z)) (sumFin-↑ n (suc j) (λ t → (ra ρ′ t c) ⊗ ((rb ρ′ t y) ⊗ (rc ρ′ t z))))
    -- 后 suc j 项的系数: 单射
    Ψ : (Fin (suc u) → Trit) → Fin (suc j) → Trit
    Ψ c i = ra ρ′ (n ↑ʳ i) c
    -- 差分只剩前 n 项
    sd : ∀ (c c' : Fin (suc u) → Trit) → (∀ i → Ψ c i ≡ Ψ c' i) → SliceSum (par B (λ k → (c k) ⊕ (T₂ ⊗ (c' k)))) n
    sd c c' h = record
      { sb = λ t y → ((A₀ c t) ⊕ (T₂ ⊗ (A₀ c' t))) ⊗ (B₀ t y)
      ; sc = C₀
      ; slice-eq = sd-eq }
      where
      hd-read : ∀ (c'' : Fin (suc u) → Trit) (y : Pos 3) (z : Out 3) → (hd c'' y z) ≡ sumFin (λ t → (((A₀ c'' t) ⊗ (B₀ t y)) ⊗ (C₀ t z)))
      hd-read c'' y z = sumFin-cong (λ t → sym (⊗-assoc (A₀ c'' t) (B₀ t y) (C₀ t z)))
      tl≡ : ∀ (y : Pos 3) (z : Out 3) → (tl c y z) ≡ (tl c' y z)
      tl≡ y z = sumFin-cong (λ i → cong (λ q → q ⊗ ((rb ρ′ (n ↑ʳ i) y) ⊗ (rc ρ′ (n ↑ʳ i) z))) (h i))
      Sa : ∀ (y : Pos 3) (z : Out 3) → ((tl c y z) ⊕ (T₂ ⊗ (tl c' y z))) ≡ T₀
      Sa y z = trans (cong (λ v → (tl c y z) ⊕ (T₂ ⊗ v)) (sym (tl≡ y z))) (⊕T₂ (tl c y z))
      head-part : ∀ (y : Pos 3) (z : Out 3) → ((hd c y z) ⊕ (T₂ ⊗ (hd c' y z))) ≡ sumFin (λ t → ((((A₀ c t) ⊕ (T₂ ⊗ (A₀ c' t))) ⊗ (B₀ t y)) ⊗ (C₀ t z)))
      head-part y z =

        (trans ((cong (λ v → v ⊕ (T₂ ⊗ (hd c' y z))) (hd-read c y z)))
          (trans ((cong (λ v → (sumFin (λ t → (((A₀ c t) ⊗ (B₀ t y)) ⊗ (C₀ t z)))) ⊕ (T₂ ⊗ v)) (hd-read c' y z)))
            (trans ((cong (λ v → (sumFin (λ t → (((A₀ c t) ⊗ (B₀ t y)) ⊗ (C₀ t z)))) ⊕ v) ((sym (sumFin-scale T₂ (λ t → (((A₀ c' t) ⊗ (B₀ t y)) ⊗ (C₀ t z))))))))
              (trans ((sym (sumFin-add (λ t → (((A₀ c t) ⊗ (B₀ t y)) ⊗ (C₀ t z))) (λ t → (T₂ ⊗ (((A₀ c' t) ⊗ (B₀ t y)) ⊗ (C₀ t z))))))) (sumFin-cong (λ t → TritSolver.solve 5 (λ a a' q r t → (((a :* q) :* r) :+ (t :* ((a' :* q) :* r))) := ((((a :+ (t :* a')) :* q) :* r))) refl (A₀ c t) (A₀ c' t) (B₀ t y) (C₀ t z) T₂))))))
      sd-eq : ∀ (y : Pos 3) (z : Out 3) → (SL (par B (λ k → (c k) ⊕ (T₂ ⊗ (c' k)))) y z) ≡ sumFin (λ t → ((((A₀ c t) ⊕ (T₂ ⊗ (A₀ c' t))) ⊗ (B₀ t y)) ⊗ (C₀ t z)))
      sd-eq y z =

        (trans (SL-cong (par B (λ k → (c k) ⊕ (T₂ ⊗ (c' k)))) (λ i j → ((par B c) i j) ⊕ (T₂ ⊗ ((par B c') i j))) y z (λ i j → par-lin B c c' i j))
          (trans (SL-diff (par B c) (par B c') y z)
            (trans ((cong (λ v → v ⊕ (T₂ ⊗ (TB B c' y z))) (split c y z)))
              (trans ((cong (λ v → ((hd c y z) ⊕ (tl c y z)) ⊕ (T₂ ⊗ v)) (split c' y z)))
                (trans (TritSolver.solve 5 (λ a b a' b' t → ((a :+ b) :+ (t :* (a' :+ b'))) := ((a :+ (t :* a')) :+ (b :+ (t :* b')))) refl (hd c y z) (tl c y z) (hd c' y z) (tl c' y z) T₂)
                  (trans ((cong (λ v → ((hd c y z) ⊕ (T₂ ⊗ (hd c' y z))) ⊕ v) (Sa y z)))
                    (trans (⊕-identityʳ ((hd c y z) ⊕ (T₂ ⊗ (hd c' y z)))) (head-part y z))))))))
    -- 后 suc j 项的系数单射
    Ψ-inj : ∀ (c c' : Fin (suc u) → Trit) → (∀ i → Ψ c i ≡ Ψ c' i) → ∀ t → c t ≡ c' t
    Ψ-inj c c' h t = go (find₂ (par B d))
      where
      d : Fin (suc u) → Trit
      d k' = (c k') ⊕ (T₂ ⊗ (c' k'))
      go : NonZero (par B d) ⊎ (∀ i j → (par B d) i j ≡ T₀) → c t ≡ c' t
      go (inj₁ nz) = ⊥-elim (H d n ≤-refl nz (sd c c' h))
      go (inj₂ z) = ⊖-zero→≡ (c t) (c' t) (trans (cong (λ s → (c t) ⊕ s) (neg≡T₂⊗ (c' t))) (inj d z t))
    le : suc u ≤ suc j
    le = lin-dim Ψ Ψ-inj
    -- n + suc u ≤ n + suc j, 换成左加数 suc u, 再把 n + suc j 换成 k
    done : suc u + n ≤ k
    done = subst (λ w → (suc u + n) ≤ w) (sym e) (subst (λ w → w ≤ (n + suc j)) (sym (+-comm (suc u) n)) (+-monoʳ-≤ n le))

-- ★ n = 2 的版本: 只用 M36 的 ★ SL-not-2
sub-le₃ : ∀ (u : ℕ) (B : Fin (suc u) → Mat₃) →
  (∀ c → (∀ i j → (par B c) i j ≡ T₀) → ∀ k → c k ≡ T₀) →
  LowerBound (TB B) (suc u + 2)
sub-le₃ u B inj = sub-le u 2 B inj (λ c m le nz s → nonzero-slice≥3 (par B c) m le nz s)

-- 全空间的参数化: 9 个基矩阵（位置按 combine 编号）
B-full : Fin 9 → Mat₃
B-full κ = basis-mat (proj₁ (remQuot {3} 3 κ)) (proj₂ (remQuot {3} 3 κ))

-- 基矩阵的读法
B-full-read : ∀ (i j : Fin 3) → B-full (combine i j) ≡ basis-mat i j
B-full-read i j = cong (λ p → basis-mat (proj₁ p) (proj₂ p)) (remQuot-combine {3} {3} i j)

-- 参数化把全空间铺满: Σ_{p,q} c (combine p q)·(δ_{p i}·δ_{q j}) ≡ c (combine i j)
par-full : ∀ (c : Fin 9 → Trit) (i j : Fin 3) → (par B-full c) i j ≡ c (combine i j)
par-full c i j =

  (trans (sumFin-combine 3 3 (λ κ → (c κ) ⊗ (B-full κ i j)))
    (trans (sumFin-cong percol) (sumFin-δ (λ p → c (combine p j)) i)))
  where
  -- 一项: c·(δ_{p i}·δ_{q j}) ≡ δ_{i p}·(c·δ_{j q})
  term : ∀ (p q : Fin 3) → ((c (combine p q)) ⊗ ((B-full (combine p q)) i j)) ≡ ((δc i p) ⊗ ((c (combine p q)) ⊗ (δc j q)))
  term p q =

    (trans
      (cong (λ M → (c (combine p q)) ⊗ (M i j)) (B-full-read p q))
      (trans
        (cong (λ v → (c (combine p q)) ⊗ (v ⊗ (δc q j))) (δc-sym p i))
        (trans
          (cong (λ v → (c (combine p q)) ⊗ ((δc i p) ⊗ v)) (δc-sym q j)) (TritSolver.solve 3 (λ a r s → a :* (r :* s) := r :* (a :* s)) refl (c (combine p q)) (δc i p) (δc j q)))))
  -- 对 q 求和: δ_{i p}·Σ_q c (combine p q)·δ_{j q} ≡ δ_{i p}·c (combine p j)
  percol : ∀ (p : Fin 3) → sumFin (λ (q : Fin 3) → ((c (combine p q)) ⊗ ((B-full (combine p q)) i j))) ≡ ((δc i p) ⊗ (c (combine p j)))
  percol p =

    (trans (sumFin-cong (λ q → term p q))
      (trans (sumFin-scale₃ (δc i p) (λ q → c (combine p q)) (λ q → δc j q))
        (cong (λ v → (δc i p) ⊗ v)
          (trans (sumFin-cong (λ q → ⊗-comm (c (combine p q)) (δc j q))) (sumFin-δ (λ q → c (combine p q)) j)))))

par-full-inj : ∀ (c : Fin 9 → Trit) → (∀ (i j : Fin 3) → (par B-full c) i j ≡ T₀) → ∀ (k : Fin 9) → c k ≡ T₀
par-full-inj c z k with combine-surjective k
... | i , j , hij = trans (sym (cong c hij)) (trans (sym (par-full c i j)) (z i j))

-- ★ M37 的 11 经由本件重新得到（同一个鸽笼论证的另一个排版）
full-le11′ : LowerBound FT 11
full-le11′ r ρ = sub-le₃ 8 B-full par-full-inj r (rank-pull (Fin 9 → Trit) FT (par B-full) ρ)

--------------------------------------------------------------------------------
-- §5 ★★ 一般容量不等式
--------------------------------------------------------------------------------

-- 双重和与单重和交换（Fubini）: Σₓ Σᵢ F x i ≡ Σᵢ Σₓ F x i（sumX-swap 配上单位元 T₁）
sumX-fubini : ∀ {k r} (F : Pos k → Fin r → Trit) → sumX (λ x → sumFin (λ i → F x i)) ≡ sumFin (λ i → sumX (λ x → F x i))
sumX-fubini F =

    (trans (sumX-cong step)
      (trans ((sym (sumX-swap F (λ _ → T₁)))) (sumFin-cong (λ i → ⊗-identityʳ (sumX (λ x → F x i))))))
  where
  step : ∀ x → sumFin (λ i → F x i) ≡ sumFin (λ i → ((F x i) ⊗ T₁))
  step x =

    sumFin-cong (λ i → sym (⊗-identityʳ (F x i)))

-- 参数化的读法: at₃ (Σ cₖ Bₖ) x = Σₖ cₖ·(Bₖ 在 x 处)（x 是变元时 at₃ 不归约, 用这条桥接）
par-at₃ : ∀ {u} (B : Fin u → Mat₃) (c : Fin u → Trit) (x : Pos 3) →
  (at₃ (par B c) x) ≡ sumFin (λ k → ((c k) ⊗ (at₃ (B k) x)))
par-at₃ B c (p , q) = refl

-- 线性参数化的像与 W 正交: ⟨Σ cₖ Bₖ, Σ αₛ wₛ⟩ = Σₖ Σₛ cₖ αₛ ⟨Bₖ, wₛ⟩ = 0
par-orth : ∀ {d u} (w : Fin d → Mat₃) (B : Fin (suc u) → Mat₃) → (∀ t k → dot₃ (w t) (B k) ≡ T₀) →
  ∀ (c : Fin (suc u) → Trit) (α : Fin d → Trit) →
  sumX (λ x → ((at₃ (par B c) x) ⊗ (sumFin (λ s → (α s) ⊗ (at₃ (w s) x))))) ≡ T₀
par-orth w B orth c α =

    (trans (sumX-cong (λ x → sym (sumFin-scale₃ (at₃ (par B c) x) α (λ s → (at₃ (w s) x)))))
      (trans (sumX-fubini (λ x s → ((at₃ (par B c) x)) ⊗ ((α s) ⊗ (at₃ (w s) x)))) (sumFin-zero' _ col)))
  where
  -- 提公因子: Σₓ w·(cₖ·b) = cₖ·Σₓ w·b
  fac : ∀ s k → sumX (λ x → ((at₃ (w s) x) ⊗ ((c k) ⊗ (at₃ (B k) x)))) ≡ ((c k) ⊗ sumX (λ x → ((at₃ (w s) x) ⊗ (at₃ (B k) x))))
  fac s k =
    trans (sumX-cong (λ x → TritSolver.solve 3 (λ a b c → (a :* (b :* c)) := (b :* (a :* c))) refl (at₃ (w s) x) (c k) (at₃ (B k) x))) (sumX-scale₃ (c k) (λ x → (at₃ (w s) x)) (λ x → (at₃ (B k) x)))
  -- ⟨Σ cₖ Bₖ, wₛ⟩ = Σₖ cₖ ⟨Bₖ, wₛ⟩ = 0
  inner : ∀ s → sumX (λ x → ((at₃ (par B c) x) ⊗ (at₃ (w s) x))) ≡ T₀
  inner s =

        (trans (sumX-cong (λ x → trans (⊗-comm (at₃ (par B c) x) (at₃ (w s) x))
              (trans
                (cong (λ v → ((at₃ (w s) x) ⊗ v)) (par-at₃ B c x))
                (sym (sumFin-scale₃ (at₃ (w s) x) c (λ k → (at₃ (B k) x)))))))
          (trans (sumX-fubini (λ x k → ((at₃ (w s) x) ⊗ ((c k) ⊗ (at₃ (B k) x)))))
            (trans (sumFin-cong (fac s)) (sumFin-zero' _ (λ k → trans
                  (cong (λ v → (c k) ⊗ v) (orth s k)) (⊗-zeroʳ (c k)))))))
  -- 对 s 求和: Σₛ αₛ ⟨par B c, wₛ⟩ = 0
  col : ∀ s → sumX (λ x → ((at₃ (par B c) x) ⊗ ((α s) ⊗ (at₃ (w s) x)))) ≡ T₀
  col s =

      (trans (sumX-cong (λ x → TritSolver.solve 3 (λ a b c → (a :* (b :* c)) := (b :* (a :* c))) refl (at₃ (par B c) x) (α s) (at₃ (w s) x)))
        (trans (sumX-scale₃ (α s) (λ x → (at₃ (par B c) x)) (λ x → (at₃ (w s) x)))
          (trans
            (cong (λ v → (α s) ⊗ v) (inner s)) (⊗-zeroʳ (α s)))))

-- ★★ 一般容量不等式: #{P-项} + (u + 1 + n) ≤ r
--   W 由 w 张成; par B 的像落在 W^⊥ 里; P-项的首因子落在 W 里（inSpan (λ s → at₃ (w s))）, 在 par B 的像上恒零;
--   丢掉它们, 剩下的分解限制到 par B 上至少 (u + 1) + n 项（★ sub-le）。
cap-sub : ∀ (d u n : ℕ) (w : Fin d → Mat₃) (B : Fin (suc u) → Mat₃) →
  (∀ t k → dot₃ (w t) (B k) ≡ T₀) →
  (∀ c → (∀ i j → (par B c) i j ≡ T₀) → ∀ k → c k ≡ T₀) →
  (∀ c m → m ≤ n → NonZero (par B c) → SliceSum (par B c) m → ⊥) →
  ∀ {r} (P : Fin r → Set) (P? : ∀ t → Dec (P t)) (ρ : RankLE (Pos 3) (Pos 3) (Out 3) (mm 3) r) →
  (∀ t (p : P t) → inSpan (λ s → at₃ (w s)) (ra ρ t)) →
  (yesCnt P?) + (suc u + n) ≤ r
cap-sub d u n w B orth inj H {r} P P? ρ inW =
  -- 右端: N + (r ∸ N) = (r ∸ N) + N = r
  subst (λ v → (yesCnt P?) + (suc u + n) ≤ v)
        (trans (+-comm (yesCnt P?) (r ∸ yesCnt P?)) (m∸n+n≡m (yesCnt≤ P?)))
        (+-monoʳ-≤ (yesCnt P?) (sub-le u n B inj H _ (rank-drops (TB B) P P? ρ′ vanish)))
  where
  ρ′ : RankLE (Fin (suc u) → Trit) (Pos 3) (Out 3) (TB B) r
  ρ′ = rank-cong (λ c y z → SL-sumX (par B c) y z) (rank-slice (Fin (suc u) → Trit) (mm 3) (λ c → at₃ (par B c)) ρ)
  vanish : ∀ t (p : P t) c → (ra ρ′ t c) ≡ T₀
  vanish t p c =
    trans (sumX-cong (λ x → cong (λ v → (at₃ (par B c) x) ⊗ v) (proj₂ (inW t p) x)))
          (par-orth w B orth c (proj₁ (inW t p)))

-- ★★ ρ = 3 的版本（只用 M36 的 ★ SL-not-2）: N(W) + (dim V + 2) ≤ r, 其中 V ⊇ par B 的像
cap₃ : ∀ (d u : ℕ) (w : Fin d → Mat₃) (B : Fin (suc u) → Mat₃) →
  (∀ t k → dot₃ (w t) (B k) ≡ T₀) →
  (∀ c → (∀ i j → (par B c) i j ≡ T₀) → ∀ k → c k ≡ T₀) →
  ∀ {r} (P : Fin r → Set) (P? : ∀ t → Dec (P t)) (ρ : RankLE (Pos 3) (Pos 3) (Out 3) (mm 3) r) →
  (∀ t (p : P t) → inSpan (λ s → at₃ (w s)) (ra ρ t)) →
  (yesCnt P?) + (suc u + 2) ≤ r
cap₃ d u w B orth inj P P? ρ inW =
  cap-sub d u 2 w B orth inj (λ c m le nz s → nonzero-slice≥3 (par B c) m le nz s) P P? ρ inW

-- dim W = 2 的读法: V 是 7 维时 N(平面) + 9 ≤ r
cap₃-plane : ∀ (w : Fin 2 → Mat₃) (B : Fin 7 → Mat₃) →
  (∀ t k → dot₃ (w t) (B k) ≡ T₀) →
  (∀ c → (∀ i j → (par B c) i j ≡ T₀) → ∀ k → c k ≡ T₀) →
  ∀ {r} (P : Fin r → Set) (P? : ∀ t → Dec (P t)) (ρ : RankLE (Pos 3) (Pos 3) (Out 3) (mm 3) r) →
  (∀ t (p : P t) → inSpan (λ s → at₃ (w s)) (ra ρ t)) →
  (yesCnt P?) + 9 ≤ r
cap₃-plane = cap₃ 2 6
