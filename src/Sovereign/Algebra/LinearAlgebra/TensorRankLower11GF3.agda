{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLower11GF3
-- M37（F-T6b）: 全空间下界 —— GF(3) 上 ⟨3,3,3⟩ 的秩至少 11（2026-11-28 登记）。
--
-- 数学背景
--   库内 n = 3 的下界此前只有展平的 9（TensorRankFlattenGF3 的 rank-lower）。本件用 M36（直线容量）的同一套鸽笼论证,
--   把第一变元限制到的子空间 U 取成**全空间**:
--     把 ⟨3,3,3⟩ 的首因子读成系数矩阵 ν, 切片张量 FT ν y z = SL ν y z（M36 的 SL; 与 mm 3 同秩: ★ rank-slice 把分解搬过去）。
--     设 FT 有 k = j + 2 项分解。取 Ψ(ν) = 第 2 项起的 j 个系数。若 Ψ(ν) = Ψ(ν'), 差分 FT ν − FT ν' 只剩前两项,
--     是两个秩一项之和; 由 M36 的 ★ SL-not-2（非零系数向量的切片不是两个秩一项之和）得 ν = ν'。
--     所以 Ψ 单射, 3⁹ ≤ 3ʲ, 即 9 ≤ j, k ≥ 11。k = 0、1 时 FT 是至多一项的双线性型, 与非零矩阵的切片矛盾。
--   这是 M36 机制在「子空间 U 上取最大」的一般形式 E(V) = max_{U ⊆ V} (dim U + 3·minrank(U) − 1)
--   [直觉·未验证: 一般形式没有进内核] 取 V = 全空间、U = 全空间的实例: 9 + 3 − 1 = 11。
--   数值上（立项书「F-T7 的前置分析」）: 这个机制在全空间的可达界恰是 11——上界是两条初等维数论证,
--   没有进内核 [直觉·未验证]; 证书界是 17, 两者之间的差要靠带重数的代换。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   · FT、full-zero、full-one（0、1 项分解不存在）;
--   · Ψ、★ Ψ-inj（系数单射）、full-ge9（鸽笼: 9 ≤ j）;
--   · ★★ full-le11 : LowerBound FT 11;
--   · ★★ rank-lower-11（RankLE 的写法）、★★ rank-lower-11₃（RankLE₃ 的写法: ∀ r → RankLE₃ 3 r → 11 ≤ r）;
--   · check-lower-laderman-11（11 ≤ 23）、bläser₃→11（与 Bläser 19 相容: 陈述没有写反）。
--
-- 诚实边界
--   · 11 远不是最优: 工程证书给 17, Bläser 的定理给 19（库内只有陈述层 bläser₃-boundary, 没有居民）。
--   · 与 M36 的关系: 两者是同一个机制在两个子空间上的实例（全空间 / 超平面）, 证明主体同构, 这里是照抄改写的,
--     没有抽成公共引理。
--
-- 复用（先查后写）: SL·★SL-not-2·SL-diff·rank-slice·SL-sumX·at₃·basis-mat·⊕T₂·neg≡T₂⊗(Matrix3HyperplaneGF3, M36) /
--   rank-tail·firstTerm·restTerms·head-tail·LowerBound(TensorRankCapacityGF3, M25) / rank-cong(TensorRankAlgebraGF3) /
--   RankLE·rankLE₃→idx·bläser₃-boundary(TensorRankIndexGF3) / RankLE₃·mm·Pos·Out(TensorRankGF3) / rank-laderman(TensorRankLadermanGF3) /
--   ⊖-zero→≡(Matrix3Factor2GF3, M31) / T₀≢T₁(NumberTheory/DiscreteFibonacci: 库内已有, 不再写) /
--   fromFun·toFun·fromFun-toFun·toFun-fromFun(GF3Count) / fromFun-cong(GF3BasisCount) / 3^-mono-<(GF3RankNullity) /
--   sumFin·sumFin-cong(GF3LaplacianN) / TritSolver。
--   预核对: M36 的 oracle 乙（全部 19683 个矩阵上切片的秩 = 3·rank(A), 非零 A 的切片秩 ≥ 3）。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLower11GF3 where

open import Data.Nat using (ℕ; zero; suc; _^_; _≤_; _<_; s≤s)
open import Data.Nat.Properties using (<⇒≱; ≮⇒≥; ≤-trans; m≤m+n)
open import Data.Fin using (Fin; combine) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (injective⇒≤; combine-surjective)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Function.Definitions using (Injective)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; negate; ⊗-assoc; ⊗-distribʳ-⊕)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver)
open TritSolver using (_:=_; _:+_; _:*_; :-_)
open import Sovereign.Algebra.NumberTheory.DiscreteFibonacci using (T₀≢T₁)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin; sumFin-cong)
open import Sovereign.Algebra.LinearAlgebra.GF3RankNullity using (3^-mono-<)
open import Sovereign.Algebra.LinearAlgebra.GF3Count using (fromFun; toFun; fromFun-toFun; toFun-fromFun)
open import Sovereign.Algebra.LinearAlgebra.GF3BasisCount using (fromFun-cong)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out; mm; RankLE₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE; rankLE₃→idx; bläser₃-boundary)
open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (rank-cong)
open import Sovereign.Algebra.LinearAlgebra.TensorRankCapacityGF3
  using (rank-tail; firstTerm; restTerms; head-tail; LowerBound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanGF3 using (rank-laderman)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3Factor2GF3 using (⊖-zero→≡)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3
  using (SL; SL-not-2; SL-diff; rank-slice; SL-sumX; at₃; basis-mat; ⊕T₂; neg≡T₂⊗)

-- record 字段不随模块按名字导出, 本地打开泛型 record
open RankLE using (ra; rb; rc; rank-eq)

--------------------------------------------------------------------------------
-- §1 全空间上的切片张量; 0、1 项分解不存在
--------------------------------------------------------------------------------

-- 首因子就是系数矩阵本身（M36 的 HT 去掉投影）
FT : Mat₃ → Pos 3 → Out 3 → Trit
FT ν y z = SL ν y z

-- 0 项分解: FT ≡ 0, 切片是两个秩一项之和（权全为零）⟹ 任何矩阵的切片恒零, 基矩阵也不例外, 矛盾
full-zero : ∀ (ρ : RankLE Mat₃ (Pos 3) (Out 3) FT zero) → ⊥
full-zero ρ = T₀≢T₁ (sym (z fzero fzero))
  where
  w₀ : Fin 2 → Trit
  w₀ = λ _ → T₀
  p₀ : Fin 2 → Pos 3 → Trit
  p₀ = λ _ _ → T₁
  q₀ : Fin 2 → Out 3 → Trit
  q₀ = λ _ _ → T₁
  h : ∀ y z → (SL (basis-mat fzero fzero) y z) ≡ sumFin (λ u → ((w₀ u) ⊗ ((p₀ u y) ⊗ (q₀ u z))))
  h y z = sym (rank-eq ρ (basis-mat fzero fzero) y z)
  z : ∀ i j → (basis-mat fzero fzero i j) ≡ T₀
  z = SL-not-2 (basis-mat fzero fzero) w₀ p₀ q₀ h

-- 1 项分解: FT 是一个秩一项, 当然是两个秩一项之和 ⟹ 同样矛盾
full-one : ∀ (ρ : RankLE Mat₃ (Pos 3) (Out 3) FT (suc zero)) → ⊥
full-one ρ = T₀≢T₁ (sym (z fzero fzero))
  where
  w₁ : Fin 2 → Trit
  w₁ fzero = ra ρ fzero (basis-mat fzero fzero)
  w₁ (fsuc u) = T₀
  p₁ : Fin 2 → Pos 3 → Trit
  p₁ fzero = rb ρ fzero
  p₁ (fsuc u) = λ _ → T₁
  q₁ : Fin 2 → Out 3 → Trit
  q₁ fzero = rc ρ fzero
  q₁ (fsuc u) = λ _ → T₁
  h : ∀ y z → (SL (basis-mat fzero fzero) y z) ≡ sumFin (λ u → ((w₁ u) ⊗ ((p₁ u y) ⊗ (q₁ u z))))
  h y z = trans (sym (rank-eq ρ (basis-mat fzero fzero) y z)) refl
  z : ∀ i j → (basis-mat fzero fzero i j) ≡ T₀
  z = SL-not-2 (basis-mat fzero fzero) w₁ p₁ q₁ h

--------------------------------------------------------------------------------
-- §2 Ψ: 第 2 项起的系数（k = j + 2 项分解里, 丢掉前两项）
--------------------------------------------------------------------------------

Ψ : ∀ {j} (ρ : RankLE Mat₃ (Pos 3) (Out 3) FT (suc (suc j))) (ν : Mat₃) → Fin j → Trit
Ψ ρ ν i = ra (rank-tail (rank-tail ρ)) i ν

-- ★ Ψ 单射: 系数相同的两个 ν, 差分只剩被丢掉的前两项（★ SL-not-2）⟹ 差为零
--   （证明主体与 M36 的 Φₕ-inj 相同, 只是去掉了投影与主元坐标）
Ψ-inj : ∀ {j} (ρ : RankLE Mat₃ (Pos 3) (Out 3) FT (suc (suc j))) (ν ν' : Mat₃) →
  (∀ i → (Ψ ρ ν i) ≡ (Ψ ρ ν' i)) → ∀ x → (at₃ ν x) ≡ (at₃ ν' x)
Ψ-inj {j} ρ ν ν' hyp (p , q) = ⊖-zero→≡ (ν p q) (ν' p q) diff
  where
  -- 差分矩阵 ν − ν'
  ν₀ : Mat₃
  ν₀ i j' = (ν i j') ⊕ (T₂ ⊗ (ν' i j'))
  -- 分解在第 0、1 项处连拆两次（M25 的 rank-tail）: 第 0 项、第 1 项、其余 j 项
  ρ₁ : RankLE Mat₃ (Pos 3) (Out 3) (restTerms ρ) (suc j)
  ρ₁ = rank-tail ρ
  ρ₂ : RankLE Mat₃ (Pos 3) (Out 3) (restTerms ρ₁) j
  ρ₂ = rank-tail ρ₁
  t₀ : Mat₃ → Pos 3 → Out 3 → Trit
  t₀ u y z = firstTerm ρ u y z
  t₁ : Mat₃ → Pos 3 → Out 3 → Trit
  t₁ u y z = firstTerm ρ₁ u y z
  S : Mat₃ → Pos 3 → Out 3 → Trit
  S u y z = restTerms ρ₁ u y z
  split : ∀ u y z → (FT u y z) ≡ ((t₀ u y z) ⊕ ((t₁ u y z) ⊕ (S u y z)))
  split u y z = trans (head-tail ρ u y z) (cong (λ v → (t₀ u y z) ⊕ v) (head-tail ρ₁ u y z))
  -- 其余 j 项的读法: 第 i 个系数就是原分解的第 i+2 个首因子
  t₀-Read : ∀ u y z → (t₀ u y z) ≡ ((ra ρ fzero u) ⊗ ((rb ρ fzero y) ⊗ (rc ρ fzero z)))
  t₀-Read u y z = refl
  t₁-Read : ∀ u y z → (t₁ u y z) ≡ ((ra ρ (fsuc fzero) u) ⊗ ((rb ρ (fsuc fzero) y) ⊗ (rc ρ (fsuc fzero) z)))
  t₁-Read u y z = refl
  S-Read : ∀ u y z → (S u y z) ≡ sumFin (λ i → ((ra ρ₂ i u) ⊗ ((rb ρ₂ i y) ⊗ (rc ρ₂ i z))))
  S-Read u y z = refl
  hi : ∀ i → (ra ρ₂ i ν) ≡ (ra ρ₂ i ν')
  hi i = hyp i
  -- (a) 其余 j 项的差分为零
  S≡ : ∀ y z → (S ν y z) ≡ (S ν' y z)
  S≡ y z = trans (S-Read ν y z) (trans (sumFin-cong (λ i → cong (λ c → c ⊗ ((rb ρ₂ i y) ⊗ (rc ρ₂ i z))) (hi i))) (sym (S-Read ν' y z)))
  Sa : ∀ y z → ((S ν y z) ⊕ (T₂ ⊗ (S ν' y z))) ≡ T₀
  Sa y z = trans (cong (λ v → (S ν y z) ⊕ (T₂ ⊗ v)) (sym (S≡ y z))) (⊕T₂ (S ν y z))
  -- 两项的权: a ⊕ 2·a′, 左右向量不变
  ww : Fin 2 → Trit
  ww fzero = (ra ρ fzero ν) ⊕ (T₂ ⊗ (ra ρ fzero ν'))
  ww (fsuc fzero) = (ra ρ (fsuc fzero) ν) ⊕ (T₂ ⊗ (ra ρ (fsuc fzero) ν'))
  pp : Fin 2 → Pos 3 → Trit
  pp fzero = rb ρ fzero
  pp (fsuc fzero) = rb ρ (fsuc fzero)
  qq : Fin 2 → Out 3 → Trit
  qq fzero = rc ρ fzero
  qq (fsuc fzero) = rc ρ (fsuc fzero)
  -- (b) 被丢掉的一项, 差分是一个秩一项
  Db₀ : ∀ (a b : Trit) (c : Pos 3 → Trit) (d : Out 3 → Trit) y z →
    ((a ⊗ ((c y) ⊗ (d z))) ⊕ (T₂ ⊗ (b ⊗ ((c y) ⊗ (d z))))) ≡ ((a ⊕ (T₂ ⊗ b)) ⊗ ((c y) ⊗ (d z)))
  Db₀ a b c d y z =
    sym (trans (⊗-distribʳ-⊕ a (T₂ ⊗ b) ((c y) ⊗ (d z)))
              (cong (λ v → (a ⊗ ((c y) ⊗ (d z))) ⊕ v) (⊗-assoc T₂ b ((c y) ⊗ (d z)))))
  -- (c) 合起来: FT ν − FT ν' = (t₀ ν − t₀ ν') ⊕ ((t₁ ν − t₁ ν') ⊕ T₀), 是两个秩一项之和
  two : ∀ y z → ((FT ν y z) ⊕ (T₂ ⊗ (FT ν' y z))) ≡
                  sumFin (λ u → ((ww u) ⊗ ((pp u y) ⊗ (qq u z))))
  two y z =
    trans (cong (λ v → v ⊕ (T₂ ⊗ (FT ν' y z))) (split ν y z))
    (trans (cong (λ v → ((t₀ ν y z) ⊕ ((t₁ ν y z) ⊕ (S ν y z))) ⊕ (T₂ ⊗ v)) (split ν' y z))
    (trans (TritSolver.solve 7 (λ a b c a' b' c' t → (a :+ (b :+ c)) :+ (t :* (a' :+ (b' :+ c')))
                                                  := (a :+ (t :* a')) :+ ((b :+ (t :* b')) :+ (c :+ (t :* c'))))
                              refl (t₀ ν y z) (t₁ ν y z) (S ν y z) (t₀ ν' y z) (t₁ ν' y z) (S ν' y z) T₂)
    (trans (cong (λ v → ((t₀ ν y z) ⊕ (T₂ ⊗ (t₀ ν' y z))) ⊕ (((t₁ ν y z) ⊕ (T₂ ⊗ (t₁ ν' y z))) ⊕ v)) (Sa y z))
           (trans (cong (λ v → v ⊕ (((t₁ ν y z) ⊕ (T₂ ⊗ (t₁ ν' y z))) ⊕ T₀)) (Db₀ (ra ρ fzero ν) (ra ρ fzero ν') (rb ρ fzero) (rc ρ fzero) y z))
                  (trans (cong (λ v → ((ww fzero) ⊗ ((pp fzero y) ⊗ (qq fzero z))) ⊕ (v ⊕ T₀))
                                (Db₀ (ra ρ (fsuc fzero) ν) (ra ρ (fsuc fzero) ν') (rb ρ (fsuc fzero)) (rc ρ (fsuc fzero)) y z))
                         refl)))))
  -- 合起来: 差分是两个秩一项之和, 又等于 SL ν₀; 由 ★ SL-not-2 差为零
  h2 : ∀ y z → (SL ν₀ y z) ≡ sumFin (λ u → ((ww u) ⊗ ((pp u y) ⊗ (qq u z))))
  h2 y z = trans (SL-diff ν ν' y z) (two y z)
  zall : ∀ i j' → (ν₀ i j') ≡ T₀
  zall = SL-not-2 ν₀ ww pp qq h2
  diff : ((ν p q) ⊕ negate (ν' p q)) ≡ T₀
  diff = trans (cong (λ s → (ν p q) ⊕ s) (neg≡T₂⊗ (ν' p q))) (zall p q)

-- 鸽笼: Ψ 单射 ⟹ 3⁹ ≤ 3ʲ ⟹ 9 ≤ j
full-ge9 : ∀ {j} (ρ : RankLE Mat₃ (Pos 3) (Out 3) FT (suc (suc j))) → 9 ≤ j
full-ge9 {j} ρ = ≮⇒≥ contra
  where
  -- 解码: Fin (3⁹) 上的系数 ↦ 矩阵（位置按 combine 编号）
  dec₉ : Fin (3 ^ 9) → Mat₃
  dec₉ κ p q = toFun 9 κ (combine p q)
  ψ : Fin (3 ^ 9) → Fin (3 ^ j)
  ψ κ = fromFun j (Ψ ρ (dec₉ κ))
  -- 单射: 系数相同 ⟹（Ψ 单射）矩阵逐点相同 ⟹ 编号全同 ⟹ 原下标相同
  ψ-injective : Injective _≡_ _≡_ ψ
  ψ-injective {κ} {κ'} h =
    trans (sym (fromFun-toFun 9 κ))
      (trans (fromFun-cong 9 (toFun 9 κ) (toFun 9 κ') all-eq)
             (fromFun-toFun 9 κ'))
    where
    Ψ-eq : ∀ i → (Ψ ρ (dec₉ κ) i) ≡ (Ψ ρ (dec₉ κ') i)
    Ψ-eq i = trans (sym (toFun-fromFun j (Ψ ρ (dec₉ κ)) i))
                   (trans (cong (λ z → toFun j z i) h)
                          (toFun-fromFun j (Ψ ρ (dec₉ κ')) i))
    dec-eq : ∀ x → (at₃ (dec₉ κ) x) ≡ (at₃ (dec₉ κ') x)
    dec-eq x = Ψ-inj ρ (dec₉ κ) (dec₉ κ') Ψ-eq x
    all-eq : ∀ c → (toFun 9 κ c) ≡ (toFun 9 κ' c)
    all-eq c with combine-surjective {3} {3} c
    ... | i , l , hij = trans (sym (cong (toFun 9 κ) hij)) (trans (dec-eq (i , l)) (cong (toFun 9 κ') hij))
  count : (3 ^ 9) ≤ (3 ^ j)
  count = injective⇒≤ ψ-injective
  contra : j < 9 → ⊥
  contra hlt = <⇒≱ (3^-mono-< hlt) count

--------------------------------------------------------------------------------
-- §3 ★★ 全空间上的切片张量至少 11 项; ⟨3,3,3⟩ 的秩至少 11
--------------------------------------------------------------------------------

-- ★★ FT 的任何分解至少 11 项
--   0、1 项: 与非零矩阵的切片矛盾; 2 项以上: k = j + 2 时 Ψ 单射给出 9 ≤ j
full-le11 : LowerBound FT 11
full-le11 zero ρ = ⊥-elim (full-zero ρ)
full-le11 (suc zero) ρ = ⊥-elim (full-one ρ)
full-le11 (suc (suc j)) ρ = s≤s (s≤s (full-ge9 ρ))

-- ★★ ⟨3,3,3⟩ 的任何 r 项分解满足 11 ≤ r（首因子是位置上的系数向量: 沿恒等映射缩合, 就是 FT）
rank-lower-11 : ∀ r → RankLE (Pos 3) (Pos 3) (Out 3) (mm 3) r → 11 ≤ r
rank-lower-11 r ρ =
  full-le11 r (rank-cong (λ ν y z → SL-sumX ν y z) (rank-slice Mat₃ (mm 3) at₃ ρ))

-- ★★ 同一条, RankLE₃ 的写法（与展平下界 rank-lower 同一口径）
rank-lower-11₃ : ∀ r → RankLE₃ 3 r → 11 ≤ r
rank-lower-11₃ r ρ = rank-lower-11 r (rankLE₃→idx 3 r ρ)

-- 作用在库内真实的 Laderman 23 项分解上
check-lower-laderman-11 : 11 ≤ 23
check-lower-laderman-11 = rank-lower-11₃ 23 rank-laderman

-- 相容性: Bläser 的界蕴含这一条（19 = 11 + 8）。只是说明陈述没有写反, 不是新结果。
bläser₃→11 : bläser₃-boundary → ∀ r → RankLE₃ 3 r → 11 ≤ r
bläser₃→11 B r ρ = ≤-trans (m≤m+n 11 8) (B r ρ)
