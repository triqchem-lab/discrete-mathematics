{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3
-- M54: 搬运引理 —— 沿第二、三变元的线性变换把分解推出去, 外加把叶子的基读成规范平面的基（2026-11-29 登记; 立项书 F-T8b）。
--
-- 数学背景
--   ⟨3,3,3⟩ 是 (A, B, C) ↦ tr(A·B·C)。它在对称群 A ↦ L·A^(ᵀ)·R（L, R ∈ GL₃）下不变, 所以限制到
--   W = {L·N^(ᵀ)·R : N ∈ V′} 上的张量与限制到 V′ 上的张量同秩: 两个线性变换分别落在第二、第三变元上。
--   读法（M36 的 mm-δ）: SL M (a, b) (k′, k) = [b = k]·M(k′, a) = tr(M·E_ab·E_kk′)。
--   第二因子的点 (a, b) 读作 E_ab, 第三因子的点 (k′, k) 读作 E_kk′（行 = 第二个分量）。于是有三条与坐标无关的恒等式（§4）:
--   · 右复合落在第二变元: SL (M·R) y z = Σ_i αR R y i ⊗ SL M (unpos₉ i) z（αR R 是 y ↦ R·y 的矩阵）;
--   · 左复合落在第三变元: SL (X·M) y z = Σ_j βT X z j ⊗ SL M y (unpos₉ j)（βT X 是 v ↦ Ê_v·X 的矩阵）;
--   · 转置对换两个变元: SL (Mᵀ) y z = SL M z y。
--   由此得到两条搬运定理（§5）。实例只需给出闭项矩阵等式 B′_k = Li·C_k·Ri（逐项, 内核归约核对;
--   这同时核对了 Li、Ri 确是逆）:
--   · transport-mat（无转置, C_k = L·B′_k·R）; · transport-matᵀ（有转置, C_k = (L·B′_k·R)ᵀ, 源张量的两个变元对换着用）。
--   证书给每片叶子存了一个见证 (q_l, q_t, s_r), 满足叶子子空间 W = {(q_lᵀ·N·s_r⁻ᵀ)^(ᵀ) : N ∈ V′}
--   （V′ 是目标轨道的规范子空间; 由核对器的 canonical_from_witness_fq 推出, 数值上对 d = 3 的 18,068 片叶子逐片成立）。
--   于是规范平面 V′ 上已证的界（M41 / M51 / M53）可以搬到任何与它同轨道的叶子上（§6 leaf-coef 把叶子的基接上）。
--   §2–§3 是更一般的形状: 任意两个 9×9 的 Trit 表 α、β + 逐点等式（闭项）⟹ 分解的搬运; 两条定理都经它证出。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   · §1 pos₉ / unpos₉（Pos 3 ↔ Fin 9）、unpos-combine、αR / βT（两张矩阵的表）、rank-coef-gen（任意张量: 基指标形式 → 系数形式）;
--   · §2 pull₂ / pull₃（沿一个函数换指标）、★ push₂ / push₃（沿线性变换把分解推出去; 不需要逆）、swap-yz;
--   · §3 ★★ transport: S 的分解 + 逐点等式 ⟹ TB B′ 的分解; to-basis（系数形式 → 基指标形式）;
--   · §4 矩阵乘 mm₃ 与转置 tr₃; ★ SL-·ʳ / SL-·ˡ / SL-ᵀ（三条恒等式）、·-ᵀ（乘积转置的换位）;
--   · §5 ★★ transport-mat / transport-matᵀ: 闭项矩阵等式 B′_k = Li·C_k·Ri ⟹ C 上的分解给出 TB B′ 的分解;
--   · §6 ★ leaf-coef: 叶子的基 A 在 V 的基上读出来是 C（∀ k i j → Σ_l A k l ⊗ B l i j ≡ C k i j）
--     ⟹ 叶子张量的分解给出 TB C 的分解;
--   · §7 ★ restrict-basis: 反方向 —— V 上的分解限制到 A 给出的子空间（基指标形式）; degenerate 条目用。
--
-- 诚实边界
--   · 群元素 (L, R, 转置) 怎么找不在本件: 证书的见证给出, 实例里只做闭项核对（不搜索、不证明 W = {L·N·R}）。
--   · 不改进任何数字。
--   · 历史教训（2026-11-29, 第一版）: 把第三因子的点按 E_k′k 读, β 用了「左乘」的矩阵。逐片存数据时闭项由内核核对,
--     所以错误进不了内核; 但试点轨道 27 的见证恰好全是 q_l = I, 内核与数值都查不出来。全量数值核对（14,806 片平面叶子）
--     否掉了它: 旧公式只在 8,185 片上成立, 且全部是无转置的叶子。教训: 试点要挑有区分力的实例。
--
-- 复用（先查后写）: RankLE·rank-pull·rank-swap·rank-rot(TensorRankIndexGF3, M22) /
--   rank-cong·sumFin-scale·sumFin-swap-lin(TensorRankAlgebraGF3, M23) / sumFin-⊗ʳ(TensorRankPowGF3, M16) /
--   TB-ix·rank-coef·rank-ix(TensorRankLeafGF3, M45) / SL·SL-cong(Matrix3HyperplaneGF3, M36) / TB·par(Matrix3SubspaceGF3, M38) /
--   Mat₃(Matrix3DetGF3) / δc·sumFin-δ(GF3Dim) / sumFin·sumFin-cong(GF3LaplacianN) / TritSolver(RingTheory/TritStdlibRing) /
--   combine·remQuot·remQuot-combine(Data.Fin / Data.Fin.Properties) / sumFin-combine(TensorRankPowGF3, M16) /
--   δc-sym(TensorRankFlattenGF3) / ⊗-comm(Base.Trit) / Pos·Out(TensorRankGF3)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 where

open import Data.Nat using (ℕ; _≤_)
open import Data.Fin using (Fin; combine; remQuot) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; cong₂)

open import Sovereign.Base.Trit using (Trit; _⊗_; ⊗-comm)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver)
open TritSolver using (_:=_; _:+_; _:*_; :-_) renaming (con to conₜ)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin; sumFin-cong)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc; sumFin-δ)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE; rank-pull; rank-swap; rank-rot)
open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (rank-cong; sumFin-scale; sumFin-swap-lin)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPowGF3 using (sumFin-⊗ʳ; sumFin-combine)
open import Sovereign.Algebra.LinearAlgebra.TensorRankFlattenGF3 using (δc-sym)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (SL; SL-cong; SL-eval)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (par; TB)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3 using (ix; TB-ix; rank-coef; rank-ix)
open RankLE using (ra; rb; rc; rank-eq)

--------------------------------------------------------------------------------
-- §1 指标与矩阵
--------------------------------------------------------------------------------

-- Y = Z = Pos 3 的 9 个点与 Fin 9 互换
pos₉ : Pos 3 → Fin 9
pos₉ (a , b) = combine a b

unpos₉ : Fin 9 → Pos 3
unpos₉ i = remQuot {3} 3 i

-- 右乘的矩阵: y = (a, b) ↦ R·y, (R·y)ᵢⱼ = Rᵢₐ·[j = b]; 第一指标是 y, 第二指标是像的基元素
αR : Mat₃ → Fin 9 → Fin 9 → Trit
αR R i i′ = (R (proj₁ (unpos₉ i′)) (proj₁ (unpos₉ i))) ⊗ (δc (proj₂ (unpos₉ i′)) (proj₂ (unpos₉ i)))

-- 第三因子的点 û = (k′, k) 读作 E_kk′。右乘: û ↦ E_kk′·L = Σ_c L_k′c·E_kc, 即 (k′, k) ↦ (c, k), 第二个分量保持
βT : Mat₃ → Fin 9 → Fin 9 → Trit
βT L j j′ = (δc (proj₂ (unpos₉ j)) (proj₂ (unpos₉ j′))) ⊗ (L (proj₁ (unpos₉ j)) (proj₁ (unpos₉ j′)))

-- unpos₉ 是 pos₉ 的左逆、右逆（stdlib）
unpos₉-combine : ∀ p q → (unpos₉ (combine p q)) ≡ (p , q)
unpos₉-combine p q = remQuot-combine p q

-- 任意张量: 基指标形式 → 系数形式（M45 的 rank-coef 抽掉对张量形状的依赖）
rank-coef-gen : ∀ {e Y Z r} (T : Fin e → Y → Z → Trit) → RankLE (Fin e) Y Z T r →
  RankLE (Fin e → Trit) Y Z (λ c y z → sumFin (λ k → (c k) ⊗ (T k y z))) r
rank-coef-gen T ρ = record { ra = λ i c → sumFin (λ k → (c k) ⊗ (ra ρ i k)) ; rb = rb ρ ; rc = rc ρ ; rank-eq = prf }
  where
  prf : ∀ c y z → sumFin (λ i → (sumFin (λ k → (c k) ⊗ (ra ρ i k))) ⊗ ((rb ρ i y) ⊗ (rc ρ i z))) ≡ sumFin (λ k → (c k) ⊗ (T k y z))
  prf c y z =
    trans (sym (sumFin-swap-lin _ _ (λ k → c k) (λ i k → ra ρ i k) (λ i → (rb ρ i y) ⊗ (rc ρ i z))))
          (sumFin-cong (λ k → cong (λ q → (c k) ⊗ q) (rank-eq ρ k y z)))

-- 系数形式 → 基指标形式（M45 的 rank-ix 抽掉对张量形状的依赖）
to-basis : ∀ {e r} (C : Fin e → Mat₃) → RankLE (Fin e → Trit) (Pos 3) (Out 3) (TB C) r →
  RankLE (Fin e) (Pos 3) (Out 3) (λ k y z → SL (C k) y z) r
to-basis {e} {r} C ρ =
  rank-cong (λ k y z → trans (TB-ix C (δc k) y z) (sumFin-δ (λ l → SL (C l) y z) k)) (rank-pull (Fin e) (TB C) (δc) ρ)

--------------------------------------------------------------------------------
-- §2 换指标与推进
--------------------------------------------------------------------------------

-- 第二变元沿 g 换指标
pull₂ : (Y′ : Set) → ∀ {X Y Z r} (T : X → Y → Z → Trit) (g : Y′ → Y) →
  RankLE X Y Z T r → RankLE X Y′ Z (λ x y′ z → T x (g y′) z) r
pull₂ Y′ T g ρ = rank-swap (λ y′ x z → T x (g y′) z) (rank-pull Y′ (λ y x z → T x y z) g (rank-swap T ρ))

-- 第三变元沿 g 换指标
pull₃ : (Z′ : Set) → ∀ {X Y Z r} (T : X → Y → Z → Trit) (g : Z′ → Z) →
  RankLE X Y Z T r → RankLE X Y Z′ (λ x y z′ → T x y (g z′)) r
pull₃ Z′ T g ρ =
  rank-rot (λ z′ x y → T x y (g z′)) (rank-pull Z′ (λ z x y → T x y z) g (rank-rot (λ y z x → T x y z) (rank-rot T ρ)))

-- ★ 第二变元沿线性变换推出去: TW x w z = Σ_k A k w ⊗ TK x k z。不需要 A 可逆。
push₂ : ∀ {X Z k m r} (TK : X → Fin m → Z → Trit) (A : Fin m → Fin k → Trit) (TW : X → Fin k → Z → Trit) →
  (∀ x w z → TW x w z ≡ sumFin (λ k → (A k w) ⊗ (TK x k z))) → RankLE X (Fin m) Z TK r → RankLE X (Fin k) Z TW r
push₂ {X} {Z} {k} {m} {r} TK A TW rel ρ = record { ra = ra ρ ; rb = λ i w → sumFin (λ k → (A k w) ⊗ (rb ρ i k)) ; rc = rc ρ ; rank-eq = prf }
  where
  -- 一项: 把两个和分配开, 把标量 A 挪到最外面
  term : ∀ x w z i → ((ra ρ i x) ⊗ ((sumFin (λ k → (A k w) ⊗ (rb ρ i k))) ⊗ (rc ρ i z))) ≡
    sumFin (λ k → (A k w) ⊗ ((ra ρ i x) ⊗ ((rb ρ i k) ⊗ (rc ρ i z))))
  term x w z i =
    trans (cong (λ q → (ra ρ i x) ⊗ q) (sym (sumFin-⊗ʳ (λ k → (A k w) ⊗ (rb ρ i k)) (rc ρ i z))))
          (trans (sym (sumFin-scale (ra ρ i x) (λ k → ((A k w) ⊗ (rb ρ i k)) ⊗ (rc ρ i z))))
                (sumFin-cong (λ k → TritSolver.solve 4 (λ a p q s → (p :* ((a :* q) :* s)) := (a :* (p :* (q :* s)))) refl (A k w) (ra ρ i x) (rb ρ i k) (rc ρ i z))))

  -- 一项重新结合: A ⊗ (ra ⊗ (rb ⊗ rc)) ≡ (A ⊗ (ra ⊗ rb)) ⊗ rc
  reassoc : ∀ x w z i k → ((A k w) ⊗ ((ra ρ i x) ⊗ ((rb ρ i k) ⊗ (rc ρ i z)))) ≡ ((A k w) ⊗ ((ra ρ i x) ⊗ (rb ρ i k))) ⊗ (rc ρ i z)
  reassoc x w z i k = TritSolver.solve 4 (λ a p q s → (a :* (p :* (q :* s))) := ((a :* (p :* q)) :* s)) refl (A k w) (ra ρ i x) (rb ρ i k) (rc ρ i z)

  -- 一项重新结合回去: (ra ⊗ rb) ⊗ rc ≡ ra ⊗ (rb ⊗ rc)
  reassoc′ : ∀ x w z i k → (((ra ρ i x) ⊗ (rb ρ i k)) ⊗ (rc ρ i z)) ≡ ((ra ρ i x) ⊗ ((rb ρ i k) ⊗ (rc ρ i z)))
  reassoc′ x w z i k = TritSolver.solve 3 (λ p q s → ((p :* q) :* s) := (p :* (q :* s))) refl (ra ρ i x) (rb ρ i k) (rc ρ i z)

  prf : ∀ x w z → sumFin (λ i → (ra ρ i x) ⊗ ((sumFin (λ k → (A k w) ⊗ (rb ρ i k))) ⊗ (rc ρ i z))) ≡ TW x w z
  prf x w z =
    trans (sumFin-cong (λ i → term x w z i))
          (trans (sumFin-cong (λ i → sumFin-cong (λ k → reassoc x w z i k)))
                (trans (sumFin-cong (λ i → sumFin-⊗ʳ (λ k → (A k w) ⊗ ((ra ρ i x) ⊗ (rb ρ i k))) (rc ρ i z)))
                      (trans (sym (sumFin-swap-lin m r (λ k → A k w) (λ i k → (ra ρ i x) ⊗ (rb ρ i k)) (λ i → rc ρ i z)))
                            (trans (sumFin-cong (λ k → trans (cong (λ q → (A k w) ⊗ q) (sumFin-cong (λ i → reassoc′ x w z i k)))
                                                      (cong (λ q → (A k w) ⊗ q) (rank-eq ρ x k z))))
                                  (sym (rel x w z))))))

-- ★ 第三变元沿线性变换推出去
push₃ : ∀ {X Y k m r} (TK : X → Y → Fin m → Trit) (B : Fin m → Fin k → Trit) (TW : X → Y → Fin k → Trit) →
  (∀ x y w → TW x y w ≡ sumFin (λ k → (B k w) ⊗ (TK x y k))) → RankLE X Y (Fin m) TK r → RankLE X Y (Fin k) TW r
push₃ TK B TW rel ρ =
  rank-rot (λ w x y → TW x y w) (rank-rot (λ y w x → TW x y w)
    (push₂ (λ y w x → TK x y w) B (λ y w x → TW x y w) (λ y w x → rel x y w) (rank-rot TK ρ)))

-- 第二、三变元对换
swap-yz : ∀ {X Y Z r} (T : X → Y → Z → Trit) → RankLE X Y Z T r → RankLE X Z Y (λ x z y → T x y z) r
swap-yz T ρ = rank-rot (λ y x z → T x y z) (rank-swap T ρ)

--------------------------------------------------------------------------------
-- §3 搬运
--------------------------------------------------------------------------------

-- ★★ S 写在基 B 上, B′ 是另一组基。若逐点 SL (B′ k) y z = Σ_i (α y i) ⊗ Σ_j (β z j) ⊗ S k (unpos₉ i) (unpos₉ j)
--    （α、β 是第二、三变元上线性变换的矩阵）, 则 S 的 r 项分解给出 TB B′ 的 r 项分解。
transport : ∀ {e r} (S : Fin e → Pos 3 → Out 3 → Trit) (α β : Fin 9 → Fin 9 → Trit) (B′ : Fin e → Mat₃) →
  (∀ k y z → (SL (B′ k) y z) ≡ sumFin (λ i → (α (pos₉ y) i) ⊗ sumFin (λ j → (β (pos₉ z) j) ⊗ (S k (unpos₉ i) (unpos₉ j))))) →
  RankLE (Fin e) (Pos 3) (Out 3) S r → RankLE (Fin e → Trit) (Pos 3) (Out 3) (TB B′) r
transport {e} {r} S α β B′ eq ρ =
  rank-coef B′ (rank-cong (λ k y z → sym (eq k y z))
    (pull₂ (Pos 3) (λ k w z → sumFin (λ i → (α w i) ⊗ sumFin (λ j → (β (pos₉ z) j) ⊗ (S k (unpos₉ i) (unpos₉ j))))) pos₉
      (push₂ (λ k i z → sumFin (λ j → (β (pos₉ z) j) ⊗ (S k (unpos₉ i) (unpos₉ j)))) (λ i w → α w i)
             (λ k w z → sumFin (λ i → (α w i) ⊗ sumFin (λ j → (β (pos₉ z) j) ⊗ (S k (unpos₉ i) (unpos₉ j)))))
             (λ k w z → refl)
        (pull₂ (Fin 9) (λ k y z → sumFin (λ j → (β (pos₉ z) j) ⊗ (S k y (unpos₉ j)))) unpos₉
          (pull₃ (Pos 3) (λ k y w → sumFin (λ j → (β w j) ⊗ (S k y (unpos₉ j)))) pos₉
            (push₃ (λ k y j → S k y (unpos₉ j)) (λ j w → β w j) (λ k y w → sumFin (λ j → (β w j) ⊗ (S k y (unpos₉ j)))) (λ k y w → refl)
              (pull₃ (Fin 9) (λ k y z → S k y z) unpos₉ ρ)))))))

--------------------------------------------------------------------------------
-- §4 矩阵乘与三条恒等式
--------------------------------------------------------------------------------

-- 矩阵乘（3×3, GF(3)）
mm₃ : Mat₃ → Mat₃ → Mat₃
mm₃ X Y i j = sumFin (λ k → (X i k) ⊗ (Y k j))

-- 转置
tr₃ : Mat₃ → Mat₃
(tr₃ M) i j = M j i

-- 内层对第二分量求和: δ 把它钉住
pin-⊗ʳ : ∀ (r m : Trit) (b k : Fin 3) →
  sumFin (λ q → ((r ⊗ (δc q b)) ⊗ (m ⊗ (δc q k)))) ≡ (r ⊗ (m ⊗ (δc b k)))
pin-⊗ʳ r m b k =
  trans (sumFin-cong (λ q → TritSolver.solve 4 (λ rr d1 mm d2 → (rr :* d1) :* (mm :* d2) := d1 :* (rr :* (mm :* d2))) refl r (δc q b) m (δc q k)))
        (trans (sumFin-cong (λ q → cong (λ v → v ⊗ (r ⊗ (m ⊗ (δc q k)))) (δc-sym q b)))
              (sumFin-δ (λ q → r ⊗ (m ⊗ (δc q k))) b))

-- 内层对第二分量求和: δ 在最前, 直接钉住
pin-⊗ˡ : ∀ (x m : Trit) (b k : Fin 3) →
  sumFin (λ q → ((δc k q) ⊗ x) ⊗ (m ⊗ (δc b q))) ≡ (x ⊗ (m ⊗ (δc b k)))
pin-⊗ˡ x m b k =
  trans (sumFin-cong (λ q → TritSolver.solve 4 (λ d xx mm d2 → (d :* xx) :* (mm :* d2) := d :* (xx :* (mm :* d2))) refl (δc k q) x m (δc b q)))
        (sumFin-δ (λ q → x ⊗ (m ⊗ (δc b q))) k)

-- Fin 9 上的和经 combine 读成二重和: 逐点的核对
G-eqʳ : ∀ M R (a b k' k : Fin 3) (p q : Fin 3) →
  ((R p a) ⊗ (δc q b)) ⊗ ((M k' p) ⊗ (δc q k)) ≡
  ((αR R (pos₉ (a , b)) (combine p q)) ⊗ (SL M (unpos₉ (combine p q)) (k' , k)))
G-eqʳ M R a b k' k p q = cong₂ (λ u v → u ⊗ v) (sym part₁) (sym part₂)
  where
  part₁ : (αR R (pos₉ (a , b)) (combine p q)) ≡ ((R p a) ⊗ (δc q b))
  part₁ =
    cong₂ (λ u v → u ⊗ v)
      (cong₂ (λ u v → R u v) (cong proj₁ (unpos₉-combine p q)) (cong proj₁ (unpos₉-combine a b)))
      (cong₂ (λ u v → δc u v) (cong proj₂ (unpos₉-combine p q)) (cong proj₂ (unpos₉-combine a b)))
  part₂ : (SL M (unpos₉ (combine p q)) (k' , k)) ≡ ((M k' p) ⊗ (δc q k))
  part₂ =
    trans (SL-eval M (proj₁ (unpos₉ (combine p q))) (proj₂ (unpos₉ (combine p q))) k' k)
          (cong₂ (λ u v → (M k' u) ⊗ (δc v k)) (cong proj₁ (unpos₉-combine p q)) (cong proj₂ (unpos₉-combine p q)))

G-eqˡ : ∀ X M (a b k' k : Fin 3) (p q : Fin 3) →
  ((δc k q) ⊗ (X k' p)) ⊗ ((M p a) ⊗ (δc b q)) ≡
  ((βT X (pos₉ (k' , k)) (combine p q)) ⊗ (SL M (a , b) (unpos₉ (combine p q))))
G-eqˡ X M a b k' k p q = cong₂ (λ u v → u ⊗ v) (sym part₁) (sym part₂)
  where
  part₁ : (βT X (pos₉ (k' , k)) (combine p q)) ≡ ((δc k q) ⊗ (X k' p))
  part₁ =
    cong₂ (λ u v → u ⊗ v)
      (cong₂ (λ u v → δc u v) (cong proj₂ (unpos₉-combine k' k)) (cong proj₂ (unpos₉-combine p q)))
      (cong₂ (λ u v → X u v) (cong proj₁ (unpos₉-combine k' k)) (cong proj₁ (unpos₉-combine p q)))
  part₂ : (SL M (a , b) (unpos₉ (combine p q))) ≡ ((M p a) ⊗ (δc b q))
  part₂ =
    trans (SL-eval M a b (proj₁ (unpos₉ (combine p q))) (proj₂ (unpos₉ (combine p q))))
          (cong₂ (λ u v → (M u a) ⊗ (δc b v)) (cong proj₁ (unpos₉-combine p q)) (cong proj₂ (unpos₉-combine p q)))

-- ★ 右复合落在第二变元: SL (M·R) y z = Σ_i αR R (pos₉ y) i ⊗ SL M (unpos₉ i) z
SL-·ʳ : ∀ M R (y : Pos 3) (z : Out 3) → (SL (mm₃ M R) y z) ≡ sumFin (λ i → (αR R (pos₉ y) i) ⊗ (SL M (unpos₉ i) z))
SL-·ʳ M R (a , b) (k' , k) =
  trans (SL-eval (mm₃ M R) a b k' k)
        (trans (cong (λ v → v ⊗ (δc b k)) (sumFin-cong (λ p → ⊗-comm (M k' p) (R p a))))
              (trans (sym (sumFin-⊗ʳ (λ p → (R p a) ⊗ (M k' p)) (δc b k)))
                    (trans (sumFin-cong (λ p → TritSolver.solve 3 (λ r m d → (r :* m) :* d := r :* (m :* d)) refl (R p a) (M k' p) (δc b k)))
                          (trans (sym (sumFin-cong (λ p → pin-⊗ʳ (R p a) (M k' p) b k))) comb′))))
  where
  -- 右端: 二重和逐点读成 Fin 9 上的和, 再由 combine 合起来
  G : Fin 9 → Trit
  G i = (αR R (pos₉ (a , b)) i) ⊗ (SL M (unpos₉ i) (k' , k))
  comb : sumFin G ≡ sumFin (λ (p : Fin 3) → sumFin (λ (q : Fin 3) → (G (combine p q))))
  comb = sumFin-combine 3 3 G
  comb′ : sumFin (λ p → sumFin (λ q → ((R p a) ⊗ (δc q b)) ⊗ ((M k' p) ⊗ (δc q k)))) ≡
          sumFin (λ i → (αR R (pos₉ (a , b)) i) ⊗ (SL M (unpos₉ i) (k' , k)))
  comb′ = trans (sumFin-cong (λ p → sumFin-cong (λ q → G-eqʳ M R a b k' k p q))) (sym comb)

-- ★ 左复合落在第三变元: SL (X·M) y z = Σ_j βT X (pos₉ z) j ⊗ SL M y (unpos₉ j)
SL-·ˡ : ∀ X M (y : Pos 3) (z : Out 3) → (SL (mm₃ X M) y z) ≡ sumFin (λ j → (βT X (pos₉ z) j) ⊗ (SL M y (unpos₉ j)))
SL-·ˡ X M (a , b) (k' , k) =
  trans (SL-eval (mm₃ X M) a b k' k)
        (trans (sym (sumFin-⊗ʳ (λ p → (X k' p) ⊗ (M p a)) (δc b k)))
              (trans (sumFin-cong (λ p → TritSolver.solve 3 (λ x m d → (x :* m) :* d := x :* (m :* d)) refl (X k' p) (M p a) (δc b k)))
                    (trans (sym (sumFin-cong (λ p → pin-⊗ˡ (X k' p) (M p a) b k))) comb′)))
  where
  G : Fin 9 → Trit
  G j = (βT X (pos₉ (k' , k)) j) ⊗ (SL M (a , b) (unpos₉ j))
  comb : sumFin G ≡ sumFin (λ (p : Fin 3) → sumFin (λ (q : Fin 3) → (G (combine p q))))
  comb = sumFin-combine 3 3 G
  comb′ : sumFin (λ p → sumFin (λ q → ((δc k q) ⊗ (X k' p)) ⊗ ((M p a) ⊗ (δc b q)))) ≡
          sumFin (λ j → (βT X (pos₉ (k' , k)) j) ⊗ (SL M (a , b) (unpos₉ j)))
  comb′ = trans (sumFin-cong (λ p → sumFin-cong (λ q → G-eqˡ X M a b k' k p q))) (sym comb)

-- ★ 转置对换两个变元
SL-ᵀ : ∀ M (y : Pos 3) (z : Out 3) → (SL (tr₃ M) y z) ≡ (SL M z y)
SL-ᵀ M (a , b) (k' , k) =
  trans (SL-eval (tr₃ M) a b k' k) (trans (cong₂ (λ u v → u ⊗ v) refl (δc-sym b k)) (sym (SL-eval M k' k a b)))

-- 乘积转置的换位: X·Yᵀ = (Y·Xᵀ)ᵀ
·-ᵀ : ∀ X Y (i j : Fin 3) → ((mm₃ X (tr₃ Y)) i j) ≡ ((tr₃ (mm₃ Y (tr₃ X))) i j)
·-ᵀ X Y i j = sumFin-cong (λ k → ⊗-comm (X i k) (Y j k))

--------------------------------------------------------------------------------
-- §5 搬运定理
--------------------------------------------------------------------------------

-- ★★ 无转置: 逐项 B′_k = Li·C_k·Ri ⟹ C 上的分解给出 TB B′ 的分解
transport-mat : ∀ {e r} (C : Fin e → Mat₃) (Li Ri : Mat₃) (B′ : Fin e → Mat₃) →
  (∀ k i j → (mm₃ (mm₃ Li (C k)) Ri) i j ≡ (B′ k i j)) →
  RankLE (Fin e) (Pos 3) (Out 3) (λ k y z → SL (C k) y z) r → RankLE (Fin e → Trit) (Pos 3) (Out 3) (TB B′) r
transport-mat C Li Ri B′ hB ρ =
  transport (λ k y z → SL (C k) y z) (αR Ri) (βT Li) B′
    (λ k y z → trans (SL-cong (B′ k) (mm₃ (mm₃ Li (C k)) Ri) y z (λ i j → sym (hB k i j)))
                     (trans (SL-·ʳ (mm₃ Li (C k)) Ri y z)
                            (sumFin-cong (λ i → cong (λ w → (αR Ri (pos₉ y) i) ⊗ w) (SL-·ˡ Li (C k) (unpos₉ i) z)))))
    ρ

-- ★★ 有转置: 逐项 B′_k = Li·(C_k)ᵀ·Ri ⟹ C 上的分解给出 TB B′ 的分解。两个变元是交叉的:
--    SL (B′_k) y z = Σ_i αR Ri y i ⊗ Σ_j αR (Liᵀ) z j ⊗ SL (C_k) (unpos₉ j) (unpos₉ i), 所以源张量取 S k y z = SL (C_k) z y
transport-matᵀ : ∀ {e r} (C : Fin e → Mat₃) (Li Ri : Mat₃) (B′ : Fin e → Mat₃) →
  (∀ k i j → (mm₃ (mm₃ Li (tr₃ (C k))) Ri) i j ≡ (B′ k i j)) →
  RankLE (Fin e) (Pos 3) (Out 3) (λ k y z → SL (C k) y z) r → RankLE (Fin e → Trit) (Pos 3) (Out 3) (TB B′) r
transport-matᵀ {e} {r} C Li Ri B′ hB ρ =
  transport S (αR Ri) (αR (tr₃ Li)) B′
    (λ k y z → trans (SL-cong (B′ k) (mm₃ (mm₃ Li (tr₃ (C k))) Ri) y z (λ i j → sym (hB k i j)))
                     (trans (SL-·ʳ (mm₃ Li (tr₃ (C k))) Ri y z)
                            (sumFin-cong (λ i → cong (λ w → (αR Ri (pos₉ y) i) ⊗ w)
                              (trans (SL-cong (mm₃ Li (tr₃ (C k))) (tr₃ (mm₃ (C k) (tr₃ Li))) (unpos₉ i) z (·-ᵀ Li (C k)))
                                     (trans (SL-ᵀ (mm₃ (C k) (tr₃ Li)) (unpos₉ i) z)
                                            (SL-·ʳ (C k) (tr₃ Li) z (unpos₉ i))))))))
    (swap-yz (λ k y z → SL (C k) y z) ρ)
  where
  S : Fin e → Pos 3 → Out 3 → Trit
  S k y z = SL (C k) z y

--------------------------------------------------------------------------------
-- §6 叶子的基读成规范平面的基
--------------------------------------------------------------------------------

-- ★ 叶子的基 A 在 V 的基 B 上; C 是同一个子空间在原坐标下的基: Σ_l A k l ⊗ B l i j ≡ C k i j。
--   叶子张量 L c y z = Σ_k A c k ⊗ SL (B k) y z 的分解给出 TB C 的分解。
leaf-coef : ∀ {d e r} (B : Fin d → Mat₃) (A : Fin e → Fin d → Trit) (C : Fin e → Mat₃) →
  (∀ k i j → sumFin (λ l → (A k l) ⊗ (B l i j)) ≡ (C k i j)) →
  RankLE (Fin e) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A c k) ⊗ (SL (B k) y z))) r →
  RankLE (Fin e → Trit) (Pos 3) (Out 3) (TB C) r
leaf-coef {d} {e} {r} B A C eqA ρ =
  rank-cong h (rank-coef-gen (λ c y z → sumFin (λ k → (A c k) ⊗ (SL (B k) y z))) ρ)
  where
  -- 一项: Σ_l A k l ⊗ SL (B l) y z ≡ SL (C k) y z
  one : ∀ k y z → sumFin (λ l → (A k l) ⊗ (SL (B l) y z)) ≡ (SL (C k) y z)
  one k y z = trans (sym (TB-ix B (A k) y z)) (SL-cong (par B (A k)) (C k) y z (eqA k))

  h : ∀ c y z → sumFin (λ k → (c k) ⊗ sumFin (λ l → (A k l) ⊗ (SL (B l) y z))) ≡ (TB C c y z)
  h c y z = trans (sumFin-cong (λ k → cong (λ q → (c k) ⊗ q) (one k y z))) (sym (TB-ix C c y z))

-- ★ 反方向: V 上的分解限制到 A 给出的子空间（基指标形式, 基 C k = Σ_l A k l ⊗ B l）。
--   论证: 把第一因子换成 Σ_k c k ⊗ C k, 按 B 展开再交换两个和, 就是以 c 为系数的子空间张量; 最后用 δ 取基向量。
restrict-basis : ∀ {d e r} (B : Fin d → Mat₃) (A : Fin e → Fin d → Trit) (C : Fin e → Mat₃) →
  (∀ k i j → sumFin (λ l → (A k l) ⊗ (B l i j)) ≡ (C k i j)) →
  RankLE (Fin d → Trit) (Pos 3) (Out 3) (TB B) r → RankLE (Fin e) (Pos 3) (Out 3) (λ k y z → SL (C k) y z) r
restrict-basis {d} {e} {r} B A C eqA ρ = rank-ix C (rank-cong h (rank-pull (Fin e → Trit) (TB B) g ρ))
  where
  -- 第一因子的线性替换: c ↦ Σ_k c k ⊗ A k（落在 V 里）
  g : (Fin e → Trit) → (Fin d → Trit)
  g c l = sumFin (λ k → (c k) ⊗ (A k l))
  -- 一项: Σ_l A k l ⊗ SL (B l) y z ≡ SL (C k) y z
  one : ∀ k y z → sumFin (λ l → (A k l) ⊗ (SL (B l) y z)) ≡ (SL (C k) y z)
  one k y z = trans (sym (TB-ix B (A k) y z)) (SL-cong (par B (A k)) (C k) y z (eqA k))
  -- TB B (g c) y z = Σ_l (Σ_k c k ⊗ A k l) ⊗ SL (B l) y z ≡ Σ_k c k ⊗ SL (C k) y z = TB C c y z
  h : ∀ c y z → (TB B (g c) y z) ≡ (TB C c y z)
  h c y z =
    trans (TB-ix B (g c) y z)
          (trans (sym (sumFin-swap-lin e d (λ k → c k) (λ l k → A k l) (λ l → ix B l y z)))
                (trans (sumFin-cong (λ k → cong (λ q → (c k) ⊗ q) (one k y z)))
                      (sym (TB-ix C c y z))))
