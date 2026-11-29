#!/usr/bin/env python3
# 生成检查件 ~/work/checks/CheckTensorRankTransport.agda（M49 增补 / M54 / M55）。
import sys
OUT = sys.argv[1]
SUB = str.maketrans('0123456789', '₀₁₂₃₄₅₆₇₈₉')
ENTRIES = [(23, 10), (24, 10), (25, 10), (27, 10), (29, 10), (30, 10), (31, 11), (33, 12), (37, 11), (38, 11), (51, 12),
           (64, 12), (67, 12), (71, 12), (73, 12), (79, 13), (100, 13), (101, 13)]      # M55 的 18 条轻条目
O = []
Em = O.append
Em(r'''{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckTensorRankTransport —— M49 增补 / M54 / M55 独立检查件, exit=0 即通过。
--   ① 主签名逐字重述: 三条恒等式与两条搬运定理（M54）、孩子表与单射 mask（M49 增补）、d = 3 的 18 条回溯轻条目的界与树（M55; 第一版 15 条, 漏了轨道 31 / 64 / 67）;
--   ② 内核读数（闭项归约）: 轨道 23 的块 4 上一个点处的左端、修正公式的右端、第一版公式的右端（后两者不同, 第一版在这里不成立）;
--      M41 的 B₅ 的三个位置; 有转置的块的 eqB 与轨道 5 的 eqBc₅ 的签名重述; 孩子表与 emb 在具体数据上的读数;
--   ③ Laderman 23 项分解限制到 18 个子空间上: 10 / 10 / 10 / 10 / 10 / 10 / 11 / 12 / 11 / 11 / 12 / 12 / 12 / 12 / 12 / 13 / 13 / 13 ≤ 23;
--   ④ 对照: 每个子空间上「少一项 ⟹ ⊥」; 单射的 mask 推出 2 ≤ 4。
module CheckTensorRankTransport where

open import Data.Nat using (ℕ; zero; _≤_; _<_; _+_; z≤n; s≤s; suc)
open import Data.Nat.Properties using (≤-refl; <⇒≱)
open import Data.Fin using (Fin; toℕ) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out; mm; RankLE₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE; rankLE₃→idx; rank-pull)
open import Sovereign.Algebra.LinearAlgebra.TensorRankAlgebraGF3 using (rank-cong)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanGF3 using (rank-laderman)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLower11GF3 using (FT)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (at₃; rank-slice; SL-sumX; SL)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (par; TB)
open import Sovereign.Algebra.LinearAlgebra.TensorRankBacktrackGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3TreeGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankForced3GF3 using (B₅)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₄; B₇)

--------------------------------------------------------------------------------
-- ① 主签名逐字重述
--------------------------------------------------------------------------------

-- M54 的三条恒等式
chk-SL-·ʳ : ∀ M R (y : Pos 3) (z : Out 3) → (SL (mm₃ M R) y z) ≡ sumFin (λ i → (αR R (pos₉ y) i) ⊗ (SL M (unpos₉ i) z))
chk-SL-·ʳ M R y z = SL-·ʳ M R y z

chk-SL-·ˡ : ∀ X M (y : Pos 3) (z : Out 3) → (SL (mm₃ X M) y z) ≡ sumFin (λ j → (βT X (pos₉ z) j) ⊗ (SL M y (unpos₉ j)))
chk-SL-·ˡ X M y z = SL-·ˡ X M y z

chk-SL-ᵀ : ∀ M (y : Pos 3) (z : Out 3) → (SL (tr₃ M) y z) ≡ (SL M z y)
chk-SL-ᵀ M y z = SL-ᵀ M y z

-- M54 的两条搬运定理
chk-transport-mat : ∀ {e r} (C : Fin e → Mat₃) (Li Ri : Mat₃) (B′ : Fin e → Mat₃) →
  (∀ k i j → (mm₃ (mm₃ Li (C k)) Ri) i j ≡ (B′ k i j)) →
  RankLE (Fin e) (Pos 3) (Out 3) (λ k y z → SL (C k) y z) r → RankLE (Fin e → Trit) (Pos 3) (Out 3) (TB B′) r
chk-transport-mat {e} {r} C Li Ri B′ hB ρ = transport-mat C Li Ri B′ hB ρ

chk-transport-matᵀ : ∀ {e r} (C : Fin e → Mat₃) (Li Ri : Mat₃) (B′ : Fin e → Mat₃) →
  (∀ k i j → (mm₃ (mm₃ Li (tr₃ (C k))) Ri) i j ≡ (B′ k i j)) →
  RankLE (Fin e) (Pos 3) (Out 3) (λ k y z → SL (C k) y z) r → RankLE (Fin e → Trit) (Pos 3) (Out 3) (TB B′) r
chk-transport-matᵀ {e} {r} C Li Ri B′ hB ρ = transport-matᵀ C Li Ri B′ hB ρ

-- M54 的 leaf-coef
chk-leaf-coef : ∀ {d e r} (B : Fin d → Mat₃) (A : Fin e → Fin d → Trit) (C : Fin e → Mat₃) →
  (∀ k i j → sumFin (λ l → (A k l) ⊗ (B l i j)) ≡ (C k i j)) →
  RankLE (Fin e) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A c k) ⊗ (SL (B k) y z))) r →
  RankLE (Fin e → Trit) (Pos 3) (Out 3) (TB C) r
chk-leaf-coef {d} {e} {r} B A C eqA ρ = leaf-coef B A C eqA ρ

-- M49 增补: 孩子表与只写真实孩子的节点
chk-kids : ∀ n (P : Fin (suc n) → Set) → Set
chk-kids n P = kids n P

chk-kids-tab : ∀ n (P : Fin (suc n) → Set) → kids n P → ∀ q → P q
chk-kids-tab n P k q = kids-tab n P k q

chk-emb : ∀ {N} (m : Fin N) → Fin (suc (toℕ m)) → Fin N
chk-emb m q = emb m q

chk-upto : ∀ {N L d} {ω : Fin N → Fin d → Trit} {Y Z : Set} {T : Fin d → Y → Z → Trit} {j : ℕ} {p : BPath N j} {m : Fin N} →
  (hl : suc (suc j) < L) →
  kids (toℕ m) (λ q → BT N L d ω Y Z T (suc (suc j)) ((p ▷ m) ▷ (emb m q)) (suc (toℕ (emb m q)))) →
  BT N L d ω Y Z T (suc j) (p ▷ m) (suc (toℕ m))
chk-upto {N} {L} {d} {ω} {Y} {Z} {T} {j} {p} {m} hl k = upto hl k

-- M49 增补: 正交性按候选编号查的叶子接口（同一块的叶子共用一张表）
chk-leaf′ : ∀ {N L d} {ω : Fin N → Fin d → Trit} {Y Z : Set} {T : Fin d → Y → Z → Trit} {j : ℕ} {p : BPath N (suc j)} {b : ℕ} {e m : ℕ} →
  (A : Fin e → Fin d → Trit) (pos : Fin m → Fin (suc j)) → (∀ q q′ → pos q ≡ pos q′ → q ≡ q′) → (Mi : Fin m → Fin N) →
  (∀ q → (path-nth p (pos q)) ≡ (Mi q)) →
  (∀ c q → sumFin (λ k → (A c k) ⊗ (ω (Mi q) k)) ≡ T₀) →
  (hb : ℕ) (hyp : ∀ {r} → RankLE (Fin e) Y Z (λ c y z → sumFin (λ k → (A c k) ⊗ (T k y z))) r → hb ≤ r) →
  L ≤ m + hb → BT N L d ω Y Z T (suc j) p b
chk-leaf′ {N} {L} {d} {ω} {Y} {Z} {T} {j} {p} {b} {e} {m} A pos pos-inj Mi pick orth hb hyp h = leaf′ A pos pos-inj Mi pick orth hb hyp h

-- M49 增补: 单射的 mask
chk-tab₁-inj : ∀ {n} (p : Fin n) → ∀ a b → (tab₁ p a) ≡ (tab₁ p b) → a ≡ b
chk-tab₁-inj p a b e = tab₁-inj p a b e

chk-tab₂-inj : ∀ {n} (p q : Fin n) → p ≢ q → ∀ a b → (tab₂ p q a) ≡ (tab₂ p q b) → a ≡ b
chk-tab₂-inj p q ne a b e = tab₂-inj p q ne a b e

chk-tab₃-inj : ∀ {n} (p q r : Fin n) → p ≢ q → p ≢ r → q ≢ r → ∀ a b → (tab₃ p q r a) ≡ (tab₃ p q r b) → a ≡ b
chk-tab₃-inj p q r ne₁₂ ne₁₃ ne₂₃ a b e = tab₃-inj p q r ne₁₂ ne₁₃ ne₂₃ a b e

-- M55: d = 3 的 15 条回溯轻条目
''')
for idx, b in ENTRIES:
    nm = str(idx).translate(SUB)
    Em('chk-V%s : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B%s) r → %d ≤ r' % (nm, nm, b))
    Em('chk-V%s = V%s-bound' % (nm, nm))
    Em('')
    Em('chk-tree%s : BT 13 %d 3 ω%s (Pos 3) (Out 3) T%s zero ε 13' % (nm, b, nm, nm))
    Em('chk-tree%s = tree%s' % (nm, nm))
    Em('')
Em(r'''-- 块级的签名重述: 有转置的块（轨道 23 的块 0, 目标轨道 4）与轨道 5 的第二段搬运
chk-eqBᵀ : ∀ k i j → (mm₃ (mm₃ L̂₂₃ₚ0 (tr₃ (C₂₃ₚ0 k))) R̂₂₃ₚ0) i j ≡ (B₄ k i j)
chk-eqBᵀ = eqB₂₃ₚ0

chk-hypᵀ : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₃ₚ0 c k) ⊗ (T₂₃ k y z))) r → 6 ≤ r
chk-hypᵀ = hyp₂₃ₚ0

chk-eqBc₅ : ∀ k i j → (mm₃ (mm₃ X₅ (Bc₅ k)) Y₅) i j ≡ (B₅ k i j)
chk-eqBc₅ = eqBc₅

--------------------------------------------------------------------------------
-- ② 内核读数
--------------------------------------------------------------------------------

-- 轨道 23 的块 4（无转置, 目标轨道 7）, 点 k = 0, y = (0, 0), z = (1, 0): 左端是 T₀
chk-pt-L : (SL (B₇ fzero) (fzero , fzero) ((fsuc fzero) , fzero)) ≡ T₀
chk-pt-L = refl

-- 修正后的公式（βT）的右端: T₀, 与左端相同
chk-pt-new : sumFin (λ i → (αR R̂₂₃ₚ4 (pos₉ (fzero , fzero)) i) ⊗
                     sumFin (λ j → (βT L̂₂₃ₚ4 (pos₉ ((fsuc fzero) , fzero)) j) ⊗ SL (C₂₃ₚ4 fzero) (unpos₉ i) (unpos₉ j))) ≡ T₀
chk-pt-new = refl

-- 第一版的表（第三因子按 E_k′k 读时的「左乘」）
βL : Mat₃ → Fin 9 → Fin 9 → Trit
βL L j j′ = (δc (proj₁ (unpos₉ j)) (proj₁ (unpos₉ j′))) ⊗ (L (proj₂ (unpos₉ j)) (proj₂ (unpos₉ j′)))

-- 第一版公式的右端: T₁, 与左端不同 —— 第一版在这块上不成立（这块上共 18 个点不成立, 数值）
chk-pt-old : sumFin (λ i → (αR R̂₂₃ₚ4 (pos₉ (fzero , fzero)) i) ⊗
                     sumFin (λ j → (βL L̂₂₃ₚ4 (pos₉ ((fsuc fzero) , fzero)) j) ⊗ SL (C₂₃ₚ4 fzero) (unpos₉ i) (unpos₉ j))) ≡ T₁
chk-pt-old = refl

t₀≢t₁ : T₀ ≡ T₁ → ⊥
t₀≢t₁ ()

chk-old-no : (SL (B₇ fzero) (fzero , fzero) ((fsuc fzero) , fzero)) ≡
             sumFin (λ i → (αR R̂₂₃ₚ4 (pos₉ (fzero , fzero)) i) ⊗
                     sumFin (λ j → (βL L̂₂₃ₚ4 (pos₉ ((fsuc fzero) , fzero)) j) ⊗ SL (C₂₃ₚ4 fzero) (unpos₉ i) (unpos₉ j))) → ⊥
chk-old-no e = t₀≢t₁ (trans (trans (sym chk-pt-L) e) (sym chk-pt-old))

-- M41 的 B₅ 的三个位置: E₁₂ 是 1、E₂₁ 是 2、E₂₀ 是 0（我把子句里的 (δc j (fsuc fzero)) 误读过成 (δc j fzero)）
chk-B₅-a : (B₅ fzero (fsuc fzero) (fsuc (fsuc fzero))) ≡ T₁
chk-B₅-a = refl

chk-B₅-b : (B₅ fzero (fsuc (fsuc fzero)) (fsuc fzero)) ≡ T₂
chk-B₅-b = refl

chk-B₅-c : (B₅ fzero (fsuc (fsuc fzero)) fzero) ≡ T₀
chk-B₅-c = refl

-- Bc₅ 是证书的规范基 {2E₁₂ + E₂₁, E₂₂}
chk-Bc₅-a : (Bc₅ fzero (fsuc fzero) (fsuc (fsuc fzero))) ≡ T₂
chk-Bc₅-a = refl

chk-Bc₅-b : (Bc₅ fzero (fsuc (fsuc fzero)) (fsuc fzero)) ≡ T₁
chk-Bc₅-b = refl

-- 孩子表的读数: 下标 0..2 的表写成 (c₂ , c₁ , c₀)
tab₃′ : kids 2 (λ _ → Fin 3)
tab₃′ = (fsuc (fsuc fzero)) , ((fsuc fzero) , fzero)

chk-tab₂ : (kids-tab 2 (λ _ → Fin 3) tab₃′ (fsuc (fsuc fzero))) ≡ (fsuc (fsuc fzero))
chk-tab₂ = refl

chk-tab₁ : (kids-tab 2 (λ _ → Fin 3) tab₃′ (fsuc fzero)) ≡ (fsuc fzero)
chk-tab₁ = refl

chk-tab₀ : (kids-tab 2 (λ _ → Fin 3) tab₃′ fzero) ≡ fzero
chk-tab₀ = refl

-- emb 的读数: m = 3 : Fin 4 时下标 0..3 原样读出
m₄ : Fin 4
m₄ = (fsuc (fsuc (fsuc fzero)))

chk-emb₀ : (emb m₄ fzero) ≡ fzero
chk-emb₀ = refl

chk-emb₂ : (emb m₄ (fsuc (fsuc fzero))) ≡ (fsuc (fsuc fzero))
chk-emb₂ = refl

chk-emb₃ : (emb m₄ (fsuc (fsuc (fsuc fzero)))) ≡ (fsuc (fsuc (fsuc fzero)))
chk-emb₃ = refl

--------------------------------------------------------------------------------
-- ③ Laderman 分解限制到 15 个子空间上
--------------------------------------------------------------------------------

ρFT : RankLE Mat₃ (Pos 3) (Out 3) FT 23
ρFT = rank-cong (λ ν y z → SL-sumX ν y z) (rank-slice Mat₃ (mm 3) (λ ν x → at₃ ν x) (rankLE₃→idx 3 23 rank-laderman))
''')
for idx, b in ENTRIES:
    nm = str(idx).translate(SUB)
    Em('')
    Em('ρV%s = rank-pull (Fin 3 → Trit) FT (par B%s) ρFT' % (nm, nm))
    Em('')
    Em('chk-laderman%s : %d ≤ 23' % (nm, b))
    Em('chk-laderman%s = V%s-bound 23 ρV%s' % (nm, nm, nm))
Em(r'''
--------------------------------------------------------------------------------
-- ④ 对照
--------------------------------------------------------------------------------
''')
for idx, b in ENTRIES:
    nm = str(idx).translate(SUB)
    Em('')
    Em('chk-no-%d%s : RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B%s) %d → ⊥' % (b - 1, nm, nm, b - 1))
    Em('chk-no-%d%s ρ = <⇒≱ {x = %d} {y = %d} ≤-refl (V%s-bound %d ρ)' % (b - 1, nm, b - 1, b, nm, b - 1))
Em(r'''
-- 两格、两两不同的 mask 是单射的: 2 ≤ 4
chk-inj₂ : 2 ≤ 4
chk-inj₂ = inj-≤ 2 4 (tab₂ (fsuc fzero) (fsuc (fsuc (fsuc fzero)))) (tab₂-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) (λ ()))
''')
text = '\n'.join(O) + '\n'
open(OUT, 'w', encoding='utf-8').write(text)
assert open(OUT, encoding='utf-8').read() == text
print('检查件 → %d 行' % text.count('\n'))
