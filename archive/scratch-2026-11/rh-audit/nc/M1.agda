{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Application.Problems.RH.CurveIsoF3
-- F₃ 同构分类: 18 条非奇异曲线的 x-平移轨道 = 恰 8 类（M3 续 · A5.2①）
--
-- 数学背景:
--   特征 3 内我们形（a₁=a₃=0）的可行同构: x → x + r（r ∈ F₃）与 y → ±y（对 y² 平凡）;
--   u-缩放 x → u²x, y → u³y 在 mod 3 下平凡（u⁴ ≡ u⁶ ≡ 1）。
--   平移作用: a₂ 不变（(x+r)³ ≡ x³ + r³）; a₄ → 2a₂r + a₄; a₆ → r³ + a₂r² + a₄r + a₆。
--   **18 条非奇异 → 恰 8 个平移轨道**（oracle emit-iso 冻结; 与经典「F₃ 上恰 8 个
--   椭圆曲线同构类」计数一致 [未形式化·经典对照]）。
--   cls0..cls7 代表元: c010/c101/c102/c201/c202/c020/c021/c022。
--   交叉核对: 每轨道迹一致（同构 ⟹ #E 不变, oracle iso 模式 ✓ + Agda cls-trace 18 条 refl）;
--   disc/#E 平移不变性 27×3 oracle ✓ + Agda ds/ps 分派 162 条 refl。
--
-- 诚实边界:
--   · 「恰 8 类」的完全陈述 = 覆盖（cls-of 18 分派）+ 非空（rep-of 8 见证）+
--     互斥（ne-cls* 28 条）+ 轨道封闭（shift-in-cls 54 条）——四件齐;
--     「平移是全部同构」的逆命题（任何形内同构都是平移±y）未形式化 [直觉·未验证]。
--   · 奇异 9 条不在分类域内（cls-of 分派时假设真用 ⊥-elim）。
--   · 本件所有数值子句由 oracle emit-iso 逐字生成（先算后验纪律）。

module M1 where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product using (_×_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; subst)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_)
open import Sovereign.Application.Problems.RH.CurveF3
open import Sovereign.Application.Problems.RH.CountF3

--------------------------------------------------------------------------------
-- §1. 平移作用（char 3 展开: (x+r)³ ≡ x³ + r³）
--------------------------------------------------------------------------------

-- 乘法全部字面量先行（(T₂ ⊗ r)、(r ⊗ r)、(r ⊗ …)）: 具体 r 下全归约,
-- ds/ps 分派子句才可 refl（抽象 a₂/a₄/a₆ 打头的 ⊗ 会卡死 —— 实测）
xshift : CurveF3 → Trit → CurveF3
xshift (mkC a₂ a₄ a₆) r =
  mkC a₂
      (((T₂ ⊗ r) ⊗ a₂) ⊕ a₄)
      ((((r ⊗ r) ⊗ r) ⊕ ((r ⊗ r) ⊗ a₂)) ⊕ ((r ⊗ a₄) ⊕ a₆))

-- disc-shift / pts-shift 陈述（分派子句 §2a/§2b, oracle emit-iso 冻结值）
disc-shift : ∀ (c : CurveF3) (r : Trit) → discF3 (xshift c r) ≡ discF3 c
pts-shift : ∀ (c : CurveF3) (r : Trit) → pointsE (xshift c r) ≡ pointsE c

-- IsNonSing 的平移提升（disc-shift 的 subst; 单一定义, 无需分派）
ns-shift : ∀ (c : CurveF3) (r : Trit) → IsNonSing c → IsNonSing (xshift c r)
ns-shift c r h = subst (λ d → d ≢ T₀) (sym (disc-shift c r)) h


--------------------------------------------------------------------------------
-- §2. 类型层: 8 个平移轨道
--------------------------------------------------------------------------------

data Cls3 : Set where
  cls0 cls1 cls2 cls3 cls4 cls5 cls6 cls7 : Cls3

-- 代表元（cls0..cls7 ↦ c010/c101/c102/c201/c202/c020/c021/c022）
rep-of : Cls3 → CurveF3
rep-of cls0 = c010
rep-of cls1 = c101
rep-of cls2 = c102
rep-of cls3 = c201
rep-of cls4 = c202
rep-of cls5 = c020
rep-of cls6 = c021
rep-of cls7 = c022

ns-rep : ∀ (w : Cls3) → IsNonSing (rep-of w)
ns-rep cls0 = ns-c010
ns-rep cls1 = ns-c101
ns-rep cls2 = ns-c102
ns-rep cls3 = ns-c201
ns-rep cls4 = ns-c202
ns-rep cls5 = ns-c020
ns-rep cls6 = ns-c021
ns-rep cls7 = ns-c022

-- 分类函数（18 非奇异分派 + 9 奇异假设真用）
cls-of : ∀ (c : CurveF3) → IsNonSing c → Cls3

-- 轨道封闭: 平移不离类
shift-in-cls : ∀ (c : CurveF3) (r : Trit) (h : IsNonSing c)
             → cls-of (xshift c r) (ns-shift c r h) ≡ cls-of c h

-- 类内迹一致: 曲线与其类代表元同迹
cls-trace : ∀ (c : CurveF3) (h : IsNonSing c)
          → tℤ c ≡ tℤ (rep-of (cls-of c h))

--------------------------------------------------------------------------------
--------------------------------------------------------------------------------

disc-shift c000 T₀ = refl
disc-shift c000 T₁ = refl
disc-shift c000 T₂ = refl
disc-shift c001 T₀ = refl
disc-shift c001 T₁ = refl
disc-shift c001 T₂ = refl
disc-shift c002 T₀ = refl
disc-shift c002 T₁ = refl
disc-shift c002 T₂ = refl
disc-shift c010 T₀ = refl
disc-shift c010 T₁ = refl
disc-shift c010 T₂ = refl
disc-shift c011 T₀ = refl
disc-shift c011 T₁ = refl
disc-shift c011 T₂ = refl
disc-shift c012 T₀ = refl
disc-shift c012 T₁ = refl
disc-shift c012 T₂ = refl
disc-shift c020 T₀ = refl
disc-shift c020 T₁ = refl
disc-shift c020 T₂ = refl
disc-shift c021 T₀ = refl
disc-shift c021 T₁ = refl
disc-shift c021 T₂ = refl
disc-shift c022 T₀ = refl
disc-shift c022 T₁ = refl
disc-shift c022 T₂ = refl
disc-shift c100 T₀ = refl
disc-shift c100 T₁ = refl
disc-shift c100 T₂ = refl
disc-shift c101 T₀ = refl
disc-shift c101 T₁ = refl
disc-shift c101 T₂ = refl
disc-shift c102 T₀ = refl
disc-shift c102 T₁ = refl
disc-shift c102 T₂ = refl
disc-shift c110 T₀ = refl
disc-shift c110 T₁ = refl
disc-shift c110 T₂ = refl
disc-shift c111 T₀ = refl
disc-shift c111 T₁ = refl
disc-shift c111 T₂ = refl
disc-shift c112 T₀ = refl
disc-shift c112 T₁ = refl
disc-shift c112 T₂ = refl
disc-shift c120 T₀ = refl
disc-shift c120 T₁ = refl
disc-shift c120 T₂ = refl
disc-shift c121 T₀ = refl
disc-shift c121 T₁ = refl
disc-shift c121 T₂ = refl
disc-shift c122 T₀ = refl
disc-shift c122 T₁ = refl
disc-shift c122 T₂ = refl
disc-shift c200 T₀ = refl
disc-shift c200 T₁ = refl
disc-shift c200 T₂ = refl
disc-shift c201 T₀ = refl
disc-shift c201 T₁ = refl
disc-shift c201 T₂ = refl
disc-shift c202 T₀ = refl
disc-shift c202 T₁ = refl
disc-shift c202 T₂ = refl
disc-shift c210 T₀ = refl
disc-shift c210 T₁ = refl
disc-shift c210 T₂ = refl
disc-shift c211 T₀ = refl
disc-shift c211 T₁ = refl
disc-shift c211 T₂ = refl
disc-shift c212 T₀ = refl
disc-shift c212 T₁ = refl
disc-shift c212 T₂ = refl
disc-shift c220 T₀ = refl
disc-shift c220 T₁ = refl
disc-shift c220 T₂ = refl
disc-shift c221 T₀ = refl
disc-shift c221 T₁ = refl
disc-shift c221 T₂ = refl
disc-shift c222 T₀ = refl
disc-shift c222 T₁ = refl
disc-shift c222 T₂ = refl

