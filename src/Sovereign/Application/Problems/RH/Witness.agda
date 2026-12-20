{-# OPTIONS --guardedness #-}

-- | Sovereign.Application.Problems.RH.Witness
-- 范数方程的可计算见证（M2 · A2.2）
--
-- 数学背景（陈述冻结: oracle_rh_tables.py norm, v2）:
--   t² + 3s² = 4·3ⁿ 的整数解集（有限值形式, n=1..12 全枚举核验一致）:
--     n = 2k+1 (奇): (t,s) = (0, ±2·3ᵏ) 或 (±3^(k+1), ±3ᵏ)
--     n = 2k   (偶): (t,s) = (±3ᵏ, ±3ᵏ) 或 (±2·3ᵏ, 0)
--   本模块给出**正部见证函数**（ℕ 代表元）:
--     witness n = (wt n, ws n)，wt/ws 按 2 步递归（n 偶 → (2·3ᵏ, 0)，n 奇 → (0, 2·3ᵏ)）
--     —— 与 v2 代表元的闭式对应是 §5 的四条定理（wt-dub / ws-dub / wt-suc-dub / ws-suc-dub）。
--   主定理 witness-sat : ∀ n → wt n * wt n + 3 * (ws n * ws n) ≡ 4 * pow3 n
--   （两步归纳；归纳步的算术核心 = 9·(a² + 3b²) = 4·3^{n+2}）
--   闭式版主定理（§5）sat-even / sat-odd: (2·3ᵏ, 0) 与 (0, 2·3ᵏ) 直接满足方程。
--
-- 诚实边界:
--   · 见证的是**范数方程**（一条 ℤ/ℕ 恒等式），不是曲线的存在性——头注明示;
--     本模块的依赖闭包只有 NoNormT0Even 与 stdlib 的 ℕ/Σ/≡，不涉及 GF(9)/GF(27) 与 Frobenius。
--   · ℕ 代表元只覆盖正部；负部 (−t, s) 等由 ℤ 符号对称给出（未形式化，注记）;
--   · 陈述以 oracle v2 有限值形式为准（NormClassify 承载分类方向）。oracle 的 v1「整除式」判据
--     已弃用，其原陈述未入库；旧版头注在这里转述过一个 t=±2·3⁴ 的例子并标为 n=7，
--     但 ±2·3⁴ = ±162 是 v2 下标下 n=8 的解（n=7 的解 t ∈ {0, ±3⁴}），对不上，
--     该转述已删（2026-12-20 更正）。
-- 0 postulate / 0 REWRITE 规则。复用 NoNormPrelude（pow3 / dub / dub-suc / *-assoc / *-comm / *-distribˡ / +-zeroʳ）。
-- 旗注: 闭包内没有任何 REWRITE 规则，2026-12-20 去掉了文件级 --rewriting（非必要不用 REWRITE）。

module Sovereign.Application.Problems.RH.Witness where

open import Data.Nat using (ℕ; zero; suc; _+_; _*_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; cong₂; sym; trans; module ≡-Reasoning)
open ≡-Reasoning
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Sovereign.Application.Problems.RH.NoNormT0Even
  using (module NoNormPrelude)
open NoNormPrelude
  using (pow3; dub; dub-suc; *-assoc; *-comm; *-distribˡ; +-zeroʳ)

--------------------------------------------------------------------------------
-- §1. 见证函数（2 步递归定义: 偶/奇分支各就各位）
--------------------------------------------------------------------------------

wt : ℕ → ℕ   -- t 分量: 偶 n ↦ 2·3^{n/2}; 奇 n ↦ 0
wt zero = 2
wt (suc zero) = 0
wt (suc (suc n)) = 3 * wt n

ws : ℕ → ℕ   -- s 分量: 偶 n ↦ 0; 奇 n ↦ 2·3^{n/2}
ws zero = 0
ws (suc zero) = 2
ws (suc (suc n)) = 3 * ws n

--------------------------------------------------------------------------------
-- §2. 两步归纳原理
--------------------------------------------------------------------------------

two-ind : ∀ (P : ℕ → Set) →
  P zero → P (suc zero) → (∀ n → P n → P (suc (suc n))) → ∀ n → P n
two-ind P p0 p1 step n = proj₁ (go n)
  where
  go : ∀ n → P n × P (suc n)
  go zero = p0 , p1
  go (suc m) = proj₂ (go m) , step m (proj₁ (go m))

--------------------------------------------------------------------------------
-- §3. 归纳步的算术核心
--------------------------------------------------------------------------------

-- 引理 A: (3·a)·(3·a) ≡ 3·(3·(a·a))
sq3 : ∀ a → (3 * a) * (3 * a) ≡ 3 * (3 * (a * a))
sq3 a = begin
  (3 * a) * (3 * a)
    ≡⟨ *-assoc 3 a (3 * a) ⟩
  3 * (a * (3 * a))
    ≡⟨ cong (3 *_) (*-comm a (3 * a)) ⟩
  3 * ((3 * a) * a)
    ≡⟨ cong (3 *_) (*-assoc 3 a a) ⟩
  3 * (3 * (a * a))
    ∎

-- 引理 B': 右分配（经 comm + 左分配构造; NoNormPrelude 只有左分配）
distribʳ : ∀ a b c → a * (b + c) ≡ a * b + a * c
distribʳ a b c = begin
  a * (b + c)
    ≡⟨ *-comm a (b + c) ⟩
  (b + c) * a
    ≡⟨ *-distribˡ b c a ⟩
  b * a + c * a
    ≡⟨ cong₂ _+_ (*-comm b a) (*-comm c a) ⟩
  a * b + a * c
    ∎

-- 引理 B: 3·(3·x) + 3·(3·(3·y)) ≡ 3·(3·(x + 3·y))
split9 : ∀ x y → 3 * (3 * x) + 3 * (3 * (3 * y)) ≡ 3 * (3 * (x + 3 * y))
split9 x y = begin
  3 * (3 * x) + 3 * (3 * (3 * y))
    ≡⟨ cong₂ _+_ (sym (*-assoc 3 3 x)) (sym (*-assoc 3 3 (3 * y))) ⟩
  (3 * 3) * x + (3 * 3) * (3 * y)
    ≡⟨ sym (distribʳ (3 * 3) x (3 * y)) ⟩
  (3 * 3) * (x + 3 * y)
    ≡⟨ *-assoc 3 3 (x + 3 * y) ⟩
  3 * (3 * (x + 3 * y))
    ∎

-- 引理 C: 3·(3·z) ≡ 4·(3·(3·w)) 当 z ≡ 4·w（换 4 到外层）
mul4-out : ∀ z w → z ≡ 4 * w → 3 * (3 * z) ≡ 4 * (3 * (3 * w))
mul4-out z w e = begin
  3 * (3 * z)
    ≡⟨ cong (λ v → 3 * (3 * v)) e ⟩
  3 * (3 * (4 * w))
    ≡⟨ sym (*-assoc 3 3 (4 * w)) ⟩
  (3 * 3) * (4 * w)
    ≡⟨ *-comm (3 * 3) (4 * w) ⟩
  (4 * w) * (3 * 3)
    ≡⟨ *-assoc 4 w (3 * 3) ⟩
  4 * (w * (3 * 3))
    ≡⟨ cong (4 *_) (*-comm w (3 * 3)) ⟩
  4 * ((3 * 3) * w)
    ≡⟨ cong (4 *_) (*-assoc 3 3 w) ⟩
  4 * (3 * (3 * w))
    ∎

--------------------------------------------------------------------------------
-- §4. 主定理: witness-sat（两步归纳）
--------------------------------------------------------------------------------

Sat : ℕ → Set
Sat n = wt n * wt n + 3 * (ws n * ws n) ≡ 4 * pow3 n

sat-step : ∀ n → Sat n → Sat (suc (suc n))
sat-step n h = begin
  (3 * wt n) * (3 * wt n) + 3 * ((3 * ws n) * (3 * ws n))
    ≡⟨ cong₂ _+_ (sq3 (wt n)) (cong (3 *_) (sq3 (ws n))) ⟩
  3 * (3 * (wt n * wt n)) + 3 * (3 * (3 * (ws n * ws n)))
    ≡⟨ split9 (wt n * wt n) (ws n * ws n) ⟩
  3 * (3 * (wt n * wt n + 3 * (ws n * ws n)))
    ≡⟨ cong (λ v → 3 * (3 * v)) h ⟩
  3 * (3 * (4 * pow3 n))
    ≡⟨ mul4-out (4 * pow3 n) (pow3 n) refl ⟩
  4 * (3 * (3 * pow3 n))
    ≡⟨ refl ⟩
  4 * pow3 (suc (suc n))
    ∎

witness-sat : ∀ n → Sat n
witness-sat = two-ind Sat base0 base1 sat-step
  where
  base0 : Sat zero                                   -- 2² + 3·0² = 4·3⁰
  base0 = refl                                       -- 4 + 0 ≡ 4（+ 对首参递归, 定义性）
  base1 : Sat (suc zero)                             -- 0² + 3·2² = 4·3¹
  base1 = refl

--------------------------------------------------------------------------------
-- §5. 见证与冻结陈述的对应（闭式; 2026-12-20 由注记升为定理）
--------------------------------------------------------------------------------
-- witness n = (wt n, ws n):
--   n = 2k（偶）: (2·3ᵏ, 0)   —— v2 偶分支代表元
--   n = 2k+1（奇）: (0, 2·3ᵏ) —— v2 奇分支代表元
-- 负部/另一代表元（±3ᵏ,±3ᵏ 等）由 ℤ 符号对称给出（未形式化, 注记）。

-- 2·(3·x) ≡ 3·(2·x)。不是定义等价: x 为变量时两侧都是首参卡住的 +（x+0 那一族），
-- 经 *-assoc 归到 (2·3)·x 与 (3·2)·x；两个闭因子各自单独归一（合在一步里时
-- 内核的惰性比较会对不齐，报 UnequalTerms），所以 six-l / six-r 各占一步。
swap23 : ∀ x → 2 * (3 * x) ≡ 3 * (2 * x)
swap23 x =
  trans (sym (*-assoc 2 3 x))
    (trans six-r (trans (sym six-l) (*-assoc 3 2 x)))
  where
  six-l : (3 * 2) * x ≡ 6 * x
  six-l = refl

  six-r : (2 * 3) * x ≡ 6 * x
  six-r = refl

-- 偶部 n = dub k = 2k: (2·3ᵏ, 0)
wt-dub : ∀ k → wt (dub k) ≡ 2 * pow3 k
wt-dub zero = refl
wt-dub (suc k) =
  trans (cong wt (dub-suc k))
    (trans (cong (3 *_) (wt-dub k)) (sym (swap23 (pow3 k))))

ws-dub : ∀ k → ws (dub k) ≡ zero
ws-dub zero = refl
ws-dub (suc k) = trans (cong ws (dub-suc k)) (cong (3 *_) (ws-dub k))

-- 奇部 n = suc (dub k) = 2k+1: (0, 2·3ᵏ)
wt-suc-dub : ∀ k → wt (suc (dub k)) ≡ zero
wt-suc-dub zero = refl
wt-suc-dub (suc k) =
  trans (cong (λ v → wt (suc v)) (dub-suc k)) (cong (3 *_) (wt-suc-dub k))

ws-suc-dub : ∀ k → ws (suc (dub k)) ≡ 2 * pow3 k
ws-suc-dub zero = refl
ws-suc-dub (suc k) =
  trans (cong (λ v → ws (suc v)) (dub-suc k))
    (trans (cong (3 *_) (ws-suc-dub k)) (sym (swap23 (pow3 k))))

-- 闭式版主定理: 闭式代表元直接满足范数方程（witness-sat + 上四条代换）
sat-even : ∀ k → (2 * pow3 k) * (2 * pow3 k) ≡ 4 * pow3 (dub k)
sat-even k = trans (sym (+-zeroʳ ((2 * pow3 k) * (2 * pow3 k)))) core
  where
  core : (2 * pow3 k) * (2 * pow3 k) + 3 * (zero * zero) ≡ 4 * pow3 (dub k)
  core = trans (sym (cong₂ (λ a b → a * a + 3 * (b * b)) (wt-dub k) (ws-dub k)))
              (witness-sat (dub k))

sat-odd : ∀ k → 3 * ((2 * pow3 k) * (2 * pow3 k)) ≡ 4 * pow3 (suc (dub k))
sat-odd k =
  trans (sym (cong₂ (λ a b → a * a + 3 * (b * b)) (wt-suc-dub k) (ws-suc-dub k)))
        (witness-sat (suc (dub k)))
