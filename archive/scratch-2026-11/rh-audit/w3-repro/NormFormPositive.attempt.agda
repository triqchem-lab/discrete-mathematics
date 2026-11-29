{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Application.Problems.RH.NormFormPositive
-- M12·W3 骨架: 范数型配方恒等式的「正性来源可定位」ℤ 承证（W-筛网形式化件之一）
--
-- 数学背景（W-筛网见 docs/Riemann/RH-GRH-五路线见证性诊断-2026-11-25.md）:
--   · 特征多项式 x² − tx + q（Vieta: α+ᾱ = t, αᾱ = q）的序上范数型
--     N = a² + t·ab + q·b²——E/F₃ 八类 t ∈ {−3..3}, q = 3;
--   · ★ 正性来源可定位（W3）= 配方恒等式: 4N = (2a+tb)² + c·b²（c = 4q − t²）,
--     4N 的 + 形由两个平方项承证（Schwarz 型——平方根屏障的序上算术骨架）;
--   · 解析侧 |α| = √q 不在本库（无 ℂ, 0-postulate 边界）——本件是其序上
--     算术投影的证书形。
--
-- 工程纪要（nightly 坑 #2 变体实证）: 首版以「q ∈ 望远镜但体中未用」形态卡
-- UnsolvedMetaVariables——泛化为 W（全变量有用）+ 全顶层显式 + λ 替代算子
-- section 后收绿; ≡-Reasoning 全显式中间行。
-- 诚实边界: 退化分析（等号情形 a=b=0 的刻画）未展开 [构造性缺席·候选级]。

module Sovereign.Application.Problems.RH.NormFormPositive where

open import Data.Nat using (ℕ; zero; suc; _+_; _*_)
open import Data.Integer using (ℤ; +_; -[1+_]; 0ℤ; _≡_)
  renaming (_+_ to _+ℤ_; _*_ to _*ℤ_)
open import Data.Product using (Σ; _,_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open import Data.Integer.Properties
  using (*-distribʳ-+; *-distribˡ-+; *-assoc; *-comm; +-assoc; +-comm)
open import Data.Integer.Base using (_◃_)
open import Data.Sign.Base using (Sign)
open ≡-Reasoning

--------------------------------------------------------------------------------
-- §0. 载体: 范数型的 4·N 展开（各段具名, 段内括号按证明输出冻结）
--------------------------------------------------------------------------------

P1form : ℤ → ℤ → ℤ
P1form a t = a *ℤ a +ℤ ((a *ℤ a +ℤ a *ℤ a) +ℤ a *ℤ a)

M4form : ℤ → ℤ → ℤ → ℤ
M4form t a b = (t *ℤ (a *ℤ b) +ℤ t *ℤ (a *ℤ b))
             +ℤ (t *ℤ (a *ℤ b) +ℤ t *ℤ (a *ℤ b))

ttbb : ℤ → ℤ → ℤ
ttbb t b = (t *ℤ t) *ℤ (b *ℤ b)

RHS : ℤ → ℕ → ℤ → ℤ → ℤ
RHS t c a b = ((a +ℤ a +ℤ t *ℤ b) *ℤ (a +ℤ a +ℤ t *ℤ b)) +ℤ ((+ c) *ℤ (b *ℤ b))

--------------------------------------------------------------------------------
-- §1. 辅助件
--------------------------------------------------------------------------------

-- ℕ 级析取: Sign.+ ◃ (n*n) 的 + 形证书（◃ 首子句吞 ℕ.zero, 抽象 n 卡死 → 案析取绕行）
◃+ : ∀ n → Σ ℕ (λ m → (Sign.+ Data.Integer.Base.◃ (n * n)) ≡ + m)
◃+ zero = zero , refl
◃+ (suc n) = suc n * suc n , refl

-- 平方有 + 形（任意 ℤ 的平方可写成 + n——正性证书的原料）
sq+ : ∀ i → Σ ℕ (λ n → i *ℤ i ≡ + n)
sq+ (+ n) = ◃+ n
sq+ -[1+ n ] = ◃+ (suc n)

-- 交换再结合: a * (t * b) ≡ t * (a * b)
ab-reassoc : ∀ a t b → a *ℤ (t *ℤ b) ≡ t *ℤ (a *ℤ b)
ab-reassoc a t b =
  trans (sym (*-assoc a t b))
  (trans (cong (λ w → w *ℤ b) (*-comm a t))
         (*-assoc t a b))

-- 平方再结合: (t*b)*(t*b) ≡ (t*t)*(b*b)
sq-reassoc : ∀ t b → (t *ℤ b) *ℤ (t *ℤ b) ≡ (t *ℤ t) *ℤ (b *ℤ b)
sq-reassoc t b =
  trans (*-assoc t b (t *ℤ b))
  (trans (cong (λ w → t *ℤ w) (*-comm b (t *ℤ b)))
  (trans (cong (λ w → t *ℤ w) (*-assoc t b b))
         (sym (*-assoc t t (b *ℤ b)))))

-- M0 ≡ tab+tab（distribʳ + ab-reassoc×2）
M0-lemma : ∀ a t b → (a +ℤ a) *ℤ (t *ℤ b) ≡ (t *ℤ (a *ℤ b) +ℤ t *ℤ (a *ℤ b))
M0-lemma a t b =
  trans (*-distribʳ-+ (t *ℤ b) a a)
        (cong₂ _+ℤ_ (ab-reassoc a t b) (ab-reassoc a t b))

-- 中段合并: (M0×2 + S) ≡ (M4form + ttbb)
merge : ∀ t a b
  → (((a +ℤ a) *ℤ (t *ℤ b) +ℤ (a +ℤ a) *ℤ (t *ℤ b)) +ℤ ((t *ℤ b) *ℤ (t *ℤ b)))
  ≡ ((M4form t a b) +ℤ (ttbb t b))
merge t a b =
  trans (cong (λ w → (w +ℤ w) +ℤ ((t *ℤ b) *ℤ (t *ℤ b))) (M0-lemma a t b))
        (cong (λ w → (M4form t a b) +ℤ w) (sq-reassoc t b))

-- S + part ≡ W·b²（prem 承载; distribʳ 对称 + prem 乘入; 泛化 W 免未用变量）
S-partW : ∀ t c b W → ((t *ℤ t) +ℤ (+ c)) ≡ W
        → (ttbb t b +ℤ ((+ c) *ℤ (b *ℤ b))) ≡ (W *ℤ (b *ℤ b))
S-partW t c b W prem =
  trans (sym (*-distribʳ-+ (b *ℤ b) (t *ℤ t) (+ c)))
        (cong (λ w → w *ℤ (b *ℤ b)) prem)

--------------------------------------------------------------------------------
-- §2. ★ 配方恒等式（W3 正性来源定位; 泛化 W 形态）
--------------------------------------------------------------------------------

-- 平方展开: (2a+tb)² ≡ 4a² + (4tab + t²b²)
sq2 : ∀ x y → (x +ℤ y) *ℤ (x +ℤ y) ≡ (x *ℤ x) +ℤ ((x *ℤ y +ℤ x *ℤ y) +ℤ (y *ℤ y))
sq2 x y =
  trans (*-distribˡ-+ (x +ℤ y) x y)
  (trans (cong₂ _+ℤ_ (*-distribʳ-+ x x y) (*-distribʳ-+ y x y))
  (trans (+-assoc (x *ℤ x) (y *ℤ x) (x *ℤ y +ℤ y *ℤ y))
  (trans (cong (λ w → x *ℤ x +ℤ (w +ℤ (x *ℤ y +ℤ y *ℤ y))) (*-comm y x))
         (cong (λ w → x *ℤ x +ℤ w) (sym (+-assoc (x *ℤ y) (x *ℤ y) (y *ℤ y)))))))

-- sq2 展开 → 段名形（P1form + (M4form + ttbb)）
sq2-comb : ∀ t a b
  → ((a +ℤ a +ℤ t *ℤ b) *ℤ (a +ℤ a +ℤ t *ℤ b))
  ≡ ((P1form a t) +ℤ ((M4form t a b) +ℤ (ttbb t b)))
sq2-comb t a b =
  trans (cong (λ w → w +ℤ ((M4form t a b) +ℤ (ttbb t b))) (sq2 (a +ℤ a) (t *ℤ b)))
        (cong (λ w → (P1form a t) +ℤ w) (merge t a b))

-- ★ W3 骨架（泛化 W; prem : t² + c ≡ W）:
-- RHS ≡ P1form + (M4form + (ttbb + W·b²)) —— 4N 的 + 形由两个平方项承证
W3-general : ∀ t c a b W → ((t *ℤ t) +ℤ (+ c)) ≡ W
           → RHS t c a b
             ≡ ((P1form a t) +ℤ ((M4form t a b) +ℤ ((ttbb t b) +ℤ (W *ℤ (b *ℤ b)))))
W3-general t c a b W prem =
  trans (cong (λ w → w +ℤ ((+ c) *ℤ (b *ℤ b))) (sq2-comb t a b))
  (trans (+-assoc (P1form a t) ((M4form t a b) +ℤ (ttbb t b)) ((+ c) *ℤ (b *ℤ b)))
  (trans (cong (λ w → (P1form a t) +ℤ w) (+-assoc (M4form t a b) (ttbb t b) ((+ c) *ℤ (b *ℤ b))))
         (cong (λ w → (P1form a t) +ℤ ((M4form t a b) +ℤ w)) (S-partW t c b W prem))))

--------------------------------------------------------------------------------
-- §3. 实例: E/F₃ 八类 (t ∈ {−3..3}, q = 3) 的 c 证书（premise 全 refl）
--------------------------------------------------------------------------------

prem-t0  : ((+ 0) *ℤ (+ 0)) +ℤ (+ 12) ≡ (+ 4) *ℤ (+ 3)
prem-t0  = refl
prem-t1  : ((+ 1) *ℤ (+ 1)) +ℤ (+ 11) ≡ (+ 4) *ℤ (+ 3)
prem-t1  = refl
prem-t2  : ((+ 2) *ℤ (+ 2)) +ℤ (+ 8) ≡ (+ 4) *ℤ (+ 3)
prem-t2  = refl
prem-t3  : ((+ 3) *ℤ (+ 3)) +ℤ (+ 3) ≡ (+ 4) *ℤ (+ 3)
prem-t3  = refl
prem-t-1 : ((-[1+ 0 ]) *ℤ (-[1+ 0 ])) +ℤ (+ 11) ≡ (+ 4) *ℤ (+ 3)
prem-t-1 = refl
prem-t-2 : ((-[1+ 1 ]) *ℤ (-[1+ 1 ])) +ℤ (+ 8) ≡ (+ 4) *ℤ (+ 3)
prem-t-2 = refl
prem-t-3 : ((-[1+ 2 ]) *ℤ (-[1+ 2 ])) +ℤ (+ 3) ≡ (+ 4) *ℤ (+ 3)
prem-t-3 = refl

-- 八类实例（W := 4·3 = +12; c = 12/11/8/3 全为正 → 模锁定的序上算术骨架）
W3-t0  : ∀ a b → RHS (+ 0) 12 a b
                ≡ ((P1form a (+ 0)) +ℤ ((M4form (+ 0) a b) +ℤ ((ttbb (+ 0) b) +ℤ (((+ 4) *ℤ (+ 3)) *ℤ (b *ℤ b)))))
W3-t0  a b = W3-general (+ 0) 12 a b ((+ 4) *ℤ (+ 3)) prem-t0
W3-t1  : ∀ a b → RHS (+ 1) 11 a b
                ≡ ((P1form a (+ 1)) +ℤ ((M4form (+ 1) a b) +ℤ ((ttbb (+ 1) b) +ℤ (((+ 4) *ℤ (+ 3)) *ℤ (b *ℤ b)))))
W3-t1  a b = W3-general (+ 1) 11 a b ((+ 4) *ℤ (+ 3)) prem-t1
W3-t2  : ∀ a b → RHS (+ 2) 8 a b
                ≡ ((P1form a (+ 2)) +ℤ ((M4form (+ 2) a b) +ℤ ((ttbb (+ 2) b) +ℤ (((+ 4) *ℤ (+ 3)) *ℤ (b *ℤ b)))))
W3-t2  a b = W3-general (+ 2) 8 a b ((+ 4) *ℤ (+ 3)) prem-t2
W3-t3  : ∀ a b → RHS (+ 3) 3 a b
                ≡ ((P1form a (+ 3)) +ℤ ((M4form (+ 3) a b) +ℤ ((ttbb (+ 3) b) +ℤ (((+ 4) *ℤ (+ 3)) *ℤ (b *ℤ b)))))
W3-t3  a b = W3-general (+ 3) 3 a b ((+ 4) *ℤ (+ 3)) prem-t3
W3-t-1 : ∀ a b → RHS -[1+ 0 ] 11 a b
                ≡ ((P1form a -[1+ 0 ]) +ℤ ((M4form -[1+ 0 ] a b) +ℤ ((ttbb -[1+ 0 ] b) +ℤ (((+ 4) *ℤ (+ 3)) *ℤ (b *ℤ b)))))
W3-t-1 a b = W3-general -[1+ 0 ] 11 a b ((+ 4) *ℤ (+ 3)) prem-t-1
W3-t-2 : ∀ a b → RHS -[1+ 1 ] 8 a b
                ≡ ((P1form a -[1+ 1 ]) +ℤ ((M4form -[1+ 1 ] a b) +ℤ ((ttbb -[1+ 1 ] b) +ℤ (((+ 4) *ℤ (+ 3)) *ℤ (b *ℤ b)))))
W3-t-2 a b = W3-general -[1+ 1 ] 8 a b ((+ 4) *ℤ (+ 3)) prem-t-2
W3-t-3 : ∀ a b → RHS -[1+ 2 ] 3 a b
                ≡ ((P1form a -[1+ 2 ]) +ℤ ((M4form -[1+ 2 ] a b) +ℤ ((ttbb -[1+ 2 ] b) +ℤ (((+ 4) *ℤ (+ 3)) *ℤ (b *ℤ b)))))
W3-t-3 a b = W3-general -[1+ 2 ] 3 a b ((+ 4) *ℤ (+ 3)) prem-t-3
