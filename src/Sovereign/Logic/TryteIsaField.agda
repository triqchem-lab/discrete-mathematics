{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.TryteIsaField
-- 21-trit 字的字段边界：21 = 6 + 6 + 6 + 3——三个 6-trit tryte 加一个 3-trit 控制字段。
--
-- 数学背景：字 Word₂₁ = Vec Trit 21（Trit 取 Base.Trit，标准三进制 {0,1,2}，第一位是最高位）。
--   按位置切成四个字段：第 0–5、6–11、12–17 位各是一个 Tryte₆（Logic.Tryte729Split），第 18–20 位是控制字段 Ctrl₃ = Vec Trit 3。
--   每个字段各自编码：tryte → Fin 729（trite→fin），控制 → Fin 27（vec→fin 3）；字的编码就是这四个编码组成的四元组。
--   每个 tryte 字段自己再按 4+2 拆成「首 × 赞」（split729），所以 21 = 3 × (4 + 2) + 3。
--   这是编码结构：不涉及任何具体机器的字长或 ABI，也不带语义。
--
-- 整字的编码做成四个字段编码的四元组，不直接用 Fin (3^21)。这不是类型的问题——探针实测（2026-12-17，
--   macOS 16 GB，swap 占用约 8 GB；脚本 engineering/kernel_checks/probe-tryte729/feas_probe.py）：
--   Fin (3^21) 这个类型、以及它与数字 10460353203 之间的转换检查，都是 1.6 秒编过；贵的是取值。以
--   toℕ (vec→fin k <全 2 的 k 位串>) ≡ 3^k − 1 为例（内存按 GiB = 2³⁰ 字节计）：
--   k = 12 时 0.82 GiB、k = 13 时 1.31 GiB、k = 14 时 3.34 GiB / 10 秒，每多一位约 ×3，
--   等价写法在 k = 16 就在 6 GB 堆上溢出——21 位取不动（是 14 位的 2187 倍）。
--   四个字段各自的编码是 Fin 729 与 Fin 27，都能直接取值（Logic.Tryte729Table.inc729-toℕ 对 729 个 Tryte₆、
--   Logic.TryteIsaFieldTable.inc27-toℕ 对 27 个控制数字串，都是逐个 refl 归约的）；
--   整字的位置读数只在 lin21-fields 里作符号陈述。整字的 Fin (3^21) 编码本身在 §6 照给，只证不取值。
--
-- 本模块的定义与定理：
--   tryte₁ / tryte₂ / tryte₃ / ctrl、fields、join21；★★ fields-join21 / join21-fields（字 ↔ 四个字段，往返）
--   tryte₁-join21 / tryte₂-join21 / tryte₃-join21 / ctrl-join21（对任意字段成立，不靠具体数字）
--   FieldCodes、fields→code / code→fields；★★ code→word-word→code / word→code-code→word（字 ↔ 字段编码，双射）
--   WordSplit、word-split / word-join；★★ word-split-join / word-join-split（字 ↔ 三个「首 × 赞」+ 控制，往返）
--   incCtrl₃ / inc27；inc₁ / inc₂ / inc₃ / incCtrl（单个字段加 1，其余字段不动）；★ fields-inc₁ …（字段互不干扰）
--   ★★ lin21-split / lin21-fields（整字的位置读数 = 各字段读数按字段宽度合成；符号陈述）
--   WordFin、word→fin / fin→word（往返）、toℕ-word→fin：整字的 Fin (3^21) 编码（§6；只证不取值）
--   在 Logic.TryteIsaFieldTable（机器生成）：控制字段的进位链与算术增量一致、各字段增量在编码上的样子
-- 0 postulate / 0 洞 / 0 REWRITE 规则。
module Sovereign.Logic.TryteIsaField where

open import Data.Nat using (_+_; _*_; _^_)
open import Data.Fin using (Fin; toℕ)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Vec using (Vec; []; _∷_; _++_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂)
open import Sovereign.Logic.State27 using (State27)
open import Sovereign.Logic.Tryte729Split
  using (Tryte₆; vec→fin; fin→vec; lin; toℕ-vec→fin; toℕ-trite→fin;
         trite→fin; fin→trite; trite→fin-fin→trite; fin→trite-trite→fin;
         vec→fin-fin→vec; fin→vec-vec→fin;
         split729; join729; split-join729; join-split729; incTryte; ripple; State81; State9)
open import Sovereign.Logic.TernaryTrie4
  using (lin-split; toState27; toPath3; toState27-toPath3; toPath3-toState27)

------------------------------------------------------------------------
-- §1 字与它的四个字段
------------------------------------------------------------------------

Word₂₁ : Set
Word₂₁ = Vec Trit 21

Ctrl₃ : Set
Ctrl₃ = Vec Trit 3

WordFields : Set
WordFields = Tryte₆ × Tryte₆ × Tryte₆ × Ctrl₃

tryte₁ : Word₂₁ → Tryte₆
tryte₁ (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ []) = a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []

tryte₂ : Word₂₁ → Tryte₆
tryte₂ (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ i ∷ j ∷ k ∷ l ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ []) = g ∷ h ∷ i ∷ j ∷ k ∷ l ∷ []

tryte₃ : Word₂₁ → Tryte₆
tryte₃ (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ i ∷ j ∷ k ∷ l ∷ m ∷ n ∷ o ∷ p ∷ q ∷ r ∷ _ ∷ _ ∷ _ ∷ []) = m ∷ n ∷ o ∷ p ∷ q ∷ r ∷ []

ctrl : Word₂₁ → Ctrl₃
ctrl (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ i ∷ j ∷ k ∷ l ∷ m ∷ n ∷ o ∷ p ∷ q ∷ r ∷ s ∷ t ∷ u ∷ []) = s ∷ t ∷ u ∷ []

fields : Word₂₁ → WordFields
fields w = tryte₁ w , tryte₂ w , tryte₃ w , ctrl w

join21 : WordFields → Word₂₁
join21 (t₁ , t₂ , t₃ , c) = t₁ ++ t₂ ++ t₃ ++ c

-- ★★ 字 ↔ 四个字段：往返
fields-join21 : ∀ fs → fields (join21 fs) ≡ fs
fields-join21 ((a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []) , (g ∷ h ∷ i ∷ j ∷ k ∷ l ∷ []) , (m ∷ n ∷ o ∷ p ∷ q ∷ r ∷ []) , (s ∷ t ∷ u ∷ [])) = refl

join21-fields : ∀ w → join21 (fields w) ≡ w
join21-fields (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ i ∷ j ∷ k ∷ l ∷ m ∷ n ∷ o ∷ p ∷ q ∷ r ∷ s ∷ t ∷ u ∷ []) = refl

-- 拼接之后再切，切回原来的字段：对任意字段成立。不能靠对切出来那一段做模式匹配来 refl
-- （tryteᵢ 要数满 21 层才归约，中间几段是变量时卡住）；走 fields-join21 再取分量。
tryte₁-join21 : ∀ (t₁ t₂ t₃ : Tryte₆) (c : Ctrl₃) → tryte₁ (t₁ ++ t₂ ++ t₃ ++ c) ≡ t₁
tryte₁-join21 t₁ t₂ t₃ c = cong proj₁ (fields-join21 (t₁ , t₂ , t₃ , c))

tryte₂-join21 : ∀ (t₁ t₂ t₃ : Tryte₆) (c : Ctrl₃) → tryte₂ (t₁ ++ t₂ ++ t₃ ++ c) ≡ t₂
tryte₂-join21 t₁ t₂ t₃ c = cong (λ fs → proj₁ (proj₂ fs)) (fields-join21 (t₁ , t₂ , t₃ , c))

tryte₃-join21 : ∀ (t₁ t₂ t₃ : Tryte₆) (c : Ctrl₃) → tryte₃ (t₁ ++ t₂ ++ t₃ ++ c) ≡ t₃
tryte₃-join21 t₁ t₂ t₃ c = cong (λ fs → proj₁ (proj₂ (proj₂ fs))) (fields-join21 (t₁ , t₂ , t₃ , c))

ctrl-join21 : ∀ (t₁ t₂ t₃ : Tryte₆) (c : Ctrl₃) → ctrl (t₁ ++ t₂ ++ t₃ ++ c) ≡ c
ctrl-join21 t₁ t₂ t₃ c = cong (λ fs → proj₂ (proj₂ (proj₂ fs))) (fields-join21 (t₁ , t₂ , t₃ , c))

------------------------------------------------------------------------
-- §2 字段的编码；字的编码 = 四个字段编码的四元组
------------------------------------------------------------------------

FieldCodes : Set
FieldCodes = (Fin 729 × Fin 729 × Fin 729) × Fin 27

field-code₁ field-code₂ field-code₃ : Word₂₁ → Fin 729
field-code₁ w = trite→fin (tryte₁ w)
field-code₂ w = trite→fin (tryte₂ w)
field-code₃ w = trite→fin (tryte₃ w)

field-codeC : Word₂₁ → Fin 27
field-codeC w = vec→fin 3 (ctrl w)

fields→code : WordFields → FieldCodes
fields→code (t₁ , t₂ , t₃ , c) = (trite→fin t₁ , trite→fin t₂ , trite→fin t₃) , vec→fin 3 c

code→fields : FieldCodes → WordFields
code→fields ((k₁ , k₂ , k₃) , kc) =
  fin→trite k₁ , fin→trite k₂ , fin→trite k₃ , fin→vec 3 kc

code→fields-fields→code : ∀ fs → code→fields (fields→code fs) ≡ fs
code→fields-fields→code (t₁ , t₂ , t₃ , c) =
  cong₂ (λ t q → t , q) (fin→trite-trite→fin t₁)
    (cong₂ (λ t q → t , q) (fin→trite-trite→fin t₂)
      (cong₂ (λ t q → t , q) (fin→trite-trite→fin t₃) (fin→vec-vec→fin 3 c)))

fields→code-code→fields : ∀ k → fields→code (code→fields k) ≡ k
fields→code-code→fields ((k₁ , k₂ , k₃) , kc) =
  cong₂ (λ p q → p , q)
    (cong₂ (λ t q → t , q) (trite→fin-fin→trite k₁)
      (cong₂ (λ t q → t , q) (trite→fin-fin→trite k₂) (trite→fin-fin→trite k₃)))
    (vec→fin-fin→vec 3 kc)

word→code : Word₂₁ → FieldCodes
word→code w = fields→code (fields w)

code→word : FieldCodes → Word₂₁
code→word k = join21 (code→fields k)

-- ★★ 字 ↔ 字段编码：双射
code→word-word→code : ∀ w → code→word (word→code w) ≡ w
code→word-word→code w =
  trans (cong join21 (code→fields-fields→code (fields w))) (join21-fields w)

word→code-code→word : ∀ k → word→code (code→word k) ≡ k
word→code-code→word k =
  trans (cong fields→code (fields-join21 (code→fields k))) (fields→code-code→fields k)

------------------------------------------------------------------------
-- §3 每个 tryte 字段自己的 4+2 拆分；控制字段按 State27 读
------------------------------------------------------------------------

WordSplit : Set
WordSplit = ((State81 × State9) × (State81 × State9) × (State81 × State9)) × State27

-- 一个 tryte 字段：拆开再拼回去、拼上再拆回来
tryte-split-join : ∀ (t : Tryte₆) → fin→trite (join729 (split729 (trite→fin t))) ≡ t
tryte-split-join t =
  trans (cong (λ z → fin→trite z) (join-split729 (trite→fin t))) (fin→trite-trite→fin t)

tryte-join-split : ∀ s → split729 (trite→fin (fin→trite (join729 s))) ≡ s
tryte-join-split s =
  trans (cong (λ z → split729 z) (trite→fin-fin→trite (join729 s))) (split-join729 s)

word-split : Word₂₁ → WordSplit
word-split w =
  (split729 (field-code₁ w) , split729 (field-code₂ w) , split729 (field-code₃ w)) , toState27 (ctrl w)

word-join : WordSplit → Word₂₁
word-join ((s₁ , s₂ , s₃) , c) =
  join21 (fin→trite (join729 s₁) , fin→trite (join729 s₂) , fin→trite (join729 s₃) , toPath3 c)

-- ★★ 字 ↔ 三个「首 × 赞」+ 控制：往返
word-split-join : ∀ s → word-split (word-join s) ≡ s
word-split-join ((s₁ , s₂ , s₃) , c) =
  cong₂ (λ p q → p , q)
    (cong₂ (λ t q → t , q) first
      (cong₂ (λ t q → t , q) second third))
    (trans (cong toState27 (ctrl-join21 u₁ u₂ u₃ uc)) (toState27-toPath3 c))
  where
  u₁ = fin→trite (join729 s₁)
  u₂ = fin→trite (join729 s₂)
  u₃ = fin→trite (join729 s₃)
  uc = toPath3 c
  -- 三块各自是「拆开再拼回去」；u₁、u₂、u₃ 是针对 s₁、s₂、s₃ 的，所以不参数化
  first : split729 (trite→fin (tryte₁ (u₁ ++ u₂ ++ u₃ ++ uc))) ≡ s₁
  first = trans (cong (λ z → split729 (trite→fin z)) (tryte₁-join21 u₁ u₂ u₃ uc)) (tryte-join-split s₁)
  second : split729 (trite→fin (tryte₂ (u₁ ++ u₂ ++ u₃ ++ uc))) ≡ s₂
  second = trans (cong (λ z → split729 (trite→fin z)) (tryte₂-join21 u₁ u₂ u₃ uc)) (tryte-join-split s₂)
  third : split729 (trite→fin (tryte₃ (u₁ ++ u₂ ++ u₃ ++ uc))) ≡ s₃
  third = trans (cong (λ z → split729 (trite→fin z)) (tryte₃-join21 u₁ u₂ u₃ uc)) (tryte-join-split s₃)

word-join-split : ∀ w → word-join (word-split w) ≡ w
word-join-split w =
  trans (cong join21
    (cong₂ (λ t q → t , q) (tryte-split-join (tryte₁ w))
      (cong₂ (λ t q → t , q) (tryte-split-join (tryte₂ w))
        (cong₂ (λ t q → t , q) (tryte-split-join (tryte₃ w)) (toPath3-toState27 (ctrl w))))))
    (join21-fields w)

------------------------------------------------------------------------
-- §4 单个字段加 1，其余字段不动
------------------------------------------------------------------------

-- 控制字段加 1：3 位数字串上行波进位，最高位的进位丢掉（模 27 回绕）
incCtrl₃ : Ctrl₃ → Ctrl₃
incCtrl₃ c = proj₂ (ripple 3 c)

inc27 : Fin 27 → Fin 27
inc27 k = vec→fin 3 (incCtrl₃ (fin→vec 3 k))

inc₁ inc₂ inc₃ incCtrl : Word₂₁ → Word₂₁
inc₁ w = join21 (incTryte (tryte₁ w) , tryte₂ w , tryte₃ w , ctrl w)
inc₂ w = join21 (tryte₁ w , incTryte (tryte₂ w) , tryte₃ w , ctrl w)
inc₃ w = join21 (tryte₁ w , tryte₂ w , incTryte (tryte₃ w) , ctrl w)
incCtrl w = join21 (tryte₁ w , tryte₂ w , tryte₃ w , incCtrl₃ (ctrl w))

-- ★ 字段互不干扰：哪个字段加了 1，只有哪个字段变
fields-inc₁ : ∀ w → fields (inc₁ w) ≡ (incTryte (tryte₁ w) , tryte₂ w , tryte₃ w , ctrl w)
fields-inc₁ w =
  cong₂ (λ t q → t , q) (tryte₁-join21 (incTryte (tryte₁ w)) (tryte₂ w) (tryte₃ w) (ctrl w))
    (cong₂ (λ t q → t , q) (tryte₂-join21 (incTryte (tryte₁ w)) (tryte₂ w) (tryte₃ w) (ctrl w))
      (cong₂ (λ t q → t , q) (tryte₃-join21 (incTryte (tryte₁ w)) (tryte₂ w) (tryte₃ w) (ctrl w)) (ctrl-join21 (incTryte (tryte₁ w)) (tryte₂ w) (tryte₃ w) (ctrl w))))

fields-inc₂ : ∀ w → fields (inc₂ w) ≡ (tryte₁ w , incTryte (tryte₂ w) , tryte₃ w , ctrl w)
fields-inc₂ w =
  cong₂ (λ t q → t , q) (tryte₁-join21 (tryte₁ w) (incTryte (tryte₂ w)) (tryte₃ w) (ctrl w))
    (cong₂ (λ t q → t , q) (tryte₂-join21 (tryte₁ w) (incTryte (tryte₂ w)) (tryte₃ w) (ctrl w))
      (cong₂ (λ t q → t , q) (tryte₃-join21 (tryte₁ w) (incTryte (tryte₂ w)) (tryte₃ w) (ctrl w)) (ctrl-join21 (tryte₁ w) (incTryte (tryte₂ w)) (tryte₃ w) (ctrl w))))

fields-inc₃ : ∀ w → fields (inc₃ w) ≡ (tryte₁ w , tryte₂ w , incTryte (tryte₃ w) , ctrl w)
fields-inc₃ w =
  cong₂ (λ t q → t , q) (tryte₁-join21 (tryte₁ w) (tryte₂ w) (incTryte (tryte₃ w)) (ctrl w))
    (cong₂ (λ t q → t , q) (tryte₂-join21 (tryte₁ w) (tryte₂ w) (incTryte (tryte₃ w)) (ctrl w))
      (cong₂ (λ t q → t , q) (tryte₃-join21 (tryte₁ w) (tryte₂ w) (incTryte (tryte₃ w)) (ctrl w)) (ctrl-join21 (tryte₁ w) (tryte₂ w) (incTryte (tryte₃ w)) (ctrl w))))

fields-incCtrl : ∀ w → fields (incCtrl w) ≡ (tryte₁ w , tryte₂ w , tryte₃ w , incCtrl₃ (ctrl w))
fields-incCtrl w =
  cong₂ (λ t q → t , q) (tryte₁-join21 (tryte₁ w) (tryte₂ w) (tryte₃ w) (incCtrl₃ (ctrl w)))
    (cong₂ (λ t q → t , q) (tryte₂-join21 (tryte₁ w) (tryte₂ w) (tryte₃ w) (incCtrl₃ (ctrl w)))
      (cong₂ (λ t q → t , q) (tryte₃-join21 (tryte₁ w) (tryte₂ w) (tryte₃ w) (incCtrl₃ (ctrl w))) (ctrl-join21 (tryte₁ w) (tryte₂ w) (tryte₃ w) (incCtrl₃ (ctrl w)))))

------------------------------------------------------------------------
-- §5 整字的位置读数 = 各字段读数按字段宽度合成
------------------------------------------------------------------------

-- ★★ TernaryTrie4.lin-split 用三次。符号陈述：3^15、3^9、3^3 在这里是项，不在内核里求值
lin21-split : ∀ (t₁ t₂ t₃ : Tryte₆) (c : Ctrl₃) →
              lin 21 (t₁ ++ t₂ ++ t₃ ++ c) ≡
              lin 6 t₁ * 3 ^ 15 + (lin 6 t₂ * 3 ^ 9 + (lin 6 t₃ * 3 ^ 3 + lin 3 c))
lin21-split t₁ t₂ t₃ c =
  trans (lin-split 6 15 t₁ (t₂ ++ t₃ ++ c))
    (trans (cong (λ z → lin 6 t₁ * 3 ^ 15 + z) (lin-split 6 9 t₂ (t₃ ++ c)))
           (cong (λ z → lin 6 t₁ * 3 ^ 15 + (lin 6 t₂ * 3 ^ 9 + z)) (lin-split 6 3 t₃ c)))

-- ★★ 用字段编码的读数写出来
lin21-fields : ∀ w →
  lin 21 w ≡ toℕ (field-code₁ w) * 3 ^ 15 + (toℕ (field-code₂ w) * 3 ^ 9 + (toℕ (field-code₃ w) * 3 ^ 3 + toℕ (field-codeC w)))
lin21-fields w =
  trans (sym (cong (λ z → lin 21 z) (join21-fields w)))
    (trans (lin21-split (tryte₁ w) (tryte₂ w) (tryte₃ w) (ctrl w))
      (cong₂ (λ a b → a * 3 ^ 15 + b)
        (sym (toℕ-trite→fin (tryte₁ w)))
        (cong₂ (λ a b → a * 3 ^ 9 + b)
          (sym (toℕ-trite→fin (tryte₂ w)))
          (cong₂ (λ a b → a * 3 ^ 3 + b)
            (sym (toℕ-trite→fin (tryte₃ w)))
            (sym (toℕ-vec→fin 3 (ctrl w)))))))

------------------------------------------------------------------------
-- §6 整字作为一个 Fin (3^21)：类型与往返都没问题，只是不能在内核里取具体的值
------------------------------------------------------------------------

-- 往返与「编码 = 位置读数」都是 Tryte729Split 里对任意长度证的引理取 n = 21；这里不求任何具体的值
-- （取值的代价见模块头：k = 14 的全 2 串就要 3.34 GiB）。
WordFin : Set
WordFin = Fin (3 ^ 21)

word→fin : Word₂₁ → WordFin
word→fin = vec→fin 21

fin→word : WordFin → Word₂₁
fin→word = fin→vec 21

-- ★ 往返
fin→word-word→fin : ∀ w → fin→word (word→fin w) ≡ w
fin→word-word→fin = fin→vec-vec→fin 21

word→fin-fin→word : ∀ k → word→fin (fin→word k) ≡ k
word→fin-fin→word = vec→fin-fin→vec 21

-- ★ 编码的数值就是位置读数；lin21-fields 再说这个读数 = 各字段读数的合成
toℕ-word→fin : ∀ w → toℕ (word→fin w) ≡ lin 21 w
toℕ-word→fin = toℕ-vec→fin 21
