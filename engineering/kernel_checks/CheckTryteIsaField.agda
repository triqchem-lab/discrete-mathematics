{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- | CheckTryteIsaField —— Logic.TryteIsaField / Logic.TryteIsaFieldTable 的独立检查件
--
-- 【机器生成，勿手改】由 engineering/kernel_checks/probe-tryte729/gen_trytefield.py 生成（--write-check）。
-- §1 把两个模块的每一条顶层签名重述一遍（chk-名字：类型逐字取自模块源文件）——名字存在，且类型与模块里的一致；
-- §2 是内核直接归约的实例，数值由同一脚本的 Python 镜像算出（不是手打）：字段码 100、242、728、控制 19 的一个字。
-- 3^21 个字没法全枚举：Python 对账用结构化样本，全称结论在模块里证完，这里不重证。
-- lin21-split / lin21-fields / word→fin 只引用不取值：实测用 vec→fin 取一个 14 位全 2 串的编码就要 3.3 GB（模块头 §6 之前那段），
-- 21 位取不动；能取值的是各字段的编码（实例都落在字段上）。
-- 负控制在 probe-tryte729/neg/（neg_control.sh）。本文件只做检查，不新增 postulate / hole / REWRITE 规则。
module CheckTryteIsaField where

open import Data.Nat using (suc; _+_; _*_; _^_; _%_)
open import Data.Fin using (Fin; toℕ) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_,_)
open import Data.Vec using ([]; _∷_; _++_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (T₀; T₁; T₂)
open import Sovereign.Logic.Tryte729Split
  using (Tryte₆; vec→fin; trite→fin; fin→trite; lin; split729; join729; inc729; incTryte)
open import Sovereign.Logic.TryteIsaField
open import Sovereign.Logic.TryteIsaFieldTable

-- ===== §1a Logic.TryteIsaField：53 条顶层签名 =====

chk-Word₂₁ : Set
chk-Word₂₁ = Word₂₁

chk-Ctrl₃ : Set
chk-Ctrl₃ = Ctrl₃

chk-WordFields : Set
chk-WordFields = WordFields

chk-tryte₁ : Word₂₁ → Tryte₆
chk-tryte₁ = tryte₁

chk-tryte₂ : Word₂₁ → Tryte₆
chk-tryte₂ = tryte₂

chk-tryte₃ : Word₂₁ → Tryte₆
chk-tryte₃ = tryte₃

chk-ctrl : Word₂₁ → Ctrl₃
chk-ctrl = ctrl

chk-fields : Word₂₁ → WordFields
chk-fields = fields

chk-join21 : WordFields → Word₂₁
chk-join21 = join21

chk-fields-join21 : ∀ fs → fields (join21 fs) ≡ fs
chk-fields-join21 = fields-join21

chk-join21-fields : ∀ w → join21 (fields w) ≡ w
chk-join21-fields = join21-fields

chk-tryte₁-join21 : ∀ (t₁ t₂ t₃ : Tryte₆) (c : Ctrl₃) → tryte₁ (t₁ ++ t₂ ++ t₃ ++ c) ≡ t₁
chk-tryte₁-join21 = tryte₁-join21

chk-tryte₂-join21 : ∀ (t₁ t₂ t₃ : Tryte₆) (c : Ctrl₃) → tryte₂ (t₁ ++ t₂ ++ t₃ ++ c) ≡ t₂
chk-tryte₂-join21 = tryte₂-join21

chk-tryte₃-join21 : ∀ (t₁ t₂ t₃ : Tryte₆) (c : Ctrl₃) → tryte₃ (t₁ ++ t₂ ++ t₃ ++ c) ≡ t₃
chk-tryte₃-join21 = tryte₃-join21

chk-ctrl-join21 : ∀ (t₁ t₂ t₃ : Tryte₆) (c : Ctrl₃) → ctrl (t₁ ++ t₂ ++ t₃ ++ c) ≡ c
chk-ctrl-join21 = ctrl-join21

chk-FieldCodes : Set
chk-FieldCodes = FieldCodes

chk-field-code₁ : Word₂₁ → Fin 729
chk-field-code₁ = field-code₁

chk-field-code₂ : Word₂₁ → Fin 729
chk-field-code₂ = field-code₂

chk-field-code₃ : Word₂₁ → Fin 729
chk-field-code₃ = field-code₃

chk-field-codeC : Word₂₁ → Fin 27
chk-field-codeC = field-codeC

chk-fields→code : WordFields → FieldCodes
chk-fields→code = fields→code

chk-code→fields : FieldCodes → WordFields
chk-code→fields = code→fields

chk-code→fields-fields→code : ∀ fs → code→fields (fields→code fs) ≡ fs
chk-code→fields-fields→code = code→fields-fields→code

chk-fields→code-code→fields : ∀ k → fields→code (code→fields k) ≡ k
chk-fields→code-code→fields = fields→code-code→fields

chk-word→code : Word₂₁ → FieldCodes
chk-word→code = word→code

chk-code→word : FieldCodes → Word₂₁
chk-code→word = code→word

chk-code→word-word→code : ∀ w → code→word (word→code w) ≡ w
chk-code→word-word→code = code→word-word→code

chk-word→code-code→word : ∀ k → word→code (code→word k) ≡ k
chk-word→code-code→word = word→code-code→word

chk-WordSplit : Set
chk-WordSplit = WordSplit

chk-tryte-split-join : ∀ (t : Tryte₆) → fin→trite (join729 (split729 (trite→fin t))) ≡ t
chk-tryte-split-join = tryte-split-join

chk-tryte-join-split : ∀ s → split729 (trite→fin (fin→trite (join729 s))) ≡ s
chk-tryte-join-split = tryte-join-split

chk-word-split : Word₂₁ → WordSplit
chk-word-split = word-split

chk-word-join : WordSplit → Word₂₁
chk-word-join = word-join

chk-word-split-join : ∀ s → word-split (word-join s) ≡ s
chk-word-split-join = word-split-join

chk-word-join-split : ∀ w → word-join (word-split w) ≡ w
chk-word-join-split = word-join-split

chk-incCtrl₃ : Ctrl₃ → Ctrl₃
chk-incCtrl₃ = incCtrl₃

chk-inc27 : Fin 27 → Fin 27
chk-inc27 = inc27

chk-inc₁ : Word₂₁ → Word₂₁
chk-inc₁ = inc₁

chk-inc₂ : Word₂₁ → Word₂₁
chk-inc₂ = inc₂

chk-inc₃ : Word₂₁ → Word₂₁
chk-inc₃ = inc₃

chk-incCtrl : Word₂₁ → Word₂₁
chk-incCtrl = incCtrl

chk-fields-inc₁ : ∀ w → fields (inc₁ w) ≡ (incTryte (tryte₁ w) , tryte₂ w , tryte₃ w , ctrl w)
chk-fields-inc₁ = fields-inc₁

chk-fields-inc₂ : ∀ w → fields (inc₂ w) ≡ (tryte₁ w , incTryte (tryte₂ w) , tryte₃ w , ctrl w)
chk-fields-inc₂ = fields-inc₂

chk-fields-inc₃ : ∀ w → fields (inc₃ w) ≡ (tryte₁ w , tryte₂ w , incTryte (tryte₃ w) , ctrl w)
chk-fields-inc₃ = fields-inc₃

chk-fields-incCtrl : ∀ w → fields (incCtrl w) ≡ (tryte₁ w , tryte₂ w , tryte₃ w , incCtrl₃ (ctrl w))
chk-fields-incCtrl = fields-incCtrl

chk-lin21-split : ∀ (t₁ t₂ t₃ : Tryte₆) (c : Ctrl₃) → lin 21 (t₁ ++ t₂ ++ t₃ ++ c) ≡ lin 6 t₁ * 3 ^ 15 + (lin 6 t₂ * 3 ^ 9 + (lin 6 t₃ * 3 ^ 3 + lin 3 c))
chk-lin21-split = lin21-split

chk-lin21-fields : ∀ w → lin 21 w ≡ toℕ (field-code₁ w) * 3 ^ 15 + (toℕ (field-code₂ w) * 3 ^ 9 + (toℕ (field-code₃ w) * 3 ^ 3 + toℕ (field-codeC w)))
chk-lin21-fields = lin21-fields

chk-WordFin : Set
chk-WordFin = WordFin

chk-word→fin : Word₂₁ → WordFin
chk-word→fin = word→fin

chk-fin→word : WordFin → Word₂₁
chk-fin→word = fin→word

chk-fin→word-word→fin : ∀ w → fin→word (word→fin w) ≡ w
chk-fin→word-word→fin = fin→word-word→fin

chk-word→fin-fin→word : ∀ k → word→fin (fin→word k) ≡ k
chk-word→fin-fin→word = word→fin-fin→word

chk-toℕ-word→fin : ∀ w → toℕ (word→fin w) ≡ lin 21 w
chk-toℕ-word→fin = toℕ-word→fin


-- ===== §1b Logic.TryteIsaFieldTable：23 条顶层签名 =====

chk-inc27-toℕ : ∀ c → toℕ (inc27 (vec→fin 3 c)) ≡ suc (toℕ (vec→fin 3 c)) % 27
chk-inc27-toℕ = inc27-toℕ

chk-inc27-toℕᶠ : ∀ k → toℕ (inc27 k) ≡ suc (toℕ k) % 27
chk-inc27-toℕᶠ = inc27-toℕᶠ

chk-inc27-vec : ∀ c → inc27 (vec→fin 3 c) ≡ vec→fin 3 (incCtrl₃ c)
chk-inc27-vec = inc27-vec

chk-field-code₁-inc₁ : ∀ w → field-code₁ (inc₁ w) ≡ inc729 (field-code₁ w)
chk-field-code₁-inc₁ = field-code₁-inc₁

chk-field-code₂-inc₁ : ∀ w → field-code₂ (inc₁ w) ≡ field-code₂ w
chk-field-code₂-inc₁ = field-code₂-inc₁

chk-field-code₃-inc₁ : ∀ w → field-code₃ (inc₁ w) ≡ field-code₃ w
chk-field-code₃-inc₁ = field-code₃-inc₁

chk-field-codeC-inc₁ : ∀ w → field-codeC (inc₁ w) ≡ field-codeC w
chk-field-codeC-inc₁ = field-codeC-inc₁

chk-field-code₁-inc₂ : ∀ w → field-code₁ (inc₂ w) ≡ field-code₁ w
chk-field-code₁-inc₂ = field-code₁-inc₂

chk-field-code₂-inc₂ : ∀ w → field-code₂ (inc₂ w) ≡ inc729 (field-code₂ w)
chk-field-code₂-inc₂ = field-code₂-inc₂

chk-field-code₃-inc₂ : ∀ w → field-code₃ (inc₂ w) ≡ field-code₃ w
chk-field-code₃-inc₂ = field-code₃-inc₂

chk-field-codeC-inc₂ : ∀ w → field-codeC (inc₂ w) ≡ field-codeC w
chk-field-codeC-inc₂ = field-codeC-inc₂

chk-field-code₁-inc₃ : ∀ w → field-code₁ (inc₃ w) ≡ field-code₁ w
chk-field-code₁-inc₃ = field-code₁-inc₃

chk-field-code₂-inc₃ : ∀ w → field-code₂ (inc₃ w) ≡ field-code₂ w
chk-field-code₂-inc₃ = field-code₂-inc₃

chk-field-code₃-inc₃ : ∀ w → field-code₃ (inc₃ w) ≡ inc729 (field-code₃ w)
chk-field-code₃-inc₃ = field-code₃-inc₃

chk-field-codeC-inc₃ : ∀ w → field-codeC (inc₃ w) ≡ field-codeC w
chk-field-codeC-inc₃ = field-codeC-inc₃

chk-field-code₁-incCtrl : ∀ w → field-code₁ (incCtrl w) ≡ field-code₁ w
chk-field-code₁-incCtrl = field-code₁-incCtrl

chk-field-code₂-incCtrl : ∀ w → field-code₂ (incCtrl w) ≡ field-code₂ w
chk-field-code₂-incCtrl = field-code₂-incCtrl

chk-field-code₃-incCtrl : ∀ w → field-code₃ (incCtrl w) ≡ field-code₃ w
chk-field-code₃-incCtrl = field-code₃-incCtrl

chk-field-codeC-incCtrl : ∀ w → field-codeC (incCtrl w) ≡ inc27 (field-codeC w)
chk-field-codeC-incCtrl = field-codeC-incCtrl

chk-inc₁-toℕ : ∀ w → toℕ (field-code₁ (inc₁ w)) ≡ suc (toℕ (field-code₁ w)) % 729
chk-inc₁-toℕ = inc₁-toℕ

chk-inc₂-toℕ : ∀ w → toℕ (field-code₂ (inc₂ w)) ≡ suc (toℕ (field-code₂ w)) % 729
chk-inc₂-toℕ = inc₂-toℕ

chk-inc₃-toℕ : ∀ w → toℕ (field-code₃ (inc₃ w)) ≡ suc (toℕ (field-code₃ w)) % 729
chk-inc₃-toℕ = inc₃-toℕ

chk-incCtrl-toℕ : ∀ w → toℕ (field-codeC (incCtrl w)) ≡ suc (toℕ (field-codeC w)) % 27
chk-incCtrl-toℕ = incCtrl-toℕ


-- ===== §0 两个字：w0 的字段码是 100、242、728，控制是 19；w222 全 2 =====
w0 : Word₂₁
w0 = T₀ ∷ T₁ ∷ T₀ ∷ T₂ ∷ T₀ ∷ T₁ ∷ T₀ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₀ ∷ T₁ ∷ []

w222 : Word₂₁
w222 = T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ []

k0 : FieldCodes
k0 = ((trite→fin (T₀ ∷ T₁ ∷ T₀ ∷ T₂ ∷ T₀ ∷ T₁ ∷ []) , trite→fin (T₀ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ []) , trite→fin (T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ [])) , vec→fin 3 (T₂ ∷ T₀ ∷ T₁ ∷ []))

s0 : WordSplit
s0 = ((((fzero , (fsuc fzero , fzero , fsuc (fsuc fzero))) , (fzero , fsuc fzero)) , ((fzero , (fsuc (fsuc fzero) , fsuc (fsuc fzero) , fsuc (fsuc fzero))) , (fsuc (fsuc fzero) , fsuc (fsuc fzero))) , ((fsuc (fsuc fzero) , (fsuc (fsuc fzero) , fsuc (fsuc fzero) , fsuc (fsuc fzero))) , (fsuc (fsuc fzero) , fsuc (fsuc fzero)))) , (fsuc (fsuc fzero) , fzero , fsuc fzero))

-- ===== §2a 字与它的四个字段 =====
inst-tryte₁-w0 : tryte₁ w0 ≡ (T₀ ∷ T₁ ∷ T₀ ∷ T₂ ∷ T₀ ∷ T₁ ∷ [])
inst-tryte₁-w0 = refl

inst-tryte₂-w0 : tryte₂ w0 ≡ (T₀ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ [])
inst-tryte₂-w0 = refl

inst-tryte₃-w0 : tryte₃ w0 ≡ (T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ [])
inst-tryte₃-w0 = refl

inst-ctrl-w0 : ctrl w0 ≡ (T₂ ∷ T₀ ∷ T₁ ∷ [])
inst-ctrl-w0 = refl

inst-fields-w0 : fields w0 ≡ ((T₀ ∷ T₁ ∷ T₀ ∷ T₂ ∷ T₀ ∷ T₁ ∷ []) , (T₀ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ []) , (T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ []) , (T₂ ∷ T₀ ∷ T₁ ∷ []))
inst-fields-w0 = refl

inst-join21-w0 : join21 (fields w0) ≡ w0
inst-join21-w0 = refl

inst-tryte₂-join21 : tryte₂ (join21 (fields w0)) ≡ (T₀ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ [])
inst-tryte₂-join21 = refl

-- ===== §2b 字段的编码 =====
inst-toℕ-field-code₁ : toℕ (field-code₁ w0) ≡ 100
inst-toℕ-field-code₁ = refl

inst-toℕ-field-code₂ : toℕ (field-code₂ w0) ≡ 242
inst-toℕ-field-code₂ = refl

inst-toℕ-field-code₃ : toℕ (field-code₃ w0) ≡ 728
inst-toℕ-field-code₃ = refl

inst-toℕ-field-codeC : toℕ (field-codeC w0) ≡ 19
inst-toℕ-field-codeC = refl

inst-code→word-w0 : code→word (word→code w0) ≡ w0
inst-code→word-w0 = refl

inst-word→code-k0 : word→code (code→word k0) ≡ k0
inst-word→code-k0 = refl

-- ===== §2c 三个「首 × 赞」+ 控制 =====
inst-word-split-w0 : word-split w0 ≡ ((((fzero , (fsuc fzero , fzero , fsuc (fsuc fzero))) , (fzero , fsuc fzero)) , ((fzero , (fsuc (fsuc fzero) , fsuc (fsuc fzero) , fsuc (fsuc fzero))) , (fsuc (fsuc fzero) , fsuc (fsuc fzero))) , ((fsuc (fsuc fzero) , (fsuc (fsuc fzero) , fsuc (fsuc fzero) , fsuc (fsuc fzero))) , (fsuc (fsuc fzero) , fsuc (fsuc fzero)))) , (fsuc (fsuc fzero) , fzero , fsuc fzero))
inst-word-split-w0 = refl

inst-word-join-w0 : word-join (word-split w0) ≡ w0
inst-word-join-w0 = refl

inst-word-split-join : word-split (word-join s0) ≡ s0
inst-word-split-join = refl

-- ===== §2d 单个字段加 1：变的只是自己那个字段 =====
inst-inc₁-w0 : inc₁ w0 ≡ (T₀ ∷ T₁ ∷ T₀ ∷ T₂ ∷ T₀ ∷ T₂ ∷ T₀ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₀ ∷ T₁ ∷ [])
inst-inc₁-w0 = refl

inst-toℕ-field-code₁-inc₁ : toℕ (field-code₁ (inc₁ w0)) ≡ 101
inst-toℕ-field-code₁-inc₁ = refl

inst-inc₂-w0 : inc₂ w0 ≡ (T₀ ∷ T₁ ∷ T₀ ∷ T₂ ∷ T₀ ∷ T₁ ∷ T₁ ∷ T₀ ∷ T₀ ∷ T₀ ∷ T₀ ∷ T₀ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₀ ∷ T₁ ∷ [])
inst-inc₂-w0 = refl

inst-toℕ-field-code₂-inc₂ : toℕ (field-code₂ (inc₂ w0)) ≡ 243
inst-toℕ-field-code₂-inc₂ = refl

inst-inc₃-w0 : inc₃ w0 ≡ (T₀ ∷ T₁ ∷ T₀ ∷ T₂ ∷ T₀ ∷ T₁ ∷ T₀ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₀ ∷ T₀ ∷ T₀ ∷ T₀ ∷ T₀ ∷ T₀ ∷ T₂ ∷ T₀ ∷ T₁ ∷ [])
inst-inc₃-w0 = refl

inst-toℕ-field-code₃-inc₃ : toℕ (field-code₃ (inc₃ w0)) ≡ 0
inst-toℕ-field-code₃-inc₃ = refl

inst-incCtrl-w0 : incCtrl w0 ≡ (T₀ ∷ T₁ ∷ T₀ ∷ T₂ ∷ T₀ ∷ T₁ ∷ T₀ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₂ ∷ T₀ ∷ T₂ ∷ [])
inst-incCtrl-w0 = refl

inst-toℕ-field-codeC-incCtrl : toℕ (field-codeC (incCtrl w0)) ≡ 20
inst-toℕ-field-codeC-incCtrl = refl

inst-inc₁-keeps-tryte₂ : tryte₂ (inc₁ w0) ≡ tryte₂ w0
inst-inc₁-keeps-tryte₂ = refl

inst-incCtrl-keeps-tryte₁ : tryte₁ (incCtrl w0) ≡ tryte₁ w0
inst-incCtrl-keeps-tryte₁ = refl

inst-incCtrl-wrap : ctrl (incCtrl w222) ≡ (T₀ ∷ T₀ ∷ T₀ ∷ [])
inst-incCtrl-wrap = refl

inst-inc27-wrap : toℕ (inc27 (vec→fin 3 (T₂ ∷ T₂ ∷ T₂ ∷ []))) ≡ 0
inst-inc27-wrap = refl

inst-inc27-mid : toℕ (inc27 (vec→fin 3 (T₀ ∷ T₁ ∷ T₁ ∷ []))) ≡ 5
inst-inc27-mid = refl

