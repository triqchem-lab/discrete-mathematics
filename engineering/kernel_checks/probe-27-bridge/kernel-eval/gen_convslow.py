# -*- coding: utf-8 -*-
"""内核转换慢路径：最小复现的整格（2026-12-16）。

把 15 个变体各写成一个单文件探针（每个只含一条要检验的转换）。慢的格子 45 秒内跑不完，
所以每个都要带超时、一次只跑一个 Agda 进程；有效读数 = rc=0 且没有报错行，或 rc=142（超时）且
日志里只有探针自己一行 Checking。退出码 42 一律是文件有错，不是读数。

    python3 -I engineering/kernel_checks/probe-27-bridge/kernel-eval/gen_convslow.py <输出目录>
    for k in V5 V6 V7 V8 V9 V10 V11 W1 W2 G1 G2 H1 H2 V1 V3; do
      perl -e 'alarm shift; exec @ARGV' 45 agda --no-write-interfaces -i src -i <输出目录> <输出目录>/$k.agda; done

各格的含义与 2026-12-16 的读数见 README「kernel-eval」一节。手写的两份 ConvSlowOk.agda / ConvSlowSlow.agda
只含结论用到的格（V6 / V7 / V8 与 V5），不依赖这个生成器。
"""
import os
import sys

assert len(sys.argv) == 2, "用法：gen_convslow.py <输出目录>"
D = sys.argv[1].rstrip("/") + "/"
os.makedirs(D, exist_ok=True)

HEAD = """{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- 探针变体（不进库）：{desc}
module {name} where

open import Data.Bool using (Bool; true; _∧_; not)
open import Data.Bool.ListAction using (all)
open import Data.Fin using (Fin) renaming (zero to fzero)
open import Data.List using (List; []; _∷_; lookup; map)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Sovereign.Base.Trit using (T₀; T₁; T₂)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Logic.OrbitCount27 using (mk)
open import Sovereign.Logic.F27Copies using (Trip3; all-trit; all-trip; mat≡ᵇ; sep-distinct; span-par; span-distinct?; _≡ₜᵇ_)
"""

TABLE = """
tbl : List (Mat₃ × Mat₃)
tbl =
  ((mk T₀ T₀ T₁ T₀ T₁ T₁ T₁ T₁ T₀) , (mk T₁ T₁ T₀ T₁ T₂ T₁ T₀ T₁ T₂)) ∷
  ((mk T₀ T₀ T₁ T₀ T₁ T₁ T₁ T₁ T₁) , (mk T₁ T₁ T₁ T₁ T₂ T₂ T₁ T₂ T₀)) ∷ []

ent : Fin 2 → Mat₃ × Mat₃
ent k = lookup tbl k

r₁ : Fin 2 → Mat₃
r₁ k = proj₁ (ent k)
"""

R = """
r₁ : (Fin 2 → Mat₃ × Mat₃) → Fin 2 → Mat₃
r₁ q k = proj₁ (q k)

r₂ : (Fin 2 → Mat₃ × Mat₃) → Fin 2 → Mat₃
r₂ q k = proj₂ (q k)
"""

Q = "module Body (q : Fin 2 → Mat₃ × Mat₃)\n            (H : ∀ k → "


def cell(a, b, c, d, fn="span-distinct?"):
    """假设的两个参数 (a b)、目标的两个参数 (c d)，各是 u₁ / u₂ / r₁ / r₂。"""
    u = {"u₁": "(proj₁ (q k))", "u₂": "(proj₂ (q k))", "r₁": "(r₁ q k)", "r₂": "(r₂ q k)"}
    return Q + "%s %s %s ≡ true) where\n  t : ∀ k → %s %s %s ≡ true\n  t = H\n" % (
        fn, u[a], u[b], fn, u[c], u[d])


VARIANTS = {
    "V1": ("表；假设用模块参数；只有 V5 那一格", TABLE + """
module Body (H : ∀ k → span-distinct? (proj₁ (ent k)) (proj₂ (ent k)) ≡ true) where
  t : ∀ k → span-distinct? (r₁ k) (proj₂ (ent k)) ≡ true
  t = H
"""),
    "V3": ("表；假设用 postulate；只有 V5 那一格", TABLE + """
postulate p : ∀ k → span-distinct? (proj₁ (ent k)) (proj₂ (ent k)) ≡ true

t : ∀ k → span-distinct? (r₁ k) (proj₂ (ent k)) ≡ true
t = p
"""),
    "V5": ("L (u₁ u₂) → R (r₁ u₂)", R + cell("u₁", "u₂", "r₁", "u₂")),
    "V6": ("L (u₁ u₂) → R (u₁ r₂)", R + cell("u₁", "u₂", "u₁", "r₂")),
    "V7": ("L (r₁ r₂) → R (r₁ u₂)", R + cell("r₁", "r₂", "r₁", "u₂")),
    "V9": ("L (r₁ r₂) → R (u₁ r₂)", R + cell("r₁", "r₂", "u₁", "r₂")),
    "V10": ("L (u₁ u₂) → R (r₁ r₂)", R + cell("u₁", "u₂", "r₁", "r₂")),
    "V11": ("L (r₁ r₂) → R (u₁ u₂)", R + cell("r₁", "r₂", "u₁", "u₂")),
    "V8": ("mat≡ᵇ：L (u₁ u₂) → R (r₁ r₂)", R + cell("u₁", "u₂", "r₁", "r₂", "mat≡ᵇ")),
}

SWAP = R + """
sd-swap : Mat₃ → Mat₃ → Bool
sd-swap N N2 = span-distinct? N2 N

"""
# 区分「参数位置特殊」与「proj₁ 那一对特殊」：经 sd-swap，N 落在 span-distinct? 的第二个参数上
VARIANTS["W1"] = ("经 sd-swap：proj₁ 那一对不同（位置：第一个参数 → span-distinct? 的第二个）", SWAP + cell("u₁", "u₂", "r₁", "u₂", "sd-swap"))
VARIANTS["W2"] = ("经 sd-swap：proj₂ 那一对不同（位置：第二个参数 → span-distinct? 的第一个）", SWAP + cell("u₁", "u₂", "u₁", "r₂", "sd-swap"))

G = R + """
all-pos : List (Fin 3 × Fin 3)
all-pos = (fzero , fzero) ∷ []

-- 同类型的小函数：只有一个位置；对变量 N、N2 卡住
g : Mat₃ → Mat₃ → Bool
g N N2 = all (λ s → (span-par N N2 s fzero fzero) ≡ₜᵇ T₀) all-trip

-- 只留一层键的 sep-distinct
h : Mat₃ → Mat₃ → Bool
h N N2 = sep-distinct (map (λ p s → span-par N N2 s (proj₁ p) (proj₂ p)) all-pos) all-trip

"""
VARIANTS["G1"] = ("自定义 g：第一个参数不同", G + cell("u₁", "u₂", "r₁", "u₂", "g"))
VARIANTS["G2"] = ("自定义 g：第二个参数不同", G + cell("u₁", "u₂", "u₁", "r₂", "g"))
VARIANTS["H1"] = ("只留一层键的 sep-distinct：第一个参数不同", G + cell("u₁", "u₂", "r₁", "u₂", "h"))
VARIANTS["H2"] = ("只留一层键的 sep-distinct：两个参数都不同", G + cell("u₁", "u₂", "r₁", "r₂", "h"))

for name, (desc, body) in VARIANTS.items():
    s = HEAD.replace("{desc}", desc).replace("{name}", name) + body
    assert "IDXTABLE" not in s and s.count('"""') == 0 and s.count("idxtbl") == 0
    open(D + name + ".agda", "w", encoding="utf-8").write(s)
    print("written", name, desc)
