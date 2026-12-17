#!/usr/bin/env python3
"""探针：Fin (3^k) 在内核里能走多远（2026-12-17 实测，Logic.TryteIsaField 模块头的依据）。

ℕ 是一进制的，但「提到一个大 Fin」和「把一个具体的值算出来」是两回事。四种件，每种按 k 由小到大各跑一次
（一次只跑一个 Agda 进程；+RTS -M6g；每个 240 秒上限）：
  A  f : Fin (3 ^ k) → Fin <数字>          两边类型要做转换检查
  C  f : Fin (3 ^ k) → Fin (3 ^ k)         只是「提到」这个类型，两边逐字相同
  D  toℕ (vf k <全 2 的串>) ≡ <3^k − 1>     取一个具体的值的读数；vf 是探针里按 combine 写的位置编码
  E  toℕ (vec→fin k <全 2 的串>) ≡ <3^k − 1>  同上，用库里的 Logic.Tryte729Split.vec→fin / lin（检查件里写实例就是这个样子）
读数：墙钟时间、峰值常驻内存（/usr/bin/time -l，按 GiB = 2³⁰ 字节计）、结果（ok / heap overflow / timeout / 其他错误）。
「其他错误」会打印 Agda 的第一行报错——那不是读数，是件本身没写对。一个系列里第一次不 ok 就停。

2026-12-17 的读数（macOS 16 GB，测量时 swap 占用约 8 GB，Agda 2.9.0-nightly；内存按 GiB 计）：
  A  k = 12 / 14 / 15 / 16 / 17 / 19 / 21   全部 ok，1.6–1.7 秒，峰值 0.47 GiB
  C  k = 21                                ok，1.6 秒，峰值 0.47 GiB
  D  k = 10  ok 1.7 秒 / 0.51 GB；k = 13  ok 4.3 秒 / 1.20 GB；k = 16  heap overflow（77 秒）
  E  k = 12  ok 3.0 秒 / 0.82 GB；k = 13  ok 4.5 秒 / 1.31 GB；k = 14  ok 10.4 秒 / 3.34 GB
结论（只对这些读数负责）：类型不是瓶颈；取值大约每多一位 ×3，14 位就要 3.3 GB，21 位是 14 位的 2187 倍。
用法（仓库根目录）：python3 -I engineering/kernel_checks/probe-tryte729/feas_probe.py [A] [C] [D] [E]
Agda 取 $SOVEREIGN_AGDA，没有则 ~/.local/bin/agda；探针件写到一个临时目录。
"""

import os
import re
import subprocess
import sys
import time

import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, "..", "..", "..")
AGDA = os.environ.get("SOVEREIGN_AGDA", os.path.expanduser("~/.local/bin/agda"))
D = tempfile.mkdtemp(prefix="sovereign-feas-")
TIMEOUT = 240
KS = {"A": (12, 14, 16, 17, 19, 21), "C": (21,), "D": (10, 13, 16), "E": (12, 13, 14)}

HEAD = """{-# OPTIONS --cubical #-}
module @MOD@ where

open import Data.Nat using (ℕ; suc; _^_)
open import Data.Fin using (Fin; toℕ; combine) renaming (zero to fzero; suc to fsuc)
open import Data.Vec using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

"""

TPL = {
    "A": "f : Fin (3 ^ @K@) → Fin @N@\nf x = x\n",
    "C": "f : Fin (3 ^ @K@) → Fin (3 ^ @K@)\nf x = x\n",
    "E": """w : Vec (Trit) @K@
w = @VEC@

inst : toℕ (vec→fin @K@ w) ≡ @N1@
inst = refl

inst-lin : lin @K@ w ≡ @N1@
inst-lin = refl
""",
    "D": """vf : ∀ n → Vec (Fin 3) n → Fin (3 ^ n)
vf zero [] = fzero
vf (suc n) (x ∷ xs) = combine x (vf n xs)

two : Fin 3
two = fsuc (fsuc fzero)

w : Vec (Fin 3) @K@
w = @VEC@

inst : toℕ (vf @K@ w) ≡ @N1@
inst = refl
""",
}

for kind in (sys.argv[1:] or ["A", "C", "D", "E"]):
    for k in KS[kind]:
        n = 3 ** k
        body = TPL[kind].replace("@K@", str(k)).replace("@N@", str(n)).replace("@N1@", str(n - 1))
        body = body.replace("@VEC@", " ∷ ".join(["two"] * k) + " ∷ []")
        path = os.path.join(D, f"Probe{kind}{k}.agda")
        head = HEAD.replace("@MOD@", f"Probe{kind}{k}")
        if kind == "E":
            head = head.replace("{-# OPTIONS --cubical #-}",
                                "{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}")
            head = head.replace("using (Fin; toℕ; combine)", "using (toℕ)").replace("using (Vec; []; _∷_)\n",
                "using (Vec; []; _∷_)\nopen import Sovereign.Base.Trit using (Trit; T₂)\n"
                "open import Sovereign.Logic.Tryte729Split using (vec→fin; lin)\n")
            body = body.replace("two", "T₂")
        open(path, "w", encoding="utf-8").write(head + body)
        t0 = time.time()
        try:
            r = subprocess.run(["/usr/bin/time", "-l", AGDA, "--no-write-interfaces", "-i", "src", "-i", D, path,
                                "+RTS", "-M6g", "-RTS"], cwd=ROOT, capture_output=True, text=True, timeout=TIMEOUT)
            wall = time.time() - t0
            err = r.stderr
            m = re.search(r"(\d+)\s+maximum resident set size", err)
            rss = int(m.group(1)) / 2 ** 30 if m else float("nan")
            if "heap overflow" in err or "Heap exhausted" in err:
                why = "heap overflow"
            elif r.returncode == 0:
                why = "ok"
            else:
                e = re.search(r"^(.*error: .*)$", err, re.M)
                why = "其他错误：" + (e.group(1)[:110] if e else "rc=%d" % r.returncode)
        except subprocess.TimeoutExpired:
            wall, rss, why = time.time() - t0, float("nan"), "timeout"
        print(f"{kind}  k={k:2d}  3^k={n:>11,}  {why:16s} 墙钟 {wall:6.1f} 秒  峰值常驻 {rss:5.2f} GiB", flush=True)
        if why != "ok":
            print(f"{kind} 系列在 k={k} 停止", flush=True)
            break
print("FEAS_DONE", flush=True)
