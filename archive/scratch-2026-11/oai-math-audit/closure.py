import os, re, subprocess, time, sys
BASE = "/tmp/oai-math-audit"
RAW = "https://raw.githubusercontent.com/openai/math/main/"
PROXY = "socks5h://127.0.0.1:10808"
def norm(p):
    i = p.find("lean/OAI/")
    return p[i:] if i >= 0 else None
have = set()
for r in ["sb", "math/lean/OAI/LinearAlgebra/MatrixMultiplication", "math/lean/OAI/LinearAlgebra/MatrixExponent", "mf", "me", "ext"]:
    for dp, _, fs in os.walk(os.path.join(BASE, r)):
        for f in fs:
            if f.endswith(".lean"):
                p = os.path.join(dp, f)
                n = norm(p)
                if n and os.path.getsize(p) > 0:
                    have.add(n[len("lean/"):-5].replace("/", "."))
def imports_of(mod):
    p = os.path.join(BASE, "ext", mod.replace(".", "/") + ".lean")
    if not os.path.exists(p):
        return []
    out = []
    with open(p, encoding="utf-8", errors="replace") as fh:
        for line in fh:
            m = re.match(r"import (OAI\.[A-Za-z0-9_.]+)", line)
            if m:
                out.append(m.group(1))
    return out
queue = []
for mod in sorted(have):
    src = None
    for r in ["sb", "math/lean/OAI/LinearAlgebra/MatrixMultiplication", "math/lean/OAI/LinearAlgebra/MatrixExponent", "mf", "me", "ext"]:
        c = os.path.join(BASE, r, "lean", mod.replace(".", "/") + ".lean")
        if os.path.exists(c) and os.path.getsize(c) > 0:
            src = c; break
    if src:
        with open(src, encoding="utf-8", errors="replace") as fh:
            for line in fh:
                m = re.match(r"import (OAI\.[A-Za-z0-9_.]+)", line)
                if m:
                    t = m.group(1)
                    if t not in have:
                        queue.append(t)
queue = sorted(set(queue))
print("seed queue:", len(queue), flush=True)
seen = set(queue)
fetched = 0; failed = []
t0 = time.time()
while queue:
    if fetched >= 2500 or time.time() - t0 > 1500:
        print("STOP cap reached; remaining", len(queue)); break
    mod = queue.pop(0)
    rel = mod.replace(".", "/") + ".lean"
    dst = os.path.join(BASE, "ext", rel)
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    r = subprocess.run(["curl", "-sL", "--max-time", "40", "--proxy", PROXY, RAW + "lean/" + rel, "-o", dst])
    if r.returncode == 0 and os.path.exists(dst) and os.path.getsize(dst) > 0 and not open(dst, "rb").read(15).startswith(b"404"):
        fetched += 1
        for t in imports_of(mod):
            if t not in seen and t not in have:
                seen.add(t); queue.append(t)
    else:
        failed.append(mod)
    if fetched % 50 == 0 and fetched:
        print("fetched", fetched, "queue", len(queue), "failed", len(failed), "t=%ds" % int(time.time() - t0), flush=True)
print("DONE fetched", fetched, "failed", len(failed), "queue_left", len(queue), "t=%ds" % int(time.time() - t0))
print("failed:", failed[:20])
