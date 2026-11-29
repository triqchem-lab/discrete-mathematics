#!/usr/bin/env python3
"""Throwaway check: do the downloaded rank-23 certificates hold over Z (hence GF(3))?
T(x,y,z) = 1 iff x=(i,j), y=(j,k), z=(i,k)  [row-major, direct form]
Agda mm 3 x y z = oneIf(x1,z1)*oneIf(x2,y1)*oneIf(y2,z2) — same convention.
Certificate: U/V/W are 9x23 lists; u_k(x) = U[x][k].
"""
import json, sys

def load(name):
    with open(f"/tmp/r23fetch/{name}") as f:
        d = json.load(f)
    assert (d["a"], d["b"], d["c"]) == (3, 3, 3), d
    U, V, W = d["U"], d["V"], d["W"]
    assert all(len(M) == 9 and all(len(row) == 23 for row in M) for M in (U, V, W))
    return U, V, W

def mm(x, y, z):
    xr, xc = divmod(x, 3); yr, yc = divmod(y, 3); zr, zc = divmod(z, 3)
    return 1 if (xr == zr and xc == yr and yc == zc) else 0

def check(U, V, W, ring):
    """ring: callable (v) -> v  (identity for Z, mod 3 for GF(3))"""
    bad = 0; fires = 0; hit = 0
    for x in range(9):
        for y in range(9):
            for z in range(9):
                s = ring(sum(U[x][k] * V[y][k] * W[z][k] for k in range(23)))
                t = mm(x, y, z)
                if t: fires += 1
                if s != ring(t):
                    bad += 1
                elif t: hit += 1
    return bad, fires, hit

for name in ("laderman_r23_Q.json", "perminov_cn122_r23_Q.json"):
    U, V, W = load(name)
    entries = sorted({v for M in (U, V, W) for row in M for v in row})
    badZ, fires, hitZ = check(U, V, W, lambda v: v)
    bad3, _, hit3 = check(U, V, W, lambda v: v % 3)
    print(f"{name}: entries={entries}  Z: bad={badZ} fires={fires} hit={hitZ}  GF3: bad={bad3} hit={hit3}")

# also try transposed output reading (in case convention differs): W[z][k] -> W^T convention
def check_T(U, V, W):
    bad = 0
    for x in range(9):
        for y in range(9):
            for z in range(9):
                zr, zc = divmod(z, 3)
                zt = zc * 3 + zr  # transposed output position
                s = sum(U[x][k] * V[y][k] * W[zt][k] for k in range(23)) % 3
                if s != mm(x, y, z) % 3:
                    bad += 1
    return bad

for name in ("laderman_r23_Q.json", "perminov_cn122_r23_Q.json"):
    U, V, W = load(name)
    print(f"{name}: transposed-output bad={check_T(U, V, W)} (0 = also valid under zT convention)")
