#!/usr/bin/env python3
# 把 m55_emit.py 的平面叶子改成「按候选编号查的共用正交性表」（M49 的 ★ leaf′）。
p = '/tmp/hk2/probe-rank3/ft8/gen/m55_emit.py'
s = open(p, encoding='utf-8').read()


def rep(a, b):
    global s
    assert s.count(a) == 1, (s.count(a), a[:80])
    s = s.replace(a, b)


# 1) 块: 记下这一块的叶子用到的候选编号, 发出 Sel 与正交性表
rep("""            Em('hyp%s {r} ρ = V%s-bound r %s' % (bn, tp, src))
            Em('')
""", """            Em('hyp%s {r} ρ = V%s-bound r %s' % (bn, tp, src))
            Em('')
            # 同一块的叶子共用 A, 正交性只依赖候选编号: 一张按候选编号查的表（M49 的 ★ leaf′）, 不必逐片叶子写
            cands = sorted({lf['path'][q] for lf in leaves if lf['dim'] == 2 and lf['blk'] == bk['id'] for q in lf['pos']})
            assert cands
            bk['cands'] = cands
            Em('--   这一块的叶子用到的候选编号（升序）%s, 叶子 %d 片: 正交性表按候选编号查, 每片叶子只给「格 → 编号」' % (
                cands, sum(1 for lf in leaves if lf['dim'] == 2 and lf['blk'] == bk['id'])))
            Em('Sel%s : Fin %d → Fin 13' % (bn, len(cands)))
            for i, c in enumerate(cands):
                Em('Sel%s %s = %s' % (bn, fin(i), fin(c)))
            Em('o%s : ∀ (c : Fin 2) (i : Fin 13) (w : Σ (Fin %d) (λ q → Sel%s q ≡ i)) → sumFin (λ k → (A%s c k) ⊗ (ω%s i k)) ≡ T₀' % (
                bn, len(cands), bn, bn, nm))
            for c in range(2):
                for i in range(len(cands)):
                    Em('o%s %s .(Sel%s %s) (%s , refl) = refl' % (bn, fin(c), bn, fin(i), fin(i)))
            Em('')
""")
# 2) 平面叶子: 不再逐片写 orth 子句
rep("""            mterm, inj = mask_term(pos, m)
            need = mterm is None
            if need:
                Em('M%s : Fin %d → Fin %d' % (lnm, len(pos), m))
                for q, posq in enumerate(pos):
                    Em('M%s %s = %s' % (lnm, fin(q), fin(m - 1 - posq)))
                mterm = 'M' + lnm
            Em("orth%s : ∀ (c : Fin %d) (q : Fin %d) → sumFin (λ k → (A%s c k) ⊗ (ω%s (path-nth %s (%s q)) k)) ≡ T₀" % (
                lnm, e, len(pos), anm, nm, path_lit(p), mterm))
            for c in range(e):
                for q in range(len(pos)):
                    Em("orth%s %s %s = refl" % (lnm, fin(c), fin(q)))
            if need:
""", """            mterm, inj = mask_term(pos, m)
            need = mterm is None
            if need:
                Em('M%s : Fin %d → Fin %d' % (lnm, len(pos), m))
                for q, posq in enumerate(pos):
                    Em('M%s %s = %s' % (lnm, fin(q), fin(m - 1 - posq)))
                mterm = 'M' + lnm
            if dim == 1:
                Em("orth%s : ∀ (c : Fin %d) (q : Fin %d) → sumFin (λ k → (A%s c k) ⊗ (ω%s (path-nth %s (%s q)) k)) ≡ T₀" % (
                    lnm, e, len(pos), anm, nm, path_lit(p), mterm))
                for c in range(e):
                    for q in range(len(pos)):
                        Em("orth%s %s %s = refl" % (lnm, fin(c), fin(q)))
            else:
                cands = blocks[lf['blk']]['cands']
                snm = 's' + lnm
                Em('--   格 → 编号: %s' % [cands.index(p[q]) for q in pos])
                Em('%s : Fin %d → Fin %d' % (snm, len(pos), len(cands)))
                Em('%s = (λ { %s })' % (snm, ' ; '.join('%s → %s' % (fin(q), fin(cands.index(p[q]))) for q in range(len(pos)))))
            if need:
""")
rep("""            Em('')
            leaf_terms.append('leaf %d %d A%s (%s) (%s) orth%s %d %s ≤-refl' % (e, len(pos), anm, mterm, inj, lnm, lf['hb'], hyp))
""", """            Em('')
            if dim == 1:
                leaf_terms.append('leaf %d %d A%s (%s) (%s) orth%s %d %s ≤-refl' % (e, len(pos), anm, mterm, inj, lnm, lf['hb'], hyp))
            else:
                bn = '%sₚ%d' % (nm, lf['blk'])
                pick = '(λ { %s })' % ' ; '.join('%s → refl' % fin(q) for q in range(len(pos)))
                orth = '(λ c q → o%s c (Sel%s (s%s q)) (s%s q , refl))' % (bn, bn, lnm, lnm)
                leaf_terms.append('leaf′ A%s (%s) (%s) (λ q → Sel%s (s%s q)) %s %s %d %s ≤-refl' % (
                    anm, mterm, inj, bn, lnm, pick, orth, lf['hb'], hyp))
""")
rep("--     节点用 M49 的 ★ upto: 只写真实的孩子; mask 用 M49 的 tab₁ / tab₂ / tab₃ 与它们的单射引理（格数 ≥ 4 的叶子逐片写）。",
    "--     节点用 M49 的 ★ upto: 只写真实的孩子; mask 用 M49 的 tab₁ / tab₂ / tab₃ 与它们的单射引理（格数 ≥ 4 的叶子逐片写）;\n--     平面叶子用 M49 的 ★ leaf′: 同一块的叶子共用一张按候选编号查的正交性表, 每片叶子只给「格 → 候选编号」。")
lines = s.split('\n')
for i, line in enumerate(lines):
    if line.startswith('-- 复用（先查后写）: bt-sound·BT·BPath·idx-absurd·upto·'):
        assert 'leaf′' not in line
        lines[i] = line.replace('upto·', 'upto·leaf′·', 1)
        break
else:
    raise SystemExit('复用行没找到')
s = '\n'.join(lines)
open(p, 'w', encoding='utf-8').write(s)
print('m55_emit.py 已改, %d 字符' % len(s))
