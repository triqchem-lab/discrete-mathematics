#!/usr/bin/env python3
# 重条目分册 v2: 叶子数 ≤ HEAVY_CAP 的条目单独一个模块; 超过的拆成 共享数据（基、候选、块）+ 树模块（各带自己叶子的定义, ≤ HEAVY_CAP 片）+ 主模块。
p = '/tmp/hk2/probe-rank3/ft8/gen/m55_emit.py'
s = open(p, encoding='utf-8').read()


def rep(a, b):
    global s
    assert s.count(a) == 1, (s.count(a), a[:80])
    s = s.replace(a, b)


rep("HEAVY_CAP = 1200                             # 重条目分册里一个树模块最多装多少片叶子（编译峰值内存 ≈ 1.5 MB/片 + 底数）\n",
    "HEAVY_CAP = 1000                             # 重条目分册里一个模块最多装多少片叶子（编译峰值内存 ≈ 2.4 MB/片 + 底数）\n")

# 叶子循环: 记下每片叶子的定义在 O 里的区间
rep("""        leaf_terms = []
        for k, lf in enumerate(leaves):
            p, pos, dim = lf['path'], lf['pos'], lf['dim']
""", """        leaf_terms = []
        leaf_span = []                                          # 重条目: 第 k 片叶子的定义在 O 里的区间（拆模块时按子树归并）
        for k, lf in enumerate(leaves):
            sp0 = len(O)
            p, pos, dim = lf['path'], lf['pos'], lf['dim']
""")
rep("""            if dim == 1 or not blocks[lf['blk']]['use_table']:
                leaf_terms.append('leaf %d %d A%s (%s) (%s) orth%s %d %s ≤-refl' % (e, len(pos), anm, mterm, inj, lnm, lf['hb'], hyp))
            else:
                bn = '%sₚ%d' % (nm, lf['blk'])
                pick = '(λ { %s })' % ' ; '.join('%s → refl' % fin(q) for q in range(len(pos)))
                leaf_terms.append('(lf%s (%s) (%s) s%s %s ≤-refl)' % (bn, mterm, inj, lnm, pick))
""", """            if dim == 1 or not blocks[lf['blk']]['use_table']:
                leaf_terms.append('leaf %d %d A%s (%s) (%s) orth%s %d %s ≤-refl' % (e, len(pos), anm, mterm, inj, lnm, lf['hb'], hyp))
            else:
                bn = '%sₚ%d' % (nm, lf['blk'])
                pick = '(λ { %s })' % ' ; '.join('%s → refl' % fin(q) for q in range(len(pos)))
                leaf_terms.append('(lf%s (%s) (%s) s%s %s ≤-refl)' % (bn, mterm, inj, lnm, pick))
            leaf_span.append((sp0, len(O)))
""")

# 头部: 模块分工的说明按是否拆分给出
rep("""--   模块的分工: 这一条拆成三类模块 —— 数据（TensorRankLeaves3Heavy%dDataGF3: 基、候选、块、叶子的 A / M / orth / s）,
--   树（TensorRankLeaves3Heavy%dPart<k>GF3: 每个模块不超过 %d 片叶子）, 主模块（本件: 把各部分接回去, 给出 V%s-bound）。
--   拆开的理由是编译的峰值内存: 实测一棵不拆的树每片叶子约 1.5 MB, 最重的一条要 6 GB 以上; 全库门禁默认 8 路并行,
--   拆开后单个模块约 2–3 GB（PROVEN §三十九）。
""", """--   模块的组织: %s
--   理由是编译的峰值内存: 不拆的话这一条要 %s; 全库门禁默认 8 路并行, 拆开后单个模块不超过约 3 GB（PROVEN §三十九）。
""")
rep("""       tgt_list, '有' if npart else '没有', {m: v for m, v in ntab.items() if v}, nshared, tgt_list, idx0, idx0, HEAVY_CAP,
       sub(idx0), sub(idx0), idx0, E0['L'], sub(idx0), MOD))""", """       tgt_list, '有' if npart else '没有', {m: v for m, v in ntab.items() if v}, nshared, tgt_list, '', '', MOD))""") if False else None
rep("""''' % (MOD, idx0, E0['L'], nleaf, nline, nleaf - nline, nnode, nblk, nT, '有' if npart else '没有',
       {m: v for m, v in ntab.items() if v}, nshared, tgt_list, idx0, idx0, HEAVY_CAP,
       sub(idx0), sub(idx0), idx0, E0['L'], sub(idx0), MOD))""",
    """''' % (MOD, idx0, E0['L'], nleaf, nline, nleaf - nline, nnode, nblk, nT, '有' if npart else '没有',
       {m: v for m, v in ntab.items() if v}, nshared, tgt_list, STRUCT, MEMTXT, sub(idx0), sub(idx0), idx0, E0['L'], sub(idx0), MOD))""")
rep("""        nshared = sum(1 for E in entries.values() for b in E['blocks'] if b.get('use_table'))
""", """        nshared = sum(1 for E in entries.values() for b in E['blocks'] if b.get('use_table'))
        base = 'TensorRankLeaves3Heavy%d' % idx0
        if nleaf <= HEAVY_CAP:
            STRUCT = ('%d 片叶子, 不超过 %d, 单独一个模块（写法与轻条目相同）: 基、候选、块、叶子的 A / M / orth / s、树、★★ V%s-bound 都在这里。'
                      % (nleaf, HEAVY_CAP, sub(idx0)))
            MEMTXT = '约 %.1f GB' % (nleaf * 2.4 / 1000)
        else:
            STRUCT = ('%d 片叶子, 超过 %d, 拆成三类模块 —— 共享数据（%sDataGF3: 基、候选、覆盖表、平面块的四个矩阵、矩阵等式、'
                      '正交性表与引理 hyp）, 树（%sPart<k>GF3: 每个模块不超过 %d 片叶子, 这片子树的叶子的定义也在这里）, '
                      '主模块（本件: 把各部分接回去, 给出 V%s-bound）。' % (nleaf, HEAVY_CAP, base, base, HEAVY_CAP, sub(idx0)))
            MEMTXT = '约 %.1f GB' % (nleaf * 2.4 / 1000)
""")

# 尾部: 重写
a = s.index("    if mode == 'heavy':\n        # 一条 = 数据模块 + 树模块 + 主模块。")
b = s.index("    text = '\\n'.join(O) + '\\n'\n    text = text.replace('@@NLINES@@'", a)
new_tail = r'''    if mode == 'heavy':
        comment, rest = O[0].split('\nmodule ', 1)
        imports = rest.split('\n')[1:]
        i0 = next(i for i, x in enumerate(O) if i > 1 and x.startswith('-- 树（与验证端的 DFS 逐条一致）'))
        iL = next(i for i, x in enumerate(O) if i > 1 and x.startswith('-- 叶子（'))
        assert iL < i0

        def module_text(head, mod, extra, body):
            return (head + 'module Sovereign.Algebra.LinearAlgebra.%s where\n' % mod + '\n'.join(imports) + '\n'
                    + ''.join('open import Sovereign.Algebra.LinearAlgebra.%s\n' % m for m in extra) + '\n' + '\n'.join(body) + '\n')

        nlines = lambda xs: sum(x.count('\n') for x in xs) + len(xs)      # noqa: E731
        if nleaf <= HEAVY_CAP:
            # 不拆: 一个模块, 写法与轻条目相同
            text = comment.replace('@@NLINES@@', str(nlines(O[2:]) + len(imports) + 3)) + '\nmodule Sovereign.Algebra.LinearAlgebra.%s where\n' % MOD \
                + '\n'.join(imports) + '\n' + '\n'.join(O[2:]) + '\n'
            assert '@@' not in text
            write(OUT, text)
            print('M55 重条目分册 %d: 单模块 %s（%d 行, %d 片叶子, %.2f MB）' % (idx0, MOD, text.count('\n'), nleaf, len(text.encode('utf-8')) / 1e6))
            return
        # 拆: 共享数据（没有叶子的定义）+ 树模块（各带自己那片叶子的定义）+ 主模块
        data_mod = base + 'DataGF3'
        data_head = ('{-# OPTIONS --rewriting --guardedness #-}\n\n'
                     '-- | Sovereign.Algebra.LinearAlgebra.%s\n'
                     '-- M55 重条目分册 %d 的共享数据: 基、候选、覆盖表、平面块（搬运的四个矩阵与两条矩阵等式、正交性表与叶子构造器、引理 hyp）。\n'
                     '-- 做法见 TensorRankLeaves3TreeGF3（M55, 轻条目）; 生成器也是同一个。这里没有叶子的定义, 也没有树:\n'
                     '-- 树在 TensorRankLeaves3Heavy%dPart<k>GF3 的几个模块里（每片叶子的定义跟着它的子树走）,\n'
                     '-- 主模块 TensorRankLeaves3Heavy%dGF3 把它们接起来并给出 V%s-bound。拆开的理由是编译的峰值内存（PROVEN §三十九）。\n'
                     '--\n-- 0 postulate / 0 REWRITE 规则 / 0 洞\n' % (data_mod, idx0, idx0, idx0, sub(idx0)))
        write(OUT.replace(MOD + '.agda', data_mod + '.agda'), module_text(data_head, data_mod, [], O[2:iL]))
        sizes = []
        for k, grp in enumerate(parts_plan):
            lines = ['--------------------------------------------------------------------------------',
                     '-- 树的第 %d 部分: %d 片叶子, %d 棵子树。每片叶子的定义（A / M / orth / s）写在它所在的子树前面。' % (
                         k, sum(cnt(a) for a in grp), len(grp)),
                     '--------------------------------------------------------------------------------', '']
            for t, a in enumerate(grp):
                lines.append('-- 子树 %d: 路径 %s, %d 片叶子' % (t, '(' + ', '.join(map(str, a)) + ')', cnt(a)))
                for j, lf in enumerate(leaves):
                    if lf['path'][:len(a)] == tuple(a):
                        lines += O[leaf_span[j][0]:leaf_span[j][1]]
                nm_a = atoms[a]
                term = term_at(list(a), 2)
                for j in range(len(leaves)):
                    term = term.replace('⟨leaf %d⟩' % j, leaf_terms[j])
                assert '⟨leaf' not in term
                lines.append('%s : BT 13 %d 3 ω%s (Pos 3) (Out 3) T%s %s %s %s' % (
                    nm_a, L, sub(idx0), sub(idx0), nat(len(a)), path_lit(list(a)), nat(a[-1] + 1)))
                lines.append('%s = %s' % (nm_a, term))
                lines.append('')
            pmod = base + 'Part%dGF3' % k
            phead = ('{-# OPTIONS --rewriting --guardedness #-}\n\n'
                     '-- | Sovereign.Algebra.LinearAlgebra.%s\n'
                     '-- M55 重条目分册 %d 的树的第 %d 部分（%d 片叶子）: 一棵大树拆成几个模块, 单个模块的编译峰值内存才小得了。\n'
                     '-- 共享数据在 %s; 主模块 TensorRankLeaves3Heavy%dGF3 把各部分接回去并给出 V%s-bound。\n'
                     '-- 这里只有这片子树的叶子的定义与子树本身（M49 的 ★ upto / leaf′ / leaf）。\n'
                     '--\n-- 0 postulate / 0 REWRITE 规则 / 0 洞\n'
                     % (pmod, idx0, k, sum(cnt(a) for a in grp), data_mod, idx0, sub(idx0)))
            write(OUT.replace(MOD + '.agda', pmod + '.agda'), module_text(phead, pmod, [data_mod], lines))
            sizes.append((pmod, sum(cnt(a) for a in grp)))
        text = comment.replace('@@NLINES@@', str(nlines(O[i0:]) + len(imports) + len(sizes) + 4)) \
            + '\nmodule Sovereign.Algebra.LinearAlgebra.%s where\n' % MOD \
            + '\n'.join(imports) + '\nopen import Sovereign.Algebra.LinearAlgebra.%s\n' % data_mod \
            + '\n'.join('open import Sovereign.Algebra.LinearAlgebra.%s' % pm for pm, _ in sizes) \
            + '\n' + '\n'.join(O[i0:]) + '\n'
        assert '@@' not in text
        write(OUT, text)
        allb = [os.path.getsize(OUT)] + [os.path.getsize(OUT.replace(MOD + '.agda', m + '.agda')) for m in [data_mod] + [pm for pm, _ in sizes]]
        print('M55 重条目分册 %d: 共享数据 %s（%d 行）+ 树 %d 个模块（叶子 %s）+ 主模块 %s（%d 行）; 合计 %.2f MB' % (
            idx0, data_mod, nlines(O[2:iL]) + len(imports) + 10, len(sizes), [n for _, n in sizes], MOD, text.count('\n'), sum(allb) / 1e6))
        return
'''
s = s[:a] + new_tail + s[b:]
open(p, 'w', encoding='utf-8').write(s)
print('m55_emit.py 已改, %d 字符' % len(s))
