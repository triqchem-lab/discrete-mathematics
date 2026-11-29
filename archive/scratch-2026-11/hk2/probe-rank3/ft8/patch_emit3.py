# 重条目分册: 一条 = 数据模块 + 若干个子树模块（每个 ≤ CAP 片叶子）+ 主模块（拼接 + V-bound）。
p = '/tmp/hk2/probe-rank3/ft8/gen/m55_emit.py'
s = open(p, encoding='utf-8').read()


def rep(a, b):
    global s
    assert s.count(a) == 1, (s.count(a), a[:80])
    s = s.replace(a, b)


rep("""LIGHT_LIMIT = 61                             # 「轻条目」= 叶子数 ≤ 61（程序数的, 不凭印象: 第一版凭印象列清单漏了 3 条）
""", """LIGHT_LIMIT = 61                             # 「轻条目」= 叶子数 ≤ 61（程序数的, 不凭印象: 第一版凭印象列清单漏了 3 条）
HEAVY_CAP = 1200                             # 重条目分册里一个树模块最多装多少片叶子（编译峰值内存 ≈ 1.5 MB/片 + 底数）
""")


def nat(k):
    return 'zero' if k == 0 else 'suc ' * k + 'zero'


rep("""    for n, idx in enumerate(IDX, 1 if mode == 'heavy' else 2 + use5):""",
    """    atoms = {}                                               # 重条目: 被拆出去的子树的根路径 → 它在子树模块里的名字
    parts_plan = []                                          # 重条目: 每个树模块装哪些子树
    for n, idx in enumerate(IDX, 1 if mode == 'heavy' else 2 + use5):""")

rep("""        def child_term(path, ind):
            for k, lf in enumerate(leaves):
                if lf['path'] == tuple(path):
                    return '⟨leaf %d⟩' % k
            return node_term(path, ind)
""", """        def child_term(path, ind):
            if tuple(path) in atoms:                          # 重条目: 这棵子树在别的模块里
                return atoms[tuple(path)]
            for k, lf in enumerate(leaves):
                if lf['path'] == tuple(path):
                    return '⟨leaf %d⟩' % k
            return node_term(path, ind)

        def term_at(path, ind):
            for k, lf in enumerate(leaves):
                if lf['path'] == tuple(path):
                    return '⟨leaf %d⟩' % k
            return node_term(path, ind)
""")

rep("""        root_cases = ['%s h → %s' % (fin(i), child_term([i], 4)) for i in range(13)]
""", """        if mode == 'heavy':
            # 拆树: 子树的叶子数 > HEAVY_CAP 就继续往下拆; 拆出来的子树按深度优先的次序贪心装进模块（每个模块 ≤ HEAVY_CAP 片）
            allp = [lf['path'] for lf in leaves]

            def cnt(prefix):
                return sum(1 for q in allp if q[:len(prefix)] == prefix)

            def split(prefix):
                if cnt(prefix) <= HEAVY_CAP:
                    return [prefix]
                out = []
                for i in range(prefix[-1] + 1):
                    if cnt(prefix + (i,)):
                        out += split(prefix + (i,))
                return out

            cand = [a for i in range(13) if cnt((i,)) for a in split((i,))]
            assert all(cnt(a) <= HEAVY_CAP for a in cand) and sum(cnt(a) for a in cand) == len(leaves)
            cur, load = [], 0
            for a in cand:
                if cur and load + cnt(a) > HEAVY_CAP:
                    parts_plan.append(cur)
                    cur, load = [], 0
                cur.append(a)
                load += cnt(a)
            if cur:
                parts_plan.append(cur)
            for k, grp in enumerate(parts_plan):
                for t, a in enumerate(grp):
                    atoms[a] = 'sub%sk%st%s' % (sub(idx), sub(k), sub(t))
        root_cases = ['%s h → %s' % (fin(i), child_term([i], 4)) for i in range(13)]
""")

rep("""    text = '\\n'.join(O) + '\\n'
    text = text.replace('@@NLINES@@', str(text.count('\\n') - text.count('\\n', 0, text.index('\\n') + 1) + 1))
    assert '@@' not in text
    open(OUT, 'w', encoding='utf-8').write(text)
    assert open(OUT, encoding='utf-8').read() == text
    nb = len(text.encode('utf-8'))
""", """    def write(path, text):
        open(path, 'w', encoding='utf-8').write(text)
        assert open(path, encoding='utf-8').read() == text

    if mode == 'heavy':
        # 一条 = 数据模块 + 树模块 + 主模块。O[0] 是主模块的头部注释 + module 行 + import; 之后是正文, 末尾是树与 V-bound。
        comment, rest = O[0].split('\\nmodule ', 1)
        imports = rest.split('\\n')[1:]
        i0 = next(i for i, x in enumerate(O) if i > 1 and x.startswith('-- 树（与验证端的 DFS 逐条一致）'))
        i1 = next(i for i, x in enumerate(O) if i > i0 and x.startswith('-- ★★ 轨道'))
        data_mod = MOD[:-len('GF3')] + 'DataGF3'
        data_path = OUT.replace(MOD + '.agda', data_mod + '.agda')
        base = 'TensorRankLeaves3Heavy' + sub(idx0)
        data_head = ('{-# OPTIONS --rewriting --guardedness --}\\n\\n'
                     '-- | Sovereign.Algebra.LinearAlgebra.%s\\n'
                     '-- M55 重条目分册 %d 的数据: 基、候选、覆盖表、平面块（搬运的四个矩阵与两条矩阵等式）、每片叶子的 A / M / orth / s。\\n'
                     '-- 做法见 TensorRankLeaves3TreeGF3（M55, 轻条目）; 生成器也是同一个。这里没有树: 树在 …Heavy%sPart<k>GF3 的几个模块里,\\n'
                     '-- 主模块 …Heavy%sGF3 把它们接起来并给出 V%s-bound。拆开的理由是编译的峰值内存（PROVEN §三十九）。\\n'
                     '-- 本件给出的都是闭项数据与引理 hyp, 由内核归约核对; 0 postulate / 0 REWRITE 规则 / 0 洞\\n'
                     % (data_mod, idx0, sub(idx0), sub(idx0), sub(idx0)))
        write(data_path, data_head + 'module Sovereign.Algebra.LinearAlgebra.%s where\\n' % data_mod
              + '\\n'.join(imports) + '\\n' + '\\n'.join(O[2:i0]) + '\\n')
        sizes = []
        for k, grp in enumerate(parts_plan):
            pmod = base + 'Part%dGF3' % k
            lines = []
            for t, a in enumerate(grp):
                nm_a = atoms[a]
                lines.append('-- 子树 %d: 路径 %s, %d 片叶子' % (t, '(' + ', '.join(map(str, a)) + ')', cnt(a)))
                lines.append('%s : BT 13 %d 3 ω%s (Pos 3) (Out 3) T%s %s %s %s' % (
                    nm_a, L, sub(idx0), sub(idx0), nat(len(a) - 1), path_lit(list(a)), nat(a[-1] + 1)))
                term = term_at(list(a), 2)
                for j in range(len(leaves)):
                    term = term.replace('⟨leaf %d⟩' % j, leaf_terms[j])
                assert '⟨leaf' not in term
                lines.append('%s = %s' % (nm_a, term))
                lines.append('')
            ptext = ('{-# OPTIONS --rewriting --guardedness --}\\n\\n'
                     '-- | Sovereign.Algebra.LinearAlgebra.%s\\n'
                     '-- M55 重条目分册 %d 的树的第 %d 部分（%d 片叶子）: 一棵大树拆成几个模块, 单个模块的编译峰值内存才小得了。\\n'
                     '-- 数据在 %s; 主模块 …Heavy%sGF3 把各部分接回去并给出 V%s-bound。\\n'
                     '-- 这里只有子树（M49 的 ★ upto / leaf′）, 0 postulate / 0 REWRITE 规则 / 0 洞\\n'
                     % (pmod, idx0, k, sum(cnt(a) for a in grp), data_mod, sub(idx0), sub(idx0)))
            ppath = OUT.replace(MOD + '.agda', pmod + '.agda')
            write(ppath, ptext + 'module Sovereign.Algebra.LinearAlgebra.%s where\\n' % pmod
                  + '\\n'.join(imports) + '\\nopen import Sovereign.Algebra.LinearAlgebra.%s\\n' % data_mod
                  + '\\n' + '\\n'.join(lines) + '\\n')
            sizes.append((pmod, sum(cnt(a) for a in grp)))
        text = comment.replace('@@NLINES@@', str(sum(x.count('\\n') for x in O) + len(imports) - O[0].count('\\n'))) + '\\nmodule Sovereign.Algebra.LinearAlgebra.%s where\\n' % MOD \\
            + '\\n'.join(imports) + '\\n' + '\\n'.join('open import Sovereign.Algebra.LinearAlgebra.%s' % pm for pm, _ in sizes) \\
            + '\\n' + '\\n'.join(O[2:i0] + [''] + O[i0:]) + '\\n'
        assert '@@' not in text
        write(OUT, text)
        nb = sum(len(x.encode('utf-8')) for x in [text]) + sum(
            os.path.getsize(OUT.replace(MOD + '.agda', m + '.agda')) for m in [data_mod] + [pm for pm, _ in sizes])
        print('M55 重条目分册 %d: 数据 %s（%d 行）+ 树 %d 个模块（叶子 %s）+ 主模块 %s（%d 行）; 合计 %d 字节 (%.2f MB)' % (
            idx0, data_mod, sum(x.count('\\n') for x in O[2:i0]) + len(imports) + 9, len(sizes), [n for _, n in sizes], MOD,
            text.count('\\n'), nb, nb / 1e6))
        return
    text = '\\n'.join(O) + '\\n'
    text = text.replace('@@NLINES@@', str(text.count('\\n') - text.count('\\n', 0, text.index('\\n') + 1) + 1))
    assert '@@' not in text
    write(OUT, text)
    nb = len(text.encode('utf-8'))
""")
rep("import itertools\n", "import itertools\nimport os\n", )
open(p, 'w', encoding='utf-8').write(s)
print('m55_emit.py 已改, %d 字符' % len(s))
