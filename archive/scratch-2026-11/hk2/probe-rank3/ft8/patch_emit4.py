p = '/tmp/hk2/probe-rank3/ft8/gen/m55_emit.py'
s = open(p, encoding='utf-8').read()


def rep(a, b):
    global s
    assert s.count(a) == 1, (s.count(a), a[:80])
    s = s.replace(a, b)


rep("        base = 'TensorRankLeaves3Heavy' + sub(idx0)\n", "        base = 'TensorRankLeaves3Heavy%d' % idx0\n")
rep("""            + '\\n' + '\\n'.join(O[2:i0] + [''] + O[i0:]) + '\\n'
""", """            + '\\n' + '\\n'.join(O[i0:]) + '\\n'
""")
rep("""        text = comment.replace('@@NLINES@@', str(sum(x.count('\\n') for x in O) + len(imports) - O[0].count('\\n'))) + '\\nmodule Sovereign.Algebra.LinearAlgebra.%s where\\n' % MOD \\""",
    """        text = comment.replace('@@NLINES@@', str(sum(x.count('\\n') for x in O[i0:]) + len(imports) + len(sizes) + 4)) + '\\nmodule Sovereign.Algebra.LinearAlgebra.%s where\\n' % MOD \\""")
rep("""        print('M55 重条目分册 %d: 数据 %s（%d 行）+ 树 %d 个模块（叶子 %s）+ 主模块 %s（%d 行）; 合计 %d 字节 (%.2f MB)' % (
            idx0, data_mod, sum(x.count('\\n') for x in O[2:i0]) + len(imports) + 9, len(sizes), [n for _, n in sizes], MOD,
            text.count('\\n'), nb, nb / 1e6))
""", """        print('M55 重条目分册 %d: 数据 %s（%d 行）+ 树 %d 个模块（叶子 %s）+ 主模块 %s（%d 行）; 合计 %.2f MB' % (
            idx0, data_mod, sum(x.count('\\n') for x in O[2:i0]) + len(imports) + 9, len(sizes), [n for _, n in sizes], MOD,
            text.count('\\n'), nb / 1e6))
""")
# 头部文字
rep("--   %s 的树有叶子只选路径的一部分（一般 mask）; mask 的格数分布 %s; %d 个块用共用的正交性表, 其余逐片写。",
    "--   %s; mask 的格数分布 %s; %d 个块用共用的正交性表, 其余逐片写。")
rep("""       tgt_list, sub(idx0), idx0, E0['L'], sub(idx0), tgt_names, MOD))""",
    """       tgt_list, sub(idx0), idx0, E0['L'], sub(idx0), tgt_names, MOD))
        O[-1] = O[-1].replace('%s;' % tgt_list if False else '__PART__', '')  # 占位（无操作, 保持结构清楚）""")
rep("""--   单独成模块的理由: 编译的峰值内存随模块变大, 一条一个模块才能在 16 GB 的机器上顺序编译。
""", """--   模块的分工: 这一条拆成三类模块 —— 数据（…Heavy%dDataGF3: 基、候选、块、叶子的 A / M / orth / s）,
--   树（…Heavy%dPart<k>GF3: 每个模块不超过 %d 片叶子）, 主模块（本件: 把各部分接回去, 给出 V%s-bound）。
--   拆开的理由是编译的峰值内存: 实测一棵不拆的树每片叶子约 1.5 MB, 最重的一条要 6 GB 以上; 全库门禁默认 8 路并行,
--   拆开后单个模块约 2–3 GB（PROVEN §三十九）。
""")
rep("""--   ★★ V%s-bound: 轨道 %d 上的张量至少 %d 项。
""", """--   ★★ V%s-bound: 轨道 %d 上的张量至少 %d 项。
""")
rep("""-- 复用（先查后写）: bt-sound·BT·BPath·idx-absurd·upto·leaf′·tab₁·tab₂·tab₃·tab₁-inj·tab₂-inj·tab₃-inj(TensorRankBacktrackGF3, M49) /
--   line-bound≡(TensorRankLineGF3, M50) / transport-mat·transport-matᵀ·leaf-coef·to-basis·mm₃·tr₃(TensorRankTransportGF3, M54) /
--   Bc₅·X₅·Y₅·eqBc₅(TensorRankLeaves3TreeGF3, M55) / ix·rank-ix·vec-ext·all-zero·tab-eq(TensorRankLeafGF3, M45) /
--   vec₃(TensorRankLadermanPiecesGF3) / TB·par(Matrix3SubspaceGF3, M38) / RankLE(TensorRankIndexGF3, M22) / δc(GF3Dim) /
--   sumFin(GF3LaplacianN) / Pos·Out(TensorRankGF3) / ≤-refl(stdlib) / %s。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.%s where
""", """-- 复用（先查后写）: bt-sound·BT·BPath·idx-absurd(TensorRankBacktrackGF3, M49) / 数据与树模块（本分册）/
--   B<nm>·ω<nm>·cov<nm>·tree<nm> 等 / ≤-refl(stdlib)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.%s where
""")
rep("""       tgt_list, sub(idx0), idx0, E0['L'], sub(idx0), tgt_names, MOD))
        O[-1] = O[-1].replace('%s;' % tgt_list if False else '__PART__', '')  # 占位（无操作, 保持结构清楚）""",
    """       tgt_list, idx0, idx0, HEAVY_CAP, sub(idx0), sub(idx0), idx0, E0['L'], sub(idx0), MOD))""")
open(p, 'w', encoding='utf-8').write(s)
print('ok')
