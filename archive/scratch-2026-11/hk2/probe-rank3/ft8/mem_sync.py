import re
D = '/Users/zesheng/.zcode/cli/memories/projects/discrete-mathematics-5a211bdbb803d7ed/memory/'
def rw(name, fn):
    p = D + name
    s = open(p, encoding='utf-8').read()
    n0 = len(s)
    s2 = fn(s)
    assert s2 != s
    open(p, 'w', encoding='utf-8').write(s2)
    t = open(p, encoding='utf-8').read()
    assert t == s2
    print('%s: %d → %d 字符' % (name, n0, len(t)))

proj = r'''

**F-T8b ✅ 两步（2026-11-29, 本地提交 `050e533c` + 第二批 M54 增补 / M56 / M57, 均未推送; PROVEN §三十六、§三十七）**: **搬运定理进内核** —— M54 `TensorRankTransportGF3.agda`（360 行）: ★ SL-·ʳ / SL-·ˡ / SL-ᵀ（右复合落在第二变元、左复合落在第三变元、转置对换两个变元）, ★★ transport-mat / transport-matᵀ（实例只给逐项闭项矩阵等式 B′_k = Li·C_k·Ri, 内核归约核对, 同时核对 Li、R̂ 是逆）, ★ leaf-coef / ★ restrict-basis（互为反向）; M49 增补: tab₁/₂/₃ 单射引理、kids / kids-tab / ★ upto（节点只写真实的孩子）。实例: M55（15 条回溯轻条目, 16,620 行）、M56（39 条 degenerate）、M57（4 条 flatten, SubMatrix e = 3）⟹ **d = 3 的 84 条里 63 条是内核定理**（M43 1 + M46 4 + M55 15 + M56 39 + M57 4; 测试 `test_d3_coverage` 钉住）。余 21 条回溯重条目: 实测轨道 35（2,663 片叶子）3.34 MB / 84 秒 / 峰值 4.6 GB, 按叶子数外推约 22 MB、约 10 分钟、必须一条一个模块, **是否进仓库等用户定**（我没有单方面加）。关键事实: 库里 SL 的读法是 SL M (a,b) (k′,k) = [b = k]·M(k′,a), **第三因子点 (k′,k) = E_kk′**; 证书见证 (q_l, q_t, s_r) 满足 W = {(q_lᵀ·N·s_r⁻ᵀ)^(ᵀ)}, 取 L = q_lᵀ、R = s_r⁻ᵀ、L̂ = q_l⁻ᵀ、R̂ = s_rᵀ, 有转置时两个变元交叉（transport-matᵀ）; **M41 的 B₅ 是手选基**（证书规范基 {2E₁₂ + E₂₁, E₂₂} 左右乘 diag(1,2,1)）, 其余库里的平面基 = 规范零空间基; 每条 d = 3 回溯条目恰 13 个平面块（= V 的 13 个超平面）; degenerate 41 条里 2 条就是 M46 的轨道 19 / 22, backtracking 38 条里 2 条是 M46 的轨道 28 / 63。第一版读错了第三因子的约定, 试点轨道 27 的见证全是 q_l = I、没有区分力, 全量数值核对（14,806 片平面叶子, 旧公式只在 8,185 片上成立）才否掉。下一步候选: 21 条重条目（待用户定; 要压体量得把 orth 按块共享）、F-T8c（d ≥ 6 的 102 条, 96,892 片叶子, 同样先解决体量）。**不改进全空间内核下界（仍 11）**。坑见 [[agda-29-nightly-cubical-pitfalls]] 的 M54–M57 条。
'''
rw('matrix-rank-proof-line-c.md', lambda s: s.rstrip('\n') + proj)

pit = r'''
- **（M54–M57, 2026-11-29: 搬运定理与 d = 3 的实例）**: ① **读法约定**: `SL M (a,b) (k′,k) = [b = k]·M(k′,a)` = tr(M·E_ab·E_kk′), **第三因子的点 (k′,k) 读作 E_kk′（行 = 第二个分量）**; 我按 E_k′k 读推出「左乘」的 β, 数值上 14,806 片平面叶子里只有 8,185 片成立。**试点要挑有区分力的**: 轨道 27 的 13 个块见证全是 q_l = I, 内核与数值都查不出来。正确的三条恒等式: 右复合落在第二变元（αR）、左复合落在第三变元（βT）、转置对换两个变元; ② **库基 ≠ 证书规范基**: M41 的 `B₅` = span{E₁₂ + 2E₂₁, E₂₂} 是手选的, 规范基是 {2E₁₂ + E₂₁, E₂₂}; 读库里的值要让内核逐项求值（我把子句里的 `(δc j (fsuc fzero))` 看成 `(δc j fzero)）`; ③ Agda: `with` 上的 λ 的覆盖检查要写全 `Fin 13` 的所有情况（空分支也要写）→ 节点改成孩子表 `kids`（`_,_` 右结合, 下标从大到小写 `c₂ , c₁ , c₀`）; `fromℕ` 进不了 `Fin N` → `fromℕ<` 加证据（`emb`）, 证据在闭项上会归约; `sumFin-combine` 放在 `trans` 里会被单化成错误的拆法 → 先用 `sumFin-cong` 接上逐点等式、再 `sym`; `combine p q` 里 p、q 的类型是元变量（3·9 = 9·1 也行）→ 签名里写 `(p : Fin 3)`; where 里兄弟定义要提到同一层（挂在 `comb` 子句下的 `G` 对 `comb′` 不可见）; `sumFin-swap-lin` 的两个维数是（外层求和的指标集, 内层的）; `par A c`（A : Fin e → Fin d → Trit）不合法, 线性替换自己写; `Pos 3` 与 `Out 3` 定义相等; `python3 -I` 不把脚本目录加进 sys.path; ④ 生成器: 子句不能用 `;` 连接; 前缀函数的参数要括起来（`mm₃ L (mm₃ (B k) R)`, 我写成 `(tr₃ mm₃ L …)`）; `leaf` 项里的 `(tab₁ p)` 要括号; 格式串的参数顺序变了就静默错位（`(tr₃ ` 落到 L 的位置）; 嵌套三元表达式与 `%` 格式化混用会炸 → 用拼接; heredoc 里嵌套 `'''` 会 SyntaxError → 模板写成独立文件、用 Write 工具; ⑤ **查重**: 「某类共 N 条」要先减掉已在别的模块里的（轨道 28 / 63、19 / 22 都在 M46）, 两次都是看输出或查重门禁才发现; ⑥ 生成器与 oracle 两处独立实现的统计要对账: 生成器报「旧公式被否 5 块」、oracle 报 104 块, 一查是生成器里表的分支被改掉了; ⑦ 规模: 逐片存数据第一版（每块 162 条 refl、节点写满 13 分支）全量 68 MB, 换成通用件后轻条目 1.34 MB; 重条目轨道 35 一条 3.34 MB / 84 秒 / 4.6 GB, orth 子句占 55%。
'''
rw('agda-29-nightly-cubical-pitfalls.md', lambda s: s.rstrip('\n') + pit)

def fix_index(s):
    line = [l for l in s.split('\n') if l.startswith('- [立项 C：不靠搜索的秩下界证明线](matrix-rank-proof-line-c.md)')]
    assert len(line) == 1, len(line)
    old = line[0]
    assert '余 F-T8 是否启动（等用户定）' in old
    new = old.replace('余 F-T8 是否启动（等用户定）', '余 F-T8 是否启动（等用户定）') + ' **F-T8b ✅ 两步（2026-11-29, 050e533c + 第二批, 未推送; PROVEN §三十六 / §三十七）**: M54 搬运定理（★★ transport-mat / transport-matᵀ, ★ leaf-coef / restrict-basis; 读法第三因子点 = E_kk′, 第一版读错、试点无区分力、全量核对才否掉）+ M49 增补（tab 单射、upto）+ M55 15 条回溯轻条目 / M56 39 条 degenerate / M57 4 条 flatten ⟹ **d = 3 的 84 条里 63 条是内核定理**; 余 21 条回溯重条目实测约 22 MB（轨道 35 一条 3.34 MB / 84 秒 / 4.6 GB）, 是否进仓库等用户定; M41 的 B₅ 是手选基; 下一步 F-T8c 先解决体量'
    return s.replace(old, new)
rw('MEMORY.md', fix_index)
