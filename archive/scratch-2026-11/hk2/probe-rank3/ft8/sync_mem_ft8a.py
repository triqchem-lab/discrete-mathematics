# 用法: sync_mem_ft8a.py <提交短哈希> <全量测试一行>
import sys
commit, full = sys.argv[1], sys.argv[2]
D = '/Users/zesheng/.zcode/cli/memories/projects/discrete-mathematics-5a211bdbb803d7ed/memory/'

# 1) 项目记忆
p = D + 'matrix-rank-proof-line-c.md'
s = open(p, encoding='utf-8').read()
assert s.count('**F-T8 启动') == 0
add = ('\n\n**F-T8 启动（2026-11-29, 用户「F-T8 启动」; 本地提交 `%s` 未推送; PROVEN §三十四; 立项书「F-T8 执行计划」）**: '
       '**盘点（程序读数）**: 证书 18,822,872 片回溯叶子的 **99.4%% 在 d = 4、5 的 271 条回溯条目**里（界 13、14; 最重一条 138 万片、深度 12; 前 50 条占 88.8%%）, 其余条目合计约 11.5 万片; '
       '**叶子极多而不同的叶子子空间极少**（d = 3 有 145 个, d ≥ 6 合计 375 个, 重条目抽样每条 8–46 个）。判断: 轻条目可逐片进内核; 重条目按逐片表示不可行（每片约 2.8 KB → 约 50 GB 源码）, 路线未定 [未验证·路线推测: 核对动作 = 先测内核对 1000 片合成叶子的求值耗时]。'
       '**分步**: F-T8a（引理补齐 + d = 2 全部）→ F-T8b（搬运引理: 群作用 g 下 T 限制到 gV 与 V 同秩; d = 3 要用）→ F-T8c（d ≥ 6, 102 条、96,892 片叶子）→ F-T8d（重条目, 先测可行性）。'
       '**已完成（F-T8a 第一步）**: **M47 / M48 已退役删除**（M47 只做 mask = 整条路径的树, 是 M49 的特例, 顶层签名相同被查重拦下）。'
       'M49 `TensorRankBacktrackGF3.agda`（419 行）: ★ sumFin-cut / ★ rank-pad′（补零项到任意多项）/ ★ inj-≤ / ★ drops（同时丢弃 k 个指定的项）/ BPath / data BT / ★★ bt-sound —— '
       '**一般 mask 的回溯树, 与验证端的树格式一致**; 做法: 补成恰好 L−1 项, 每项贴候选类与倍数, 内部节点用 argmax-ℕ 在「未挑走的项」（单射 unp 枚举, u + 深度 = L−1; **不需要鸽笼原理**）里取类最大的, 叶子处 rank-restrict + drops 丢弃 mask 的 m 项; 按燃料递归。'
       'M50 `TensorRankLineGF3.agda`（68 行）: ★ line-bound / line-bound≡ —— Fin 1 上的张量至少 3·rk(M) 项（M39 SL-sum-rank 的读法, 与坐标无关, 所以直线叶子不用搬运）。'
       'M51 `TensorRankLeavesPlaneGF3.agda`（4467 行, 生成器 `/tmp/hk2/probe-rank3/ft8/gen/gen_m51.py`）: **d = 2 的 6 条回溯条目全部进内核** —— 轨道 8 / 11 / 13 / 14 / 16 / 17 至少 8 / 10 / 11 / 10 / 11 / 12 项（96 片叶子、200 个内部节点、72 片是部分 mask）。'
       '**内核当场抓到的真错**: 证书的 mask 从路径最早的一格数起, 我的 path-nth 从最新的一格数起 —— 照抄位置后第一片这样的叶子就报 orth 不成立; 改成 n−1−证书位置。'
       '核对: 检查件 `~/work/checks/CheckTensorRankBacktrack.agda`（243 行; 旧的 CheckTensorRankTree.agda 已删）; oracle 壬 ALL_PASS（重放六棵树 + 两组负对照）; 测试 25 项; %s。'
       '**余**: d = 2 还差 3 条直线（3 / 6 / 9, M50 直接给）与 7 个展平面（界 6 / 9; 数值上 y-展平秩 = 界, 所以只要一条「y-展平的 b×b 子矩阵可逆 ⟹ 至少 b 项」的通用引理, 形状同 M45 的 FlattenRows）; '
       'F-T8b 搬运引理未做（d = 3 起的叶子指向平面, 离不开）; 重条目路线未定。**不改进全空间内核下界（仍 11）**。教训见 [[agda-29-nightly-cubical-pitfalls]] 的 M49–M51 条。\n') % (commit, full)
open(p, 'w', encoding='utf-8').write(s + add)
s2 = open(p, encoding='utf-8').read()
assert len(s2) == len(s) + len(add) and s2.count('**F-T8 启动') == 1

# 2) 坑集
p = D + 'agda-29-nightly-cubical-pitfalls.md'
s = open(p, encoding='utf-8').read()
assert s.count('（M49–M51, 2026-11-29') == 0
add = ('- **（M49–M51, 2026-11-29: 一般 mask 的回溯树 + d = 2 的六棵树）**: ① **两套编号方向**: 证书的 mask 从路径最早的一格数起, 我树里的 path-nth 从最新的一格数起; 照抄位置后内核在第一片这样的叶子上报 orth 不成立（T₂ ≡ T₀）—— 生成器里把换算写进注释, oracle 留负对照; '
       '② **隐式尺寸变量要在模式里细化**（坑 #13 的延伸）: `unskip (fsuc i₀) fzero ne = fzero` 造不出 `fzero : Fin r`, 要写 `unskip {suc r} …`（stdlib punchOut 同款）; 不细化时 unskip 卡住; '
       '③ **`_↑ˡ_` / `_↑ʳ_` 参数次序不同**: `i ↑ˡ n : Fin (m+n)`（Fin 在前）, `n ↑ʳ i : Fin (n+m)`（ℕ 在前）; inject+ / raise 已弃用; '
       '④ **同名顶层签名不能并存**: 新引理与旧模块的 BT / bt-sound 签名相同时查重拦下 → 取代并删旧件, 不是改名共存; '
       '⑤ **序的引理**: `<⇒≱ {x} {y}` 吃「x < y」与「y ≤ x」; `<⇒≤ hl : suc j ≤ L`, 再套 `≤-pred` 就多剥一层; `+-monoʳ-≤` 是右因子单调（m + a ≤ m + b）, `+-monoˡ-≤` 是左因子; `j + suc f` 在 j 是变量时不归约, 要 `+-suc`（方向: sym (+-suc j f) : suc (j+f) ≡ j + suc f）; '
       '⑥ 模块参数里相关的量（L 与 L′ = L−1）要在模块内定义绑定, 分开传时闭合等式接不上; '
       '⑦ **检查件里重述签名**: 隐式参数夹在显式参数之间时, 无子句的等式不能按位置绑定（WrongHidingInLHS）→ 写完整子句; 闭项路径的候选数 N 是元变量 → 给 `BPath 4 3` 的类型; 在 `Fin 1` 上写 injectivity 要显式匹配到 `fsuc fzero`（`pair (fsuc q)` 对变量 q 不归约）; '
       '⑧ 生成器: 叶子项列表按条目重置; `printf \'%%s\'` 不处理参数里的 `%%`; 树的最外层 node 必须缩进在 `tree =` 之下; '
       '⑨ **走树的「未挑走项」用单射枚举 + u + 深度 = L−1** 就不需要鸽笼原理, 也不需要「每一项都被枚举到」—— 只需内部节点深度 < L−1 保证 u ≥ 1。\n')
open(p, 'w', encoding='utf-8').write(s + add)
s2 = open(p, encoding='utf-8').read()
assert len(s2) == len(s) + len(add)

# 3) 索引
p = D + 'MEMORY.md'
s = open(p, encoding='utf-8').read()
a = '**F-T8 原型 M45–M48 ✅（2026-11-29, 未推送）**: degenerate（★ degen）与 backtracking（★ bt₁ / ★★ bt-sound, 只做 mask = 整条路径的树）两类叶子的通用形状 + 实例 5 片（轨道 19 / 22 ≥ 9, 28 / 63 / 11 ≥ 10, 后者深度 7）; 盘点: degenerate 380 条全是继承, 回溯 339 条里 mask 全等路径的 52 条（深度 ≥ 2 的 20 条）, 其余 287 条没有引理;'
assert s.count(a) == 1, s.count(a)
b = ('**F-T8 已启动（2026-11-29, 未推送）**: M45 / M46 = ★ degen / ★ bt₁ + 轨道 19 / 22 / 28 / 63; **M47 / M48 已退役**; '
     'M49 ★★ bt-sound = **一般 mask 的回溯树（与验证端格式一致, 含 ★ drops 多项同时丢弃、★ rank-pad′、★ inj-≤）**, M50 ★ line-bound≡（直线 ≥ 3·rk）, M51 = **d = 2 的 6 条回溯条目全部进内核**（轨道 8 / 11 / 13 / 14 / 16 / 17 ≥ 8 / 10 / 11 / 10 / 11 / 12）; '
     '盘点: 18.8M 叶子的 99.4% 在 d = 4 / 5 的 271 条重条目里（逐片不可行, 路线未定）, 不同叶子子空间极少; 余 d = 2 的 3 条直线 + 7 个展平面、F-T8b 搬运引理;')
s = s.replace(a, b)
a = '+ M45–M48 增补（'
assert s.count(a) == 1
s = s.replace(a, '+ M49–M51 增补（两套编号方向 / 隐式尺寸在模式里细化 / _↑ˡ_ 与 _↑ʳ_ 次序不同 / 同名签名不能并存 / 序的引理 / 单射枚举不用鸽笼）+ M45–M48 增补（')
open(p, 'w', encoding='utf-8').write(s)
s2 = open(p, encoding='utf-8').read()
assert s2.count('F-T8 已启动') == 1 and s2.count('M49–M51 增补') == 1
print('记忆同步完成:', commit, '|', full)
