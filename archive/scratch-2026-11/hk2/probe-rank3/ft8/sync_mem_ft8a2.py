# 用法: sync_mem_ft8a2.py <提交短哈希> <全量测试一行>
import sys
commit, full = sys.argv[1], sys.argv[2]
D = '/Users/zesheng/.zcode/cli/memories/projects/discrete-mathematics-5a211bdbb803d7ed/memory/'

p = D + 'matrix-rank-proof-line-c.md'
s = open(p, encoding='utf-8').read()
assert s.count('**F-T8a ✅ 收口') == 0
add = ('\n\n**F-T8a ✅ 收口（2026-11-29, 本地提交 `%s` 未推送; PROVEN §三十五）**: **证书里 1 ≤ d ≤ 2 的 17 条全部是内核定理**（直线 3 + 平面 14 = flatten 7 + forced 1 + backtracking 6; 界与证书逐条相同; 检查件 `~/work/checks/CheckTensorRankPlaneFlat.agda` ⑤ 把 17 条并排）。'
       'M52 `TensorRankSubmatrixGF3.agda`（88 行）: ★ module SubMatrix —— y-展平的 b×b 子矩阵有右逆 ⟹ b 行线性无关 ⟹ 至少 b 项（M45 FlattenRows 的一般化, 两件并存）; '
       'M53 `TensorRankPlaneFlatGF3.agda`（1363 行, 生成器 `/tmp/hk2/probe-rank3/ft8/gen/gen_m53.py`）: 直线 1 / 2 / 3 ≥ 3 / 6 / 9（line-bound≡）, 展平平面 4 / 6 ≥ 6、7 / 9 / 10 / 12 / 15 ≥ 9（SubMatrix）。'
       '数值事实: 七个平面的 y-展平秩都恰好等于界（循环展平秩 4: (2,6,3), 7 / 9: (2,9,6), 其余 (2,9,9)）, 所以不需要轮换; 界 6 的两条基矩阵都是秩 1, 取 a ≠ 0 的 6 行。oracle 癸 ALL_PASS; 测试 28 项; %s。'
       '**这些界只针对证书里的规范子空间**; d = 3 起要用搬运引理（F-T8b, 未做）。**下一步 = F-T8b**: 对群作用 g（GL₃ × GL₃ 与转置）, T 限制到 gV 与限制到 V 同秩; 然后 d = 3 的 84 条（38 回溯 + 41 degenerate + 4 flatten + 1 forced 已有）。**不改进全空间内核下界（仍 11）**。\n') % (commit, full)
open(p, 'w', encoding='utf-8').write(s + add)
s2 = open(p, encoding='utf-8').read()
assert len(s2) == len(s) + len(add) and s2.count('**F-T8a ✅ 收口') == 1

p = D + 'agda-29-nightly-cubical-pitfalls.md'
s = open(p, encoding='utf-8').read()
assert s.count('（M52–M53, 2026-11-29') == 0
add = ('- **（M52–M53, 2026-11-29: y-展平的子矩阵证书）**: ① cong 的方向看目标两端: 目标 Σ κ ⊗ G ≡ T₀ 而 read 左边是 TH → 要 `sym (read …)`; 从 `ix B` 搬到带 δ 的和要 `sym (sumFin-δ …)`（rank-cong 的源是 ρ 的张量）; '
       '② `SL-eval` 右端是「矩阵元 ⊗ [b = k]」, SubMatrix 的读法是「[b = k] ⊗ 矩阵元」→ 一次 ⊗-comm; ③ `par B c` 的 c 是系数向量（Fin 1 上写 `λ k → δc fzero k`）; ④ `module SubMatrix` 的第二参数 b 显式, 不能漏; '
       '⑤ 测试里的常量名撞车（`AGDA_SUB` 已被 Matrix3SubspaceGF3 的测试占用 → 旧测试当场报签名缺失）; `str.maketrans` 返回表, 用 `str(n).translate(表)`。\n')
open(p, 'w', encoding='utf-8').write(s + add)

p = D + 'MEMORY.md'
s = open(p, encoding='utf-8').read()
a = '余 d = 2 的 3 条直线 + 7 个展平面、F-T8b 搬运引理;'
assert s.count(a) == 1, s.count(a)
s = s.replace(a, '+ M52 ★ module SubMatrix（y-展平子矩阵有右逆 ⟹ ≥ b 项）+ M53 直线 3 / 展平面 7 ⇒ **F-T8a ✅: 1 ≤ d ≤ 2 的 17 条全部是内核定理**（只对证书的规范子空间）; 余 F-T8b 搬运引理（d = 3 起必需）、F-T8c / d;')
open(p, 'w', encoding='utf-8').write(s)
print('记忆同步完成:', commit, '|', full)
