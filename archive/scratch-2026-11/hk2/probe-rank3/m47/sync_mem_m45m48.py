# 用法: sync_mem_m45m48.py <提交短哈希> <全量测试一行>
import sys
commit, full = sys.argv[1], sys.argv[2]
D = '/Users/zesheng/.zcode/cli/memories/projects/discrete-mathematics-5a211bdbb803d7ed/memory/'

# 1) 立项 C 的项目记忆: 追加 M45–M48
p = D + 'matrix-rank-proof-line-c.md'
s = open(p, encoding='utf-8').read()
assert s.count('**M45–M48 ✅') == 0
add = ('\n\n**M45–M48 ✅ = 证书的 degenerate 与 backtracking 两类叶子的原型（立项书 F-T8, 2026-11-29, 本地提交 `%s` 未推送; PROVEN §三十三）**: '
       '用户要求「解决问题, backtracking 339 条和 degenerate 380 条还没有原型」。四件（全部 exit=0、0 postulate / 0 REWRITE / 0 洞、自身无警告）: '
       'M45 `TensorRankLeafGF3.agda`（308 行, 通用: ix / TB-ix / rank-ix / rank-coef / kill / kill-drop / rows-bound / rows-bound-y / ★ bt₁（一级回溯）/ '
       '★ module FlattenRows（每列 3 行独立 ⟹ 展平 9）/ ★ degen）; M46 `TensorRankLeaves3GF3.agda`（1326 行, 生成器: ★ V₁₉-bound′ / V₂₂-bound′ ≥ 9 经 V₅-bound; '
       '★ V₂₈-bound / V₆₃-bound ≥ 10）; M47 `TensorRankTreeGF3.agda`（258 行: ★ argmax / data BT / ★ res / ★ zero-sound / ★ sound / ★★ bt-sound —— '
       '**只做叶子的 mask = 整条路径的树**）; M48 `TensorRankLeaves2GF3.agda`（670 行, 生成器: 轨道 11 的深度 7 的树, ★★ V₁₁-bound ≥ 10）。'
       '**盘点（oracle 辛, 程序读数）**: 条目 15 / 2 / 380 / 339; degenerate 380 条全是继承（目标界 = 本条界; 指向 forced 10 条、backtracking 334 条、degenerate 36 条）; '
       '回溯最大深度分布 1:32 … 13:4; **mask 恰为整条路径的 52 条（深度 1 的 32 条 + 深度 ≥ 2 的 20 条）, 其余 287 条有部分 mask 的叶子**; 叶子总数 18,822,872; '
       '最顶上的界 17 是深度 1 的树, 9841 片叶子全指向界 16 的 backtracking 条目（要级联）。'
       '**语义纠正（三处, 先撞数值再读核对器源码）**: ① 证书的「极小约束」候选**不在 V 里**（与约束行内积非零; `build_minimal_fq` 取主元列上为零、首位为 1 的向量 = V^⊥ 的陪集代表）, '
       '起作用的是它限制到 V 上的泛函 ⟨B_k, m_i⟩——实例的候选用它, 超平面才与证书叶子（`约束行 ∪ {m_i}` 的零空间）相同（错读时四条直线全不同）; '
       '② 证书条目的「维数」= 约束行数, V = 零空间（轨道 19 / 22 / 28 / 63: 6 条、3 维; 轨道 11: 7 条、2 维）——我旧摘要里的「dim」数不可靠; '
       '核对器 `build_mul_tensor` 是 T[3i+j][3j+k][3k+i] = 1, 首因子下标 3·行 + 列, 与内核一致; ③ 回溯的路径项 = 假想分解的乘积项, 同一候选重复是设计（README §5.3）, 不能按线性无关约束数。'
       '**M47 的做法**: 不变量 = 每项的第一因子是「某候选在当前空间上的限制」的倍数（类、倍数）, 类 ≤ 上界; 内部节点用 argmax 取类最大的项, 它的类给出孩子, '
       'kill-drop 丢一项; 零项分解走不到叶子（zero-sound: 叶子的界 ≥ 1 而零张量只要 0 项）——这就是轨道 11「同一条约束重复七次」能走通的原因; '
       '第一因子恒零的项指到任意候选 n₁、倍数 0（要求候选非空, 验证端同样断言）。'
       '**核对**: 检查件 `~/work/checks/CheckTensorRankLeaf.agda`（135 行）/ `CheckTensorRankTree.agda`（164 行）exit=0; oracle 辛(1)–(5) ALL_PASS; 测试 23 项; %s。'
       '循环展平秩只到 6 / 6 / 9 / 9 / 9, 都低于内核的界。**余**: 287 条部分 mask 的回溯条目（需要「按单射族同时丢弃多项」的引理, 库内只有丢一项的）、级联的 degenerate 370 条与顶层 9841 片叶子; '
       '真实秩都 [直觉·未验证]（T₁₁ 已知 10 ≤ 秩 ≤ 12）。**不改进全空间内核下界（仍 11）**。教训见 [[agda-29-nightly-cubical-pitfalls]] 的 M45–M48 条。\n') % (commit, full)
open(p, 'w', encoding='utf-8').write(s + add)
s2 = open(p, encoding='utf-8').read()
assert len(s2) == len(s) + len(add) and s2.count('**M45–M48 ✅') == 1

# 2) 坑集: 追加 M45–M48 一条
p = D + 'agda-29-nightly-cubical-pitfalls.md'
s = open(p, encoding='utf-8').read()
assert s.count('（M45–M48, 2026-11-29') == 0
add = ('- **（M45–M48, 2026-11-29: 证书叶子的通用形状 + 深度 7 的回溯树）**: ① **定义名写在模式位置 = 新变量**（坑 #13 那条再现: `read₁ x₀ a b k′ k = refl` 里的 x₀ 不是 M48 的 `x₀ = fzero`, '
       '内核只报「闭项不相等」）——模式里写构造子; ② **奇迹模式在 --cubical 下不可靠**（坑 #1 再现: `(fsuc i″) ()` 报 ShouldBeEmpty, 合法构造子列出 `s≤s _` 与 `primHComp`）——'
       '写成函数 `no-s≤0 : ∀ m → suc m ≤ zero → ⊥`（这一层的 `()` 可靠）+ `no-lt₁`; ③ **在「函数给出的子树」上递归终止检查不认**（data 的 node 带孩子函数 `∀ i′ → … × BT …`）——'
       '按精确燃料 `j + f ≡ L` 做结构递归（`L ∸ j` 由 `m+[n∸m]≡n (<⇒≤ hl)` 给）, 内部节点 `suc j < L` 保证 f ≥ 1, leaf 因此带 `j < L`; 按项数递归的 `sound` 一次过; '
       '④ where 块里隐式 telescope 变量不可见（坑 #11 再现）: `{N} {L} {d}` 绑成模式; ⑤ 嵌套 with 之后的同层子句会被归到内层 with → 拆成 cls₀ / cls₁; '
       '⑥ `<-irrefl refl (…)` 的隐式 x 被第三个参数的左侧先统一 → 报 `suc j < suc j`; 用 `<⇒≱` + `m≤n⇒m≤1+n ≤-refl`; ⑦ `Data.Product` 不在 scope 时对子写法报「`, 不在 scope 里」; '
       '⑧ `_` 不能当函数参数占位（`hyp₇ = rows-bound-y TL _ rows₇ inj₇` 类型不匹配）→ 写 `hyp₇ ρ = …`; ⑨ `s≤s ≤-refl` 是 suc n ≤ suc n 不是 n ≤ suc n; stdlib 这版 `+-identityʳ n : n + zero ≡ n`, `sumFin-δ f i : Σ_j δc i j ⊗ f j ≡ f i`（δ 在前, 第二指标是求和指标）——方向别猜, 看报错; '
       '⑩ `rank-cong h ρ` 的 h 是「旧的 ≡ 新的」: 从 T 搬到 `Σ_k δc c k ⊗ T k y z` 要 `sym (sumFin-δ …)`; ⑪ **手填断言值三次被程序读数否掉**（degenerate 目标分布、轨道 22 的约束数 6 不是 7、反射子句计数）: 数字先让程序打印再写; '
       '⑫ 生成器括号: 每行括号净变化 + 末尾总深度为 0 的脚本检查, 手数三次都错; ⑬ Fin 上的序 `i ≤ j` 就是 `toℕ i ≤ toℕ j`, 可以直接用 ℕ 的 ≤-trans / s≤s; `Data.Nat.Base` 可整体 import 后用限定名 `Data.Nat.Base.suc`（`Data.Nat` 里 suc 重名, renaming 报 RepeatedNames）。\n')
open(p, 'w', encoding='utf-8').write(s + add)
s2 = open(p, encoding='utf-8').read()
assert len(s2) == len(s) + len(add)

# 3) 索引
p = D + 'MEMORY.md'
s = open(p, encoding='utf-8').read()
a = '余 F-T8 是否启动（等用户定）。'
assert s.count(a) == 1, s.count(a)
b = ('**F-T8 原型 M45–M48 ✅（2026-11-29, 未推送）**: degenerate（★ degen）与 backtracking（★ bt₁ / ★★ bt-sound, 只做 mask = 整条路径的树）两类叶子的通用形状 + 实例 5 片（轨道 19 / 22 ≥ 9, 28 / 63 / 11 ≥ 10, 后者深度 7）; '
     '盘点: degenerate 380 条全是继承, 回溯 339 条里 mask 全等路径的 52 条（深度 ≥ 2 的 20 条）, 其余 287 条没有引理; '
     '★ 语义纠正: 证书候选不在 V 里（用泛函 ⟨B_k, m_i⟩）, 「维数」= 约束行数, 路径项 = 乘积项。')
s = s.replace(a, b + a)
a = '+ M38/M39/M40 增补（'
assert s.count(a) == 1
s = s.replace(a, '+ M45–M48 增补（定义名在模式位置 = 新变量 / --cubical 下奇迹模式不可靠 → 写成函数 / 函数给出的子树上递归不终止 → 精确燃料 / 嵌套 with 的子句归属 / `<-irrefl` 的隐式统一顺序 / Data.Product 不在 scope 时报逗号 / stdlib 方向别猜 / 手填断言三次被否）+ M38/M39/M40 增补（')
open(p, 'w', encoding='utf-8').write(s)
s2 = open(p, encoding='utf-8').read()
assert s2.count('F-T8 原型 M45–M48 ✅') == 1 and s2.count('M45–M48 增补') == 1
print('记忆同步完成:', commit, '|', full)
