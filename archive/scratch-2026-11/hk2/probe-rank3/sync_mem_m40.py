#!/usr/bin/env python3
# 记忆同步（M40 完成: F27 容量; 新坑）。DRY=1 只检查锚点。COMMIT 环境变量给提交哈希（可空）。
import os

DRY = os.environ.get('DRY') == '1'
COMMIT = os.environ.get('COMMIT', '')
MEM = '/Users/zesheng/.zcode/cli/memories/projects/discrete-mathematics-5a211bdbb803d7ed/memory'


def rw(name, pairs, append=None):
    path = os.path.join(MEM, name)
    s = open(path, encoding='utf-8').read()
    if DRY:
        for old, new in pairs:
            c = s.count(old)
            print(('OK   ' if c == 1 else 'FAIL ') + '%s ×%d: %s' % (name, c, old[:40]))
        if append:
            print(('OK   ' if append[0] not in s else 'FAIL ') + '%s append-marker present=%s' % (name, append[0] in s))
        return
    n0 = len(s.encode('utf-8'))
    for old, new in pairs:
        assert s.count(old) == 1, (name, old[:50], s.count(old))
        s = s.replace(old, new)
    if append:
        marker, txt = append
        assert marker not in s, (name, '已追加过')
        s = s.rstrip('\n') + '\n\n' + txt + '\n'
    with open(path, 'w', encoding='utf-8') as fh:
        fh.write(s)
    print('%s: %d → %d 字节' % (name, n0, len(s.encode('utf-8'))))


WHERE = ('本地提交%s未推送; PROVEN §二十九' % ((' `' + COMMIT + '`') if COMMIT else ''))

PROGRESS = (
    "**M40 ✅ = `Matrix3F27GF3.agda`（328 行）, 2026-11-28, " + WHERE + "**: V = F27 = span{I, N, N²}（N 是 x³ + 2x + 2 的友矩阵; "
    "★ F27-det: 27 个行列式逐个算, 26 个非零元全可逆; F27-inj; H₈）, W = F27^⊥（六个生成元 w, orth 十八条 refl; "
    "W-eq 三条定义方程可判定; W-eq→span: 第 2 行由方程定出 a₂₂ = −(a₀₀+a₁₁)、a₂₀ = a₀₀−a₀₁−a₁₂、a₂₁ = −(a₀₂+a₁₀+a₁₂)）; "
    "★★ F27-cap: 任何 r 项分解里首因子落在 W 里的项数 N 满足 N + 11 ≤ r（cap-sub d=6 u=2 n=8; 余维 3 的实例, "
    "初等机制在全空间之外取到 11 的那一类, 原先只是路线推测——立项书猜的是「含 F27 的超平面/平面」, 实际是 V = F27 本身）。"
    "Laderman 上 N = 1（第 15 项 000201200; 检查件 `~/work/checks/CheckMatrix3F27.agda` 里内核归约出同一个数）, 12 ≤ 23 余 11。"
    "「W-eq = F27^⊥」只做了数值核对（729 = 3⁶ 个矩阵全部正交）, 没进内核。oracle 丁 + 测试加到 10 项。**不改进数字**。"
)

OLD_NEXT = "**下一步候选（等用户定, 都不改进数字）**: M40 具体子空间实例（span{I, N, N²} 全可逆 ⟹ 含它的超平面/平面上 N + 11 ≤ r [未验证·路线推测]）或 F-T7s 试验田。"
NEW_NEXT = ("M40 已于同日完成（见下）。**下一步候选（等用户定, 都不改进数字）**: F-T7s forced product 试验田, 或 F-T8（含强版 F-T7, 大且不确定）。")

PIT = (
    "- **（M40, 2026-11-28: F27 容量）**: ① `par B c i j`（sumFin）与去掉零尾的读法只**命题**相等——`x ⊕ T₀` 对变元 x 不归约, "
    "要经 `par-pick`（sumFin-sum₃）并用 `sym` 接到 tri₀ 这类以显式三项为前提的引理上（我把方向写反一次）。"
    "② 带字面量的前提不要用「先化简零项再 ⊕-identity」的链, 直接一条求解器: `x := (x :* conₜ T₁) :+ ((y :* conₜ T₀) :+ (z :* conₜ T₀))`（整系数环恒等式）。"
    "③ `with x | y | z` 只能细化**目标里语法出现**的变量: 目标是 `det₃ (par-val x y z)` 时可行, 是 `det₃ (par F27 c)`（c 的分量藏在定义下面）时不行——"
    "所以定理写成对显式三值的版本（F27-det）, 再用 det₃-ext + 逐分量 cong 接回一般的 c（F27-det-par）, 不需要函数外延。"
    "④ 生成器里格式化函数 `re.sub(r'  +', ' ')` 会毁掉带换行的求解器文本的缩进: 先格式化、后用占位符代入。"
    "⑤ `c s = a (i , j)`: 括号在位置对外面; 多个名字共用一行签名（`e₁ e₂ e₃ : …`）时测试的 sig_in 只认行首那个。"
    "⑥ 数值先算再写（第三回）: Laderman 落在 W 里的项我猜第 6 项, 实测第 15 项。"
)

rw('matrix-rank-proof-line-c.md', [(OLD_NEXT, NEW_NEXT)], append=('M40 ✅ = `Matrix3F27GF3.agda`', PROGRESS))
rw('agda-29-nightly-cubical-pitfalls.md', [], append=('（M40, 2026-11-28: F27 容量）', PIT))
rw('MEMORY.md', [(
    "都不改进数字; 余 M40（F27 实例）或 F-T7s。",
    "都不改进数字; **M40 ✅ F27 容量**（V = F27 全可逆 3 维, W = F27^⊥: ★★ F27-cap, 首因子落在 W 里的项数 N + 11 ≤ r; Laderman 上 N = 1; 余维 3 的实例; "
    "「W-eq = F27^⊥」只做了数值核对）; 余 F-T7s 试验田（等用户定）。")])
