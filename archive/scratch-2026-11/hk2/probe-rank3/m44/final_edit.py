import os
ROOT = '/Users/zesheng/work/discrete-mathematics'


def rw(path, pairs):
    s = open(path, encoding='utf-8').read()
    for a, b in pairs:
        assert s.count(a) == 1, (os.path.basename(path), a[:50], s.count(a))
        s = s.replace(a, b)
    with open(path, 'w', encoding='utf-8') as fh:
        fh.write(s)
    print(os.path.basename(path), len(s.encode('utf-8')))


rw(os.path.join(ROOT, 'PROVEN.md'), [
    ("{{FULLTEST}}", "全量 231 项，286.562 秒，OK (skipped=2)。"),
    ("- 主链里 `block` 要部分应用 `(block c a b k′ k)`——p 由后面的 λ 绑定，不能一并填上。\n",
     "- 主链里 `block` 要部分应用 `(block c a b k′ k)`——p 由后面的 λ 绑定，不能一并填上。\n"
     "- 读数先算后写（又两次）：检查件里把轨道 5 第 0 项在 c 全 1 处的读数写成 0（实为 1）；"
     "测试里把项的次序写成按列为外层（实为按块为外层），后者是全量测试抓到的，改正后重跑。\n"),
])
rw('/tmp/hk2/commit-m44.txt', [
    ("全量 FULLTEST_COUNT 项 FULLTEST_TIME 秒 OK", "全量 231 项 286.562 秒 OK (skipped=2)"),
    ("- sumFin 在 Fin P 上展开带零尾 ⊕ T₀, 环表达式照实镜像\n",
     "- sumFin 在 Fin P 上展开带零尾 ⊕ T₀, 环表达式照实镜像\n"
     "- 测试里一条手写期望的次序写错（按块为外层, 不是按列）, 全量测试抓到后按程序读数改正并重跑\n"),
])
