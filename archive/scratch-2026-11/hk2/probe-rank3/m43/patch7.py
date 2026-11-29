import os
ROOT = '/Users/zesheng/work/discrete-mathematics'


def rw(path, fn):
    s = open(path, encoding='utf-8').read()
    n0 = len(s.encode('utf-8'))
    s2 = fn(s)
    with open(path, 'w', encoding='utf-8') as fh:
        fh.write(s2)
    print('%s: %d → %d 字节' % (os.path.basename(path), n0, len(s2.encode('utf-8'))))


def gen(s):
    L = s.split('\n')
    i = next(k for k, l in enumerate(L) if l.startswith('--   与轨道 5 的差别: 那里独立性来自 6 个「干净」切片'))
    assert L[i + 1].startswith('--   必须用带修正项的组合把未知量从 a = 2 那一行里消掉, 独立性才到 9。'), L[i + 1]
    L[i:i + 2] = [
        '--   与轨道 5（M41）结构同构, 只是三行而不是两行: T₂₀ 那一部分在 x = 0、1、2 处分别是 2[a = 0]、[a = 1]、[a = 2]（各带 [b = k]）,',
        '--   未知量只进入 x = 0 那一行; 在 x = 2 那一行加上修正项 ΣE 把它消掉, 得到 9 个线性独立的组合（轨道 5 是两行、6 个, 同样的消法）。',
        '--   单靠不含未知量的切片不够: 这里是 x = 1、2 两行, 作为 z 的函数还是同一个, 只得 1。',
    ]
    return '\n'.join(L)


rw('/tmp/hk2/probe-rank3/m43/gen_m43.py', gen)


def rep1(s, a, b):
    assert s.count(a) == 1, (a[:50], s.count(a))
    return s.replace(a, b)


rw(os.path.join(ROOT, 'engineering/oracle_matrix_subspace_gf3.py'), lambda s: rep1(
    s,
    "—— 与轨道 5 不同: 这里「干净」的切片只有 2 个, 凑不满, 9 必须靠带修正项的组合;",
    "（与轨道 5 同样的消法: 未知量只进入 x = 0 那一行, 靠 x = 2 行上的修正项消掉; 这里三行得 9, 轨道 5 两行得 6）;"))


def proven(s):
    L = s.split('\n')
    i = next(k for k, l in enumerate(L) if l.startswith('- ★★ `res-bound₂₀`（9 ≤ r ∸ 3）。与轨道 5 的关键差别：'))
    assert L[i + 1].startswith('  必须取 (x, k) 的组合、在 x = 2 那一行加上修正项 ΣE，把未知量从 a = 2 那一行里消掉（★ `Wemb`），'), L[i + 1]
    assert L[i + 2].startswith('  得到 9 个线性独立的 y-切片'), L[i + 2]
    L[i:i + 2] = [
        '- ★★ `res-bound₂₀`（9 ≤ r ∸ 3）。做法与轨道 5 同构，只是三行而不是两行（M41 的 6 个也不是「干净」切片：那里 x = 0 行同样带 [k′ = 2]·E，',
        '  靠 x = 1 行上的修正项消掉）：取 (x, k) 的组合、在 x = 2 那一行加上修正项 ΣE，把未知量从 a = 2 那一行里消掉（★ `Wemb`），',
        '  得到 9 个而不是 6 个；单靠不含未知量的切片在这里不够（x = 1、2 两行作为 z 的函数是同一个，只得 1）。',
        '  （我先把这一处写成「轨道 5 靠干净切片、这里才需要修正项」，回看 M41 的 `row₀` / `Wemb` 后改正。）',
    ]
    return '\n'.join(L)


rw(os.path.join(ROOT, 'PROVEN.md'), proven)


def mem(s):
    a = "**与轨道 5 的差别**: 干净切片只有 2 个且作为 z 的函数相同, 凑不满——必须在 x = 2 那一行加修正项 ΣE 消掉未知量, 才有 9 个独立的 y-切片（★★ res-bound₂₀）。"
    b = ("**与轨道 5 结构同构、只是三行**: 未知量只进入 x = 0 那一行, 靠 x = 2 行上的修正项 ΣE 消掉（M41 的 6 个也不是「干净」切片, 同样的消法）, "
         "得 9 个独立的 y-切片（★★ res-bound₂₀）; 单靠干净切片在这里只得 1。我先把散文写成「轨道 5 靠干净切片、这里才需要修正项」, 回看 M41 的 row₀ / Wemb 后改正。")
    return rep1(s, a, b)


rw('/tmp/hk2/probe-rank3/sync_mem_m42m43.py', mem)
