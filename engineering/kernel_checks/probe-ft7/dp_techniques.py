#!/usr/bin/env python3
# 动态规划: 把证书界分解成「叶子 + 递归代换」, 分离各类叶子的贡献（分析用, 不进仓库）。
#   对每个轨道 V（V = W^⊥, 用证书的零化子基表示）:
#     递归（代换, 一次只消一项的松弛版; 框架的回溯能一次消掉落在同一个 W 里的多项）: L(V) ≥ 1 + min_{H ⊂ V 超平面} L(H)
#   变体 A: 叶子取证书里非 backtracking 的轨道的界（应当复现全部证书界 —— 自检）
#   变体 B: 只用 flatten 叶子（矩阵秩）; forced / degenerate 的轨道也按递归处理
#   变体 C: flatten + forced 叶子
import os
import sys
from collections import defaultdict

ROOT = '/Users/zesheng/work/discrete-mathematics'
sys.path.insert(0, os.path.join(ROOT, 'engineering'))
import wang_capacity_probe as P

BIN = os.environ.get('ORBIT_LOOKUP', '/tmp/hk2/probe/orbit_lookup_repo')
N = 9


def complement(rows):
    """把 rows（W 的基, 独立）扩成 F₃⁹ 的一组基, 返回补空间的基"""
    M = [list(r) for r in rows]
    piv = []
    r0 = 0
    for c in range(N):
        p_ = next((i for i in range(r0, len(M)) if M[i][c] % 3), None)
        if p_ is None:
            continue
        M[r0], M[p_] = M[p_], M[r0]
        iv = 1 if M[r0][c] == 1 else 2
        M[r0] = [(x * iv) % 3 for x in M[r0]]
        for i in range(len(M)):
            if i != r0 and M[i][c] % 3:
                f = M[i][c]
                M[i] = [(x - f * y) % 3 for x, y in zip(M[i], M[r0])]
        piv.append(c)
        r0 += 1
    out = []
    for f in range(N):
        if f in piv:
            continue
        # 非主元列 f 的单位向量: W 的每一行在 f 处都是 0, 所以 e_f 不在 W 里 —— 这才是 W 的补空间
        #   （首版这里写成了 W^⊥ 的零空间基, 方向反了, 被带区分力的自检拦下）
        out.append([1 if k == f else 0 for k in range(N)])
    return out


def hyperplane_queries(wrows):
    """V = W^⊥ (W 的基 = wrows, c 行) 的全部超平面 H ⊂ V: 查表件要的行 = W 的基 ∪ {φ},
    φ 取 W 的补空间里的非零向量（每条直线一个代表, 首个非零系数为 1）: 共 (3^(9−c) − 1)/2 个"""
    comp = complement(wrows)
    v = len(comp)
    out = []
    for code in range(3 ** v):
        c_ = [(code // (3 ** k)) % 3 for k in range(v)]
        if not any(c_):
            continue
        first = next(k for k, x in enumerate(c_) if x)
        if c_[first] != 1:
            continue
        phi = [sum(c_[k] * comp[k][j] for k in range(v)) % 3 for j in range(N)]
        out.append([list(r) for r in wrows] + [phi])
    return out


def main():
    orbits = P.load_orbits()
    info = {o['index']: o for o in orbits}
    children = defaultdict(list)
    with P.LookupTool(BIN) as tool:
        queries, owner = [], []
        for o in orbits:
            if o['kind'] != 'backtracking':
                continue
            for rows in hyperplane_queries(o['rows']):
                queries.append(rows)
                owner.append(o['index'])
        print('递归节点 + 变体 B/C 需要补递归的 forced/degenerate 节点: 查询 %d 条' % len(queries), flush=True)
        # 变体 B/C 要给 forced/degenerate 轨道也找孩子: 单独再查一轮
        ans = tool.ask(queries, chunk=250)
        for (b, pos, qe, se), i in zip(ans, owner):
            children[i].append((pos, b))
        extra_q, extra_o = [], []
        for o in orbits:
            if o['kind'] in ('forced', 'degenerate'):
                for rows in hyperplane_queries(o['rows']):
                    extra_q.append(rows)
                    extra_o.append(o['index'])
        print('forced/degenerate 节点的孩子: 查询 %d 条' % len(extra_q), flush=True)
        if extra_q:
            ans2 = tool.ask(extra_q, chunk=250)
            for (b, pos, qe, se), i in zip(ans2, extra_o):
                children[i].append((pos, b))
        # 自检: 每个查询返回的界 = 该轨道的证书界
        for i, ch in children.items():
            for pos, b in ch:
                # 自检要有区分力: 返回的界 = 该轨道的证书界, 且余维 = 父节点余维 + 1（否则说明查错了方向）
                assert info[pos]['bound'] == b, (i, pos, b, info[pos]['bound'])
                assert info[pos]['codim'] == info[i]['codim'] + 1, (i, info[i]['codim'], pos, info[pos]['codim'])

    def dp(leaf_kinds):
        L = {}
        for o in sorted(orbits, key=lambda o: -o['codim']):       # 维数小的先算（孩子维数更小）
            i = o['index']
            best = o['bound'] if o['kind'] in leaf_kinds else 0
            ch = children.get(i, [])
            if ch:
                best = max(best, 1 + min(L[pos] for pos, _ in ch))
            L[i] = best
        return L

    res = {}
    for name, kinds in (('A 全部叶子', ('flatten', 'forced', 'degenerate')),
                        ('B 只用 flatten', ('flatten',)),
                        ('C flatten+forced', ('flatten', 'forced'))):
        L = dp(kinds)
        res[name] = L
    for codim in range(0, 9):
        row = []
        for name in res:
            vals = sorted(set(res[name][o['index']] for o in orbits if o['codim'] == codim))
            cert = sorted(set(o['bound'] for o in orbits if o['codim'] == codim))
            row.append('%s: %s' % (name[0], vals if vals != cert else '=%s' % cert))
        print('codim %d (V 维 %d): 证书 %s | %s' % (codim, 9 - codim, cert, ' | '.join(row)))
    LA = res['A 全部叶子']
    bad = [(o['index'], o['codim'], o['kind'], o['bound'], LA[o['index']]) for o in orbits if LA[o['index']] != o['bound']]
    print('变体 A 与证书不一致的轨道数:', len(bad), bad[:6])
    LB = res['B 只用 flatten']
    need = defaultdict(list)
    for o in orbits:
        if o['kind'] in ('forced', 'degenerate') and LB[o['index']] < o['bound']:
            need[o['codim']].append((o['kind'], o['bound'], LB[o['index']]))
    for c in sorted(need):
        from collections import Counter
        print('codim %d: 递归+flatten 补不回来的 forced/degenerate 轨道 %d 个; (kind, 证书界, 递归+flatten) 计数前几名: %s'
              % (c, len(need[c]), Counter(need[c]).most_common(5)))


if __name__ == '__main__':
    main()
