
# ---- 壬: d = 2 的六棵回溯树（M49–M51）----
D2_TREES = (8, 11, 13, 14, 16, 17)


def replay_tree_full(orbits, archive, base, F, idx):
    """壬: 重放轨道 idx 的回溯树, 数出内部节点, 并按内核的读法（path-nth 从最新的一格数起）整理每片叶子。
    返回 (界, 约束行数, V 的基, 候选泛函, 叶子数, 内部节点数, 部分 mask 的叶子数, 叶子表);
    叶子表的每项 = (路径, 证书 mask 位置（从最早数起）, 内核 M 的值（从最新数起）, 直线坐标 h, 3·rk(M), 目标轨道, 目标界)"""
    o = [q for q in orbits if q["index"] == idx][0]
    rows = list(o["rows"])
    rows9 = rows9_of(F, rows)
    B = nullspace3(rows9, 9)
    minimal = F.build_minimal_fq(rows)
    M9 = rows9_of(F, minimal)
    W = [tuple(ip3(b, m) for b in B) for m in M9]                # 候选限制到 V 上的泛函
    index_of = {tuple(q["rows"]): q for q in orbits}
    pr = base.decode_proof(archive[idx])
    leaves = []
    nodes = [0]
    pi = [0]

    def dfs(max_idx, path):
        p = pi[0]
        size = pr["sizes"][p]
        n = len(path)
        if n == size:
            mask = pr["masks"][p]
            pos = [q for q in range(n) if (mask >> q) & 1]
            assert pos and pos[-1] == n - 1                         # 验证端: mask 必含最新一项
            hs = nullspace3([list(W[path[q]]) for q in pos], len(B))
            assert len(hs) == 1, (idx, path, pos)
            h = hs[0]
            vec9 = tuple(sum(h[j] * B[j][t] for j in range(len(B))) % 3 for t in range(9))
            rk = rank3([[vec9[3 * r + c] for c in range(3)] for r in range(3)], 3)
            ext = rows + [minimal[path[q]] for q in pos]
            tgt = index_of[tuple(F.canonical_from_witness_fq(ext, pr["queries"][p], pr["stores"][p]))]
            assert same_line(vec9, nullspace3(rows9 + [M9[path[q]] for q in pos], 9)[0])
            assert 3 * rk == tgt["rank_lower_bound"], (idx, path, rk, tgt["rank_lower_bound"])
            leaves.append((tuple(path), tuple(pos), tuple(n - 1 - q for q in pos), tuple(h), 3 * rk,
                           tgt["index"], tgt["rank_lower_bound"]))
            pi[0] += 1
            return
        nodes[0] += 1
        for i in range(max_idx + 1):
            path.append(i)
            dfs(i, path)
            path.pop()

    dfs(len(minimal) - 1, [])
    assert pi[0] == len(pr["sizes"])
    partial = sum(1 for (path, pos, _, _, _, _, _) in leaves if len(pos) != len(path))
    return (o["rank_lower_bound"], len(rows), B, tuple(W), len(leaves), nodes[0], partial, tuple(leaves))


def check_bt_tree_negatives(orbits, archive, base, F, idx):
    """壬的负对照。返回 (负对照 1, 负对照 2):
    负对照 1 = M 的值照抄证书方向（从最早数起）而 path-nth 仍从最新数起时, 内核读出的 mask 候选与证书不同的叶子数
    （我第一版就是这样写的, 内核在第一片这样的叶子上报 orth 不成立）;
    负对照 2 = 候选向量直接取证书候选的前两个数字（不取泛函 ⟨B_k, m_i⟩）时, 与证书叶子不同的直线数"""
    o = [q for q in orbits if q["index"] == idx][0]
    rows = list(o["rows"])
    rows9 = rows9_of(F, rows)
    B = nullspace3(rows9, 9)
    minimal = F.build_minimal_fq(rows)
    M9 = rows9_of(F, minimal)
    W = [tuple(ip3(b, m) for b in B) for m in M9]
    W_raw = [(m[0], m[1]) for m in M9]
    pr = base.decode_proof(archive[idx])
    neg1 = neg2 = 0
    pi = [0]

    def dfs(max_idx, path):
        nonlocal neg1, neg2
        p = pi[0]
        n = len(path)
        if n == pr["sizes"][p]:
            mask = pr["masks"][p]
            pos = [q for q in range(n) if (mask >> q) & 1]
            cert_cands = [path[q] for q in pos]
            kernel_cands = [path[n - 1 - q] for q in pos]            # 内核读法（M 取证书方向时）
            neg1 += kernel_cands != cert_cands
            hs = nullspace3([list(W_raw[path[q]]) for q in pos], len(B))
            wrong = (len(hs) == 1 and same_line(
                tuple(sum(hs[0][j] * B[j][t] for j in range(len(B))) % 3 for t in range(9)),
                nullspace3(rows9 + [M9[path[q]] for q in pos], 9)[0]))
            neg2 += (not wrong)
            pi[0] += 1
            return
        for i in range(max_idx + 1):
            path.append(i)
            dfs(i, path)
            path.pop()

    dfs(len(minimal) - 1, [])
    assert pi[0] == len(pr["sizes"])
    return neg1, neg2

