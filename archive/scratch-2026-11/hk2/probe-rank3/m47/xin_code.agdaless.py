# ---- 辛: degenerate 与 backtracking 两类叶子的形状（M45–M48; 立项书 F-T8）----
# 约定: 证书条目的行是约束, V 是它们的零空间, 界是 ⟨3,3,3⟩ 限制到 V 之后的张量秩的下界;
#       首因子的数字下标是 3·行 + 列（独立核对器的 build_mul_tensor 也是这个读法）; 9 元组一律行优先。
CERT_V1 = os.path.join(os.path.dirname(os.path.abspath(__file__)), "wang_f3ext", "certs", "matrix_q03_n333_v1")
B5_TAB = PIECES5                                   # V₅ 的基 = 秩 1 块之和（与 M41 / M44 的 B₅ 同一张表）


def ip3(a, b):
    return sum(x * y for x, y in zip(a, b)) % 3


def rref3(rows, n):
    """GF(3) 上的行约化: 返回 (RREF, 主元列)"""
    R = [list(r) for r in rows]
    piv = []
    r = 0
    for c in range(n):
        p = next((i for i in range(r, len(R)) if R[i][c]), None)
        if p is None:
            continue
        R[r], R[p] = R[p], R[r]
        s = 1 if R[r][c] == 1 else 2
        R[r] = [(x * s) % 3 for x in R[r]]
        for i in range(len(R)):
            if i != r and R[i][c]:
                f = R[i][c]
                R[i] = [(x - f * y) % 3 for x, y in zip(R[i], R[r])]
        piv.append(c)
        r += 1
        if r == len(R):
            break
    return R, piv


def nullspace3(rows, n):
    """约束行的零空间的一组基（每个自由变量一个向量）"""
    R, piv = rref3(rows, n)
    out = []
    for f in [c for c in range(n) if c not in piv]:
        v = [0] * n
        v[f] = 1
        for r, p in enumerate(piv):
            v[p] = (-R[r][f]) % 3
        out.append(tuple(v))
    return out


def rank3(rows, n):
    return len(rref3(rows, n)[1])


def canonical3(w):
    """非零向量的规范代表: 第一个非零分量为 1"""
    fz = next(k for k in range(len(w)) if w[k])
    s = 1 if w[fz] == 1 else 2
    return tuple((x * s) % 3 for x in w)


def same_line(v, w):
    return canonical3(v) == canonical3(w)


def coords3(B, target):
    """Σ cₘ·B[m] = target 的系数向量（直接枚举 3^dim 组）"""
    sol = [c for c in itertools.product(range(3), repeat=len(B))
           if tuple(sum(c[m] * B[m][k] for m in range(len(B))) % 3 for k in range(9)) == target]
    assert len(sol) == 1, "坐标不唯一或不存在"
    return sol[0]


def basis_from_pieces(pieces, dim):
    """秩 1 块按所属基矩阵相加 = V 的基矩阵"""
    out = []
    for t in range(dim):
        acc = [0] * 9
        for (sg, u, v, tb) in pieces:
            if tb == t:
                m = H.as_mat9(H.eye(u, v))
                acc = [(acc[k] + sg * m[k]) % 3 for k in range(9)]
        out.append(tuple(acc))
    return out


def rows9_of(F, rows):
    return [tuple(F.digit(v, k) for k in range(9)) for v in rows]


def load_certificate():
    """读 v1 证书与回溯轨迹: 返回 (orbits, archive, wang_cert_check, wang_cert_check_fq)"""
    import wang_cert_check as base
    import wang_cert_check_fq as F
    F.P = 3
    orbits = base.parse_certificate(CERT_V1 + ".pb.txt")
    archive = base.load_btp(CERT_V1 + ".btp")
    return orbits, archive, base, F


def leaf_shape_stats(orbits, archive, base, F):
    """辛(1): 各类条数、degenerate 的目标、backtracking 的深度与 mask 形状、叶子总数"""
    kinds = {}
    for o in orbits:
        kinds[o["kind"]] = kinds.get(o["kind"], 0) + 1
    index_of = {tuple(o["rows"]): o for o in orbits}
    dtargets = {}
    inherit = 0
    for o in orbits:
        if o["kind"] != "degenerate":
            continue
        t = index_of[tuple(F.canonical_from_witness_fq(o["rows"] + [o["extra_constraint"]], o["query_elem"], o["store_elem"]))]
        key = (t["kind"], t["rank_lower_bound"])
        dtargets[key] = dtargets.get(key, 0) + 1
        inherit += t["rank_lower_bound"] == o["rank_lower_bound"]
    depth = {}
    full = full_deep = leaves = 0
    for o in orbits:
        if o["kind"] != "backtracking":
            continue
        pr = base.decode_proof(archive[o["index"]])
        sizes, masks = pr["sizes"], pr["masks"]
        assert all((m >> (s - 1)) & 1 for s, m in zip(sizes, masks)), "mask 必须选最新一项"
        depth[max(sizes)] = depth.get(max(sizes), 0) + 1
        leaves += len(sizes)
        if all(m == (1 << s) - 1 for s, m in zip(sizes, masks)):
            full += 1
            full_deep += max(sizes) >= 2
    return (tuple(sorted(kinds.items())), tuple(sorted(dtargets.items())), inherit, tuple(sorted(depth.items())),
            full, full_deep, leaves)


def check_degenerate_leaves(orbits, F):
    """辛(2): 轨道 19 / 22 的退化继承。
    返回 (19 的结果, 22 的结果, 负对照 = V₂₀ 的生成元里不在轨道 19 那个超平面里的个数);
    每个结果 = (约束行数, V 的维数, V₅ 在 V 的基上的坐标, V₅ ⊆ V, 证书的超平面包含 V₅, 目标轨道, 目标的技术, 目标的界, 本条的界)"""
    index_of = {tuple(o["rows"]): o for o in orbits}
    V5 = basis_from_pieces(B5_TAB, 2)
    V20 = basis_from_pieces(PIECES20, 3)

    def hyperplane(idx):
        o = [q for q in orbits if q["index"] == idx][0]
        ext9 = rows9_of(F, o["rows"] + [o["extra_constraint"]])
        tgt = index_of[tuple(F.canonical_from_witness_fq(o["rows"] + [o["extra_constraint"]], o["query_elem"], o["store_elem"]))]
        return o, ext9, tgt

    def one(idx, basis):
        o, ext9, tgt = hyperplane(idx)
        rows9 = rows9_of(F, o["rows"])
        B = nullspace3(rows9, 9)
        inside = all(ip3(b, r) == 0 for b in basis for r in rows9)
        s = [coords3(B, b) for b in basis] if inside else None
        contains = all(ip3(b, r) == 0 for b in basis for r in ext9)
        return (len(rows9), len(B), s, inside, contains, tgt["index"], tgt["kind"], tgt["rank_lower_bound"], o["rank_lower_bound"])

    neg = sum(not all(ip3(b, r) == 0 for r in hyperplane(19)[1]) for b in V20)
    return one(19, V5), one(22, V5), neg


def replay_tree(orbits, archive, base, F, idx):
    """按核对器的 DFS 重放一条 backtracking 条目的全部叶子: (路径, mask, 目标轨道, 目标的技术, 目标的界)"""
    index_of = {tuple(o["rows"]): o for o in orbits}
    o = [q for q in orbits if q["index"] == idx][0]
    rows = list(o["rows"])
    minimal = F.build_minimal_fq(rows)
    pr = base.decode_proof(archive[idx])
    out = []
    pi = [0]

    def dfs(max_idx, path):
        p = pi[0]
        size = pr["sizes"][p]
        if len(path) == size:
            mask = pr["masks"][p]
            ext = rows + [minimal[path[i]] for i in range(len(path)) if (mask >> i) & 1]
            t = index_of[tuple(F.canonical_from_witness_fq(ext, pr["queries"][p], pr["stores"][p]))]
            out.append((tuple(path), mask, t["index"], t["kind"], t["rank_lower_bound"]))
            pi[0] += 1
            return
        assert len(path) < o["rank_lower_bound"] - 1
        for i in range(max_idx + 1):
            path.append(i)
            dfs(i, path)
            path.pop()

    dfs(len(minimal) - 1, [])
    assert pi[0] == len(pr["sizes"])
    return o, rows, minimal, out


def check_bt_depth1(orbits, archive, base, F, idx):
    """辛(3): 一级回溯的轨道。
    返回 (约束行数, V 的维数, 候选数, 这些泛函在 V 里的类数, 每个超平面 2 维且堆叠秩 3, 叶子数, 全是深度 1, 全是 popcount 1,
            目标界的集合, 最小闭合值, 本条的界, 负对照 = 声明 11 时不闭合的叶子数)"""
    o, rows, minimal, leaves = replay_tree(orbits, archive, base, F, idx)
    rows9 = rows9_of(F, rows)
    B = nullspace3(rows9, 9)
    M9 = rows9_of(F, minimal)
    W = [tuple(ip3(b, m) for b in B) for m in M9]            # 候选限制到 V 上的泛函
    stacked_ok = True
    for w in W:
        A = nullspace3([list(w)], len(B))                    # 超平面在 V 的基上的坐标（2 行）
        rowsH = [[sum(A[x][m] * B[m][3 * kp + a] for m in range(len(B))) % 3 for a in range(3)]
                 for x in range(2) for kp in range(3)]      # 6 行 (x, k′), 每行是矩阵的第 k′ 行
        stacked_ok = stacked_ok and len(A) == 2 and rank3(rowsH, 3) == 3
    best = min(bin(m).count("1") + b for (_, m, _, _, b) in leaves)
    return (len(rows), len(B), len(minimal), len({canonical3(w) for w in W}), stacked_ok, len(leaves),
            all(d == 1 for (p, m, _, _, _) in leaves for d in [len(p)]),
            all(bin(m).count("1") == 1 for (_, m, _, _, _) in leaves),
            tuple(sorted({b for (_, _, _, _, b) in leaves})), best, o["rank_lower_bound"],
            sum(bin(m).count("1") + b < 11 for (_, m, _, _, b) in leaves))


def check_bt_orbit11(orbits, archive, base, F):
    """辛(4): 轨道 11 的深度 7 的树。
    返回 (约束行数, V 的维数, 候选的泛函, 直线的坐标, 四个矩阵的秩, 四条直线上的循环展平界, 证书的叶子, 最小闭合值, 本条的界,
            负对照 = 把候选的数字直接当成 V 里坐标时与证书叶子不同的直线数, 负对照 = 链截到深度 6 的闭合值)"""
    o, rows, minimal, leaves = replay_tree(orbits, archive, base, F, 11)
    rows9 = rows9_of(F, rows)
    B = nullspace3(rows9, 9)
    M9 = rows9_of(F, minimal)
    W = [tuple(ip3(b, m) for b in B) for m in M9]
    Hs, ranks, flats, wrong = [], [], [], 0
    base_tensor = base.build_mul_tensor(3, 3, 3)
    for i, w in enumerate(W):
        hs = nullspace3([list(w)], len(B))
        assert len(hs) == 1
        Hs.append(hs[0])
        vec9 = tuple(sum(hs[0][k] * B[k][j] for k in range(len(B))) % 3 for j in range(9))
        assert same_line(vec9, nullspace3(rows9 + [M9[i]], 9)[0]), "直线 ≠ (约束行 ∪ {m_i}) 的零空间"
        ranks.append(rank3([[vec9[3 * r + c] for c in range(3)] for r in range(3)], 3))
        t = F.apply_constraints_fq(base_tensor, rows + [minimal[i]], 9, 9, 9)
        flats.append(F.rank_lower_bound_flatten_fq(t, 9, 9, 9, 9))
        # 负对照的读法: 取候选的前 dim 个数字当坐标
        trunc = tuple(M9[i][k] for k in range(len(B)))
        hs2 = nullspace3([list(trunc)], len(B))
        vec2 = tuple(sum(hs2[0][k] * B[k][j] for k in range(len(B))) % 3 for j in range(9)) if len(hs2) == 1 else None
        wrong += vec2 is None or not same_line(vec2, vec9)
    best = min(bin(m).count("1") + b for (_, m, _, _, b) in leaves)
    return (len(rows), len(B), tuple(W), tuple(Hs), tuple(ranks), tuple(flats), tuple(leaves), best, o["rank_lower_bound"],
            wrong, min(6 + leaves[0][4], best))


