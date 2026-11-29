// e_bound.cc —— 初等机制（M36 的「维数 + 3·最小秩 − 1」+ 子空间加细）在 3×3 上对证书 736 个轨道的实际可达界。
//   E(V) = max_{U ⊆ V} (dim U + 3·minrank(U) − 1)
//        = max( dim V + 3·mr(V) − 1,  d₂(V) + 5,  d₃(V) + 8 ),
//   d_r(V) = V 里「非零元素秩都 ≥ r」的子空间的最大维数（按 RREF 规范形枚举, 每个子空间恰一次）。
// 用法: e_bound orbits.txt [最大轨道数]
// 分析用, 不进仓库; 结论以文档里记的数为准, 定理以 Agda 内核为准。
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <utility>
#include <vector>

const int M = 19683;
int pw3[10], rk[M], dbl[M];
int best;
unsigned char dig[M][9];      // dig[c][i] = c 的第 i 位（低位在前）
unsigned char ch[3][M];        // c 的三个 3 位块
int T27[27][27];               // 3 位块的模 3 加法
int pivc[M];                   // pivc[c] = 最高非零位（c ≠ 0）

int digit(int c, int i) { return dig[c][i]; }
int add(int a, int b) { return T27[ch[0][a]][ch[0][b]] + 27 * (T27[ch[1][a]][ch[1][b]] + 27 * T27[ch[2][a]][ch[2][b]]); }

int rank3(int c) {
    int a[3][3];
    for (int i = 0; i < 9; i++) { a[i / 3][i % 3] = c % 3; c /= 3; }
    int r = 0;
    for (int col = 0; col < 3 && r < 3; col++) {
        int p = -1;
        for (int i = r; i < 3; i++) if (a[i][col]) { p = i; break; }
        if (p < 0) continue;
        for (int j = 0; j < 3; j++) std::swap(a[p][j], a[r][j]);
        int inv = a[r][col] == 1 ? 1 : 2;
        for (int j = 0; j < 3; j++) a[r][j] = a[r][j] * inv % 3;
        for (int i = r + 1; i < 3; i++) if (a[i][col]) {
            int f = a[i][col];
            for (int j = 0; j < 3; j++) a[i][j] = ((a[i][j] - f * a[r][j]) % 3 + 3) % 3;
        }
        r++;
    }
    return r;
}

// 当前子空间 U: RREF 行、主元、全部非零元素
struct U {
    std::vector<int> rows, piv, els;
};

// 能否用 w 扩张: w 的主元大于 U 的所有主元、在 U 的主元处为 0、新元素秩都 ≥ r
bool canAdd(const U& u, int w, int r) {
    int pw = pivc[w];
    if (!u.piv.empty()) { if (pw <= u.piv.back()) return false; for (int p : u.piv) if (dig[w][p]) return false; }
    int n = (int)u.els.size();
    for (int c = 0; c < 2; c++) {
        int cw = c ? dbl[w] : w;
        for (int k = -1; k < n; k++) {
            int e = k < 0 ? cw : add(cw, u.els[k]);
            if (rk[e] < r) return false;
        }
    }
    return true;
}

U extended(const U& u, int w) {
    U v;
    int pw = pivc[w];
    for (int x : u.rows) {
        int d = digit(x, pw);
        if (d == 1) x = add(x, dbl[w]);        // x − w
        else if (d == 2) x = add(x, w);        // x − 2w = x + w
        v.rows.push_back(x);
    }
    v.rows.push_back(w);
    v.piv = u.piv; v.piv.push_back(pw);
    v.els = u.els;
    int n = (int)u.els.size();
    for (int c = 0; c < 2; c++) {
        int cw = c ? dbl[w] : w;
        for (int k = -1; k < n; k++) v.els.push_back(k < 0 ? cw : add(cw, u.els[k]));
    }
    std::sort(v.els.begin(), v.els.end());
    return v;
}

void dfs(const U& u, const std::vector<int>& cand, int r) {
    if ((int)u.rows.size() > best) best = (int)u.rows.size();
    // 规范顺序: 新行的编码大于上一行（主元更大的 RREF 行, 编码也更大）; 用二分直接跳到第一个候选
    std::vector<int>::const_iterator it = u.rows.empty() ? cand.begin() : std::upper_bound(cand.begin(), cand.end(), u.rows.back());
    for (; it != cand.end(); ++it) {
        int w = *it;
        if (canAdd(u, w, r)) dfs(extended(u, w), cand, r);
    }
}

int main(int argc, char** argv) {
    pw3[0] = 1; for (int i = 1; i < 10; i++) pw3[i] = pw3[i - 1] * 3;
    for (int x = 0; x < 27; x++) for (int y = 0; y < 27; y++) { int r = 0; for (int k = 0; k < 3; k++) r += ((x / pw3[k]) % 3 + (y / pw3[k]) % 3) % 3 * pw3[k]; T27[x][y] = r; }
    for (int c = 0; c < M; c++) { int t = c; for (int i = 0; i < 9; i++) { dig[c][i] = t % 3; t /= 3; } ch[0][c] = c % 27; ch[1][c] = (c / 27) % 27; ch[2][c] = c / 729; pivc[c] = -1; for (int i = 8; i >= 0; i--) if (dig[c][i]) { pivc[c] = i; break; } }
    for (int c = 0; c < M; c++) { rk[c] = rank3(c); dbl[c] = add(c, c); }
    { int cnt[4] = {0,0,0,0}; for (int c = 0; c < M; c++) cnt[rk[c]]++; if (cnt[0] != 1 || cnt[1] != 338 || cnt[2] != 8112 || cnt[3] != 11232) { std::fprintf(stderr, "秩表自检失败\n"); return 5; } }
    FILE* f = std::fopen(argv[1], "r");
    int nOrb; if (std::fscanf(f, "%d", &nOrb) != 1) return 2;
    int lim0 = argc > 2 ? std::atoi(argv[2]) : 0, lim = argc > 3 ? std::atoi(argv[3]) : nOrb;
    std::map<std::pair<int, int>, int> agg;    // (codim, bound) → 轨道数
    std::map<std::pair<int, int>, std::map<int, int>> aggE;   // (codim, bound) → {E: 个数}
    for (int t = 0; t < nOrb && t < lim; t++) {
        int idx, codim, bound, dim; if (std::fscanf(f, "%d %d %d %d", &idx, &codim, &bound, &dim) != 4) return 3;
        std::vector<int> basis(dim);
        for (int i = 0; i < dim; i++) { char s[16]; if (std::fscanf(f, "%15s", s) != 1) return 3; int c = 0; for (int j = 0; j < 9; j++) c += (s[j] - '0') * pw3[j]; basis[i] = c; }
        if (t < lim0) continue;
        // V 的全部元素
        std::vector<int> els; int tot = 1; for (int i = 0; i < dim; i++) tot *= 3;
        for (int code = 0; code < tot; code++) {
            int c = code, e = 0, k = 0;
            while (c) { int dgt = c % 3; if (dgt == 1) e = add(e, basis[k]); else if (dgt == 2) e = add(e, dbl[basis[k]]); c /= 3; k++; }
            els.push_back(e);
        }
        // 自检: 元素个数 = 3^dim、互不相同、含 0（首版把数字 0 当成 2 倍, 这三条都会挂）
        { std::vector<int> srt = els; std::sort(srt.begin(), srt.end());
          if ((int)srt.size() != tot || std::adjacent_find(srt.begin(), srt.end()) != srt.end() || srt[0] != 0) { std::fprintf(stderr, "自检失败: 轨道 %d\n", idx); return 4; } }
        int n1 = 0, n2 = 0, n3 = 0, mr = 4;
        for (int e : els) { if (rk[e] == 1) n1++; else if (rk[e] == 2) n2++; else if (rk[e] == 3) n3++; if (e && rk[e] < mr) mr = rk[e]; }
        int d[4] = {0, dim, 0, 0};
        for (int r = 2; r <= 3; r++) {
            std::vector<int> cand;   // 每条直线取一个代表: 最高位非零数字为 1
            for (int e : els) { if (!e || rk[e] < r) continue; if (dig[e][pivc[e]] == 1) cand.push_back(e); }
            std::sort(cand.begin(), cand.end());
            best = 0;
            if (argc > 5) { int P = std::atoi(argv[4]), K = std::atoi(argv[5]); for (size_t i = 0; i < cand.size(); i++) if ((int)(i % P) == K) dfs(extended(U(), cand[i]), cand, r); }
            else dfs(U(), cand, r);
            d[r] = best;
        }
        // d_r = 0 表示 V 里没有「非零元素秩都 ≥ r」的非零子空间, 这一项不贡献
        int E = dim > 0 ? dim + 3 * mr - 1 : 0;
        if (d[2] > 0) E = std::max(E, d[2] + 5);
        if (d[3] > 0) E = std::max(E, d[3] + 8);
        std::printf("%d %d %d %d %d %d %d %d %d %d %d\n", idx, codim, bound, dim, n1, n2, n3, d[2], d[3], E, mr); std::fflush(stdout);
        agg[{codim, bound}]++; aggE[{codim, bound}][E]++;
    }
    std::fprintf(stderr, "codim bound : 轨道数 ; {E: 个数}\n");
    for (auto& kv : agg) {
        std::fprintf(stderr, "%d %d : %d ; {", kv.first.first, kv.first.second, kv.second);
        for (auto& e : aggE[kv.first]) std::fprintf(stderr, "%d:%d, ", e.first, e.second);
        std::fprintf(stderr, "}\n");
    }
    return 0;
}
