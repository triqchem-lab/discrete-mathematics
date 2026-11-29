#define main e_bound_main
#include "e_bound.cc"
#undef main
int main() {
    pw3[0] = 1; for (int i = 1; i < 10; i++) pw3[i] = pw3[i - 1] * 3;
    for (int c = 0; c < M; c++) { rk[c] = rank3(c); dbl[c] = add(c, c); }
    std::vector<int> els(M); for (int c = 0; c < M; c++) els[c] = c;
    for (int r = 2; r <= 3; r++) {
        std::vector<int> cand;
        for (int e : els) { if (!e || rk[e] < r) continue; int hi = -1; for (int i = 8; i >= 0; i--) if (digit(e, i)) { hi = i; break; } if (digit(e, hi) == 1) cand.push_back(e); }
        std::sort(cand.begin(), cand.end());
        best = 0; dfs(U(), cand, r);
        std::printf("全空间 r = %d: |cand| = %zu, 最大维数 = %d\n", r, cand.size(), best);
    }
    // 用 orbits.txt 里 codim 0 的那个轨道跑 main 的装配路径
    FILE* f = std::fopen("orbits.txt", "r"); int n; std::fscanf(f, "%d", &n);
    for (int t = 0; t < n; t++) {
        int idx, codim, bound, dim; std::fscanf(f, "%d %d %d %d", &idx, &codim, &bound, &dim);
        std::vector<int> basis(dim);
        for (int i = 0; i < dim; i++) { char s[16]; std::fscanf(f, "%15s", s); int c = 0; for (int j = 8; j >= 0; j--) c = c * 3 + (s[j] - '0'); basis[i] = c; }
        if (codim != 0) continue;
        std::printf("codim 0 轨道: dim %d, 基向量的编码:", dim); for (int b : basis) std::printf(" %d", b); std::printf("\n");
        std::vector<int> el; int tot = 1; for (int i = 0; i < dim; i++) tot *= 3;
        for (int code = 0; code < tot; code++) { int c = code, e = 0, k = 0; while (c) { e = add(e, (c % 3 == 1) ? basis[k] : dbl[basis[k]]); c /= 3; k++; } el.push_back(e); }
        std::printf("  元素个数 %zu (应为 19683)\n", el.size());
    }
    return 0;
}
