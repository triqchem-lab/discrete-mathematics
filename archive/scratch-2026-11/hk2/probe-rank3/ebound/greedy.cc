// 贪心下界: 随机顺序反复扩张「非零元秩都 ≥ r」的子空间, 报告达到的最大维数（只是下界; 精确值由穷举给出）。
#define main e_bound_main_unused
#include "e_bound.cc"
#undef main
#include <random>
#include <chrono>
int main(int argc, char** argv) {
    int r = argc > 1 ? std::atoi(argv[1]) : 2; int iters = argc > 2 ? std::atoi(argv[2]) : 200;
    pw3[0] = 1; for (int i = 1; i < 10; i++) pw3[i] = pw3[i - 1] * 3;
    for (int x = 0; x < 27; x++) for (int y = 0; y < 27; y++) { int q = 0; for (int k = 0; k < 3; k++) q += ((x / pw3[k]) % 3 + (y / pw3[k]) % 3) % 3 * pw3[k]; T27[x][y] = q; }
    for (int c = 0; c < M; c++) { int t = c; for (int i = 0; i < 9; i++) { dig[c][i] = t % 3; t /= 3; } ch[0][c] = c % 27; ch[1][c] = (c / 27) % 27; ch[2][c] = c / 729; pivc[c] = -1; for (int i = 8; i >= 0; i--) if (dig[c][i]) { pivc[c] = i; break; } }
    for (int c = 0; c < M; c++) { rk[c] = rank3(c); dbl[c] = add(c, c); }
    std::vector<int> S; for (int c = 1; c < M; c++) if (rk[c] >= r) S.push_back(c);
    std::mt19937 rng(12345);
    int bestDim = 0; std::vector<int> bestRows;
    auto t0 = std::chrono::steady_clock::now();
    for (int it = 0; it < iters; it++) {
        std::vector<int> order = S; std::shuffle(order.begin(), order.end(), rng);
        std::vector<int> rows; std::vector<int> els;              // els 含 0
        els.push_back(0);
        for (int v : order) {
            if ((int)rows.size() >= 9) break;
            // 试加 v: 新元素 c·v + u
            std::vector<int> nv; bool ok = true;
            for (int c = 1; c < 3 && ok; c++) { int cv = c == 1 ? v : dbl[v]; for (int u : els) { int e = add(cv, u); if (rk[e] < r) { ok = false; break; } nv.push_back(e); } }
            if (!ok) continue;
            // 线性无关?
            if (std::find(els.begin(), els.end(), v) != els.end()) continue;
            rows.push_back(v); for (int e : nv) els.push_back(e);
        }
        if ((int)rows.size() > bestDim) { bestDim = (int)rows.size(); bestRows = rows; std::printf("  第 %d 轮: 找到维数 %d\n", it, bestDim); }
    }
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::printf("r = %d: 贪心最大维数 %d（%d 轮, %.1f 秒）; 一组基:\n", r, bestDim, iters, sec);
    for (int b : bestRows) { char s[10]; for (int i = 0; i < 9; i++) s[i] = '0' + dig[b][i]; s[9] = 0; std::printf("  %s\n", s); }
    return 0;
}
