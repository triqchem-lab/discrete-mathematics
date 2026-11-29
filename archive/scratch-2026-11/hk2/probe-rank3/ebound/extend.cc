// 旁证: 贪心找到的「非零元秩都 ≥ r」的子空间, 穷举全部候选向量试再扩一维。扩不动 ⟹ 这些样本是极大的。
#define main e_bound_main_unused
#include "e_bound.cc"
#undef main
#include <random>
#include <set>
int main(int argc, char** argv) {
    int r = argc > 1 ? std::atoi(argv[1]) : 2; int iters = argc > 2 ? std::atoi(argv[2]) : 300;
    pw3[0] = 1; for (int i = 1; i < 10; i++) pw3[i] = pw3[i - 1] * 3;
    for (int x = 0; x < 27; x++) for (int y = 0; y < 27; y++) { int q = 0; for (int k = 0; k < 3; k++) q += ((x / pw3[k]) % 3 + (y / pw3[k]) % 3) % 3 * pw3[k]; T27[x][y] = q; }
    for (int c = 0; c < M; c++) { int t = c; for (int i = 0; i < 9; i++) { dig[c][i] = t % 3; t /= 3; } ch[0][c] = c % 27; ch[1][c] = (c / 27) % 27; ch[2][c] = c / 729; pivc[c] = -1; for (int i = 8; i >= 0; i--) if (dig[c][i]) { pivc[c] = i; break; } }
    for (int c = 0; c < M; c++) { rk[c] = rank3(c); dbl[c] = add(c, c); }
    std::vector<int> S; for (int c = 1; c < M; c++) if (rk[c] >= r) S.push_back(c);
    std::mt19937 rng(24680);
    std::map<int, int> hist;   // 贪心达到的维数 → 轮数
    std::map<int, int> ext;    // 贪心维数 → 穷举能扩一维的轮数
    std::set<std::vector<int>> seen;
    for (int it = 0; it < iters; it++) {
        std::vector<int> order = S; std::shuffle(order.begin(), order.end(), rng);
        std::vector<int> rows, els(1, 0);
        for (int v : order) {
            std::vector<int> nv; bool ok = true;
            for (int c = 1; c < 3 && ok; c++) { int cv = c == 1 ? v : dbl[v]; for (int u : els) { int e = add(cv, u); if (rk[e] < r) { ok = false; break; } nv.push_back(e); } }
            if (ok) { if (std::find(els.begin(), els.end(), v) != els.end()) continue; rows.push_back(v); for (int e : nv) els.push_back(e); }
        }
        std::vector<int> key = rows; std::sort(key.begin(), key.end());
        hist[(int)rows.size()]++;
        if (seen.count(key)) continue;
        seen.insert(key);
        // 穷举扩一维
        bool grew = false;
        for (int v : S) {
            if (std::find(els.begin(), els.end(), v) != els.end()) continue;
            bool ok = true;
            for (int c = 1; c < 3 && ok; c++) { int cv = c == 1 ? v : dbl[v]; for (int u : els) { if (rk[add(cv, u)] < r) { ok = false; break; } } }
            if (ok) { grew = true; break; }
        }
        if (grew) ext[(int)rows.size()]++;
    }
    std::printf("r = %d: 贪心维数分布（轮数）:", r); for (auto& kv : hist) std::printf("  %d 维 ×%d", kv.first, kv.second); std::printf("\n");
    std::printf("       不同的子空间 %zu 个; 其中穷举还能再扩一维的:", seen.size());
    bool any = false; for (auto& kv : ext) { any = true; std::printf("  %d 维 ×%d", kv.first, kv.second); }
    std::printf("%s\n", any ? "" : "  无");
    return 0;
}
