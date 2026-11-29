// 只核全可逆子空间（r = 3）在全空间的最大维数（穷举, 快）; 并对 r = 2 给一个 6 维无秩 1 子空间的见证 + 穷举验证它不可再扩。
#define main e_bound_main_unused
#include "e_bound.cc"
#undef main
int main() {
    pw3[0] = 1; for (int i = 1; i < 10; i++) pw3[i] = pw3[i - 1] * 3;
    for (int x = 0; x < 27; x++) for (int y = 0; y < 27; y++) { int q = 0; for (int k = 0; k < 3; k++) q += ((x / pw3[k]) % 3 + (y / pw3[k]) % 3) % 3 * pw3[k]; T27[x][y] = q; }
    for (int c = 0; c < M; c++) { int t = c; for (int i = 0; i < 9; i++) { dig[c][i] = t % 3; t /= 3; } ch[0][c] = c % 27; ch[1][c] = (c / 27) % 27; ch[2][c] = c / 729; pivc[c] = -1; for (int i = 8; i >= 0; i--) if (dig[c][i]) { pivc[c] = i; break; } }
    for (int c = 0; c < M; c++) { rk[c] = rank3(c); dbl[c] = add(c, c); }
    std::vector<int> els(M); for (int c = 0; c < M; c++) els[c] = c;
    // r = 3: 穷举
    { std::vector<int> cand; for (int e : els) { if (!e || rk[e] < 3) continue; if (dig[e][pivc[e]] == 1) cand.push_back(e); }
      std::sort(cand.begin(), cand.end()); best = 0; dfs(U(), cand, 3);
      std::printf("全空间, 全可逆子空间: 穷举最大维数 d3 = %d\n", best); }
    // r = 2: 见证（贪心找到的 6 维）+ 穷举验证不可再扩
    { const char* B[6] = {"110011121", "011110010", "000101121", "220112210", "221221212", "122112020"};
      U u; for (int k = 0; k < 6; k++) { int c = 0; for (int j = 0; j < 9; j++) c += (B[k][j] - '0') * pw3[j]; u = extended(u, c); }
      bool ok = true; int n2 = 0, n3 = 0; for (int e : u.els) { if (rk[e] < 2) ok = false; if (rk[e] == 2) n2++; else n3++; }
      std::printf("见证: span 的维数 %zu, 非零元 %zu 个, 全部秩 ≥ 2: %d (秩 2 的 %d 个, 秩 3 的 %d 个)\n", u.rows.size(), u.els.size(), (int)ok, n2, n3);
      int ext = 0; for (int v = 1; v < M; v++) if (rk[v] >= 2 && canAdd(u, v, 2)) ext++;
      std::printf("穷举全部候选: 能把它再扩一维的向量个数 = %d\n", ext); }
    return 0;
}
