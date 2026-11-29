#define main e_bound_main
#include "e_bound.cc"
#undef main
int main(int argc, char** argv) {
    pw3[0] = 1; for (int i = 1; i < 10; i++) pw3[i] = pw3[i - 1] * 3;
    for (int c = 0; c < M; c++) { rk[c] = rank3(c); dbl[c] = add(c, c); }
    // 自检 1: 秩表
    int cnt[4] = {0, 0, 0, 0}; for (int c = 0; c < M; c++) cnt[rk[c]]++;
    std::printf("秩分布 (0,1,2,3) = %d %d %d %d (应为 1 338 8112 11232)\n", cnt[0], cnt[1], cnt[2], cnt[3]);
    // 自检 2: 全可逆平面 span{A, B}, A = 022110100, B = 020100001 (行主序 9 位, 见 PROVEN §二十三 实测事实 4)
    auto code = [](const char* s) { int c = 0; for (int j = 8; j >= 0; j--) c = c * 3 + (s[j] - '0'); return c; };
    int A = code("022110100"), B = code("020100001");
    bool allinv = true; for (int x = 0; x < 3; x++) for (int y = 0; y < 3; y++) { if (!x && !y) continue; int e = add(x ? (x == 1 ? A : dbl[A]) : 0, y ? (y == 1 ? B : dbl[B]) : 0); if (rk[e] != 3) allinv = false; }
    std::printf("span{A,B} 全可逆: %d\n", (int)allinv);
    // 自检 3: 在这个 2 维空间上跑 DFS 的各步
    // cand: 两个基向量的直线代表
    int lo = A < B ? A : B, hi = A < B ? B : A;
    std::printf("A=%d B=%d; digit(B, piv(A)) = %d; piv(A)=%d piv(B)=%d\n", A, B, digit(B, 8), 0, 0);
    int pa = -1, pb = -1; for (int i = 8; i >= 0; i--) if (digit(A, i)) { pa = i; break; } for (int i = 8; i >= 0; i--) if (digit(B, i)) { pb = i; break; }
    std::printf("piv(A) = %d, piv(B) = %d, digit(B, piv(A)) = %d\n", pa, pb, digit(B, pa));
    U u1 = extended(U(), A);
    std::printf("extended(∅, A): rows %zu piv %zu els %zu; els ranks: ", u1.rows.size(), u1.piv.size(), u1.els.size());
    for (int e : u1.els) std::printf("%d ", rk[e]); std::printf("\n");
    std::printf("canAdd(u1, B, 3) = %d\n", (int)canAdd(u1, B, 3));
    return 0;
}
