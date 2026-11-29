// A-T2 地面真值: 轨道 5 的 C++ forced-product 复算
#include <cstdio>
#include <cstdint>
#include "problems/matrix/tensor.h"

#include "problems/matrix/f2_matrix.h"
#include "core/constraints.h"
#include "/tmp/wang-shim/rank_lower_bound_flatten_dbg.h"
#include "/tmp/wang-shim/rank_lower_bound_forced_product_dbg.h"
#include "core/tensor.h"

int main() {
  auto tensor = matrix::BuildMulTensor<2, 1, 3, 3, 3>();
  // 证书轨道 5 的 7 条约束(2 字节小端 × 7)
  const uint16_t rows[7] = {1, 2, 4, 8, 16, 64, 160};
  Constraints<2, 1, 9> cons;
  for (int i = 0; i < 7; ++i) {
    GFVec<2, 1, 9> v;
    for (int b = 0; b < 9; ++b) v.Set(b, (rows[i] >> b) & 1);
    cons.push_back(v);
  }
  auto constrained = ApplyConstraintsToTensor<2, 1, 9, 9, 9>(cons, tensor);
  // flatten 界
  int flat = RankLowerBoundFlatten<2, 1, 9, 9, 9>(constrained);
  std::printf("flatten bound = %d\n", flat);
  // forced-product 三个循环位
  int a = RankLowerBoundForcedProductA<2, 1, 9, 9, 9>(constrained, 0, 64);
  auto t1 = CyclicTranspose<2, 1, 9, 9, 9>(constrained);
  int b = RankLowerBoundForcedProductA<2, 1, 9, 9, 9>(t1, 0, 64);
  auto t2 = CyclicTranspose<2, 1, 9, 9, 9>(t1);
  int c = RankLowerBoundForcedProductA<2, 1, 9, 9, 9>(t2, 0, 64);
  std::printf("forced A=%d B=%d C=%d max=%d\n", a, b, c,
              a > b ? (a > c ? a : c) : (b > c ? b : c));
  return 0;
}
