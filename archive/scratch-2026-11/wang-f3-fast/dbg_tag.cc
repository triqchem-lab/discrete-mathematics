// AccumTag 单测: 一行已知数位、found = 全 1 时, 4 个道组的 tag 应等于 Mix32(RowCode(…))
#include <arm_neon.h>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include "core/get_f3_simd.h"
int main() {
  const uint8_t d[9] = {1, 0, 2, 2, 1, 0, 0, 1, 2};
  const int pivot = 7;
  uint8x16_t P[9];
  for (int c = 0; c < 9; ++c) P[c] = vdupq_n_u8(d[c]);
  uint32x4_t tag[4] = {vdupq_n_u32(0), vdupq_n_u32(0), vdupq_n_u32(0), vdupq_n_u32(0)};
  sovereign_f3::AccumTag(P, pivot, vdupq_n_u8(1), tag);
  const uint32_t want = sovereign_f3::Mix32(sovereign_f3::RowCode(d, pivot));
  std::printf("want %u got", want);
  for (int part = 0; part < 4; ++part) { alignas(16) uint32_t t[4]; vst1q_u32(t, tag[part]); std::printf(" %u %u %u %u |", t[0], t[1], t[2], t[3]); }
  std::printf("\ncode=%u  mix-by-hand=%u\n", sovereign_f3::RowCode(d, pivot), sovereign_f3::RowCode(d, pivot) * 0x9E3779B1u ^ ((sovereign_f3::RowCode(d, pivot) * 0x9E3779B1u) >> 15));
  // 分步: Quad32 的输出
  const uint8x16_t v0 = vorrq_u8(vorrq_u8(P[0], vshlq_n_u8(P[1], 2)), vshlq_n_u8(P[2], 4));
  const uint32x4_t q = sovereign_f3::Quad32(v0, 0);
  alignas(16) uint32_t t[4]; vst1q_u32(t, q);
  std::printf("Quad32(v0)[0..3] = %u %u %u %u (expect %u)\n", t[0], t[1], t[2], t[3], (unsigned)(d[0] | d[1] << 2 | d[2] << 4));
  return 0;
}
