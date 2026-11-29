#include <arm_neon.h>
#include <cstdint>
#include <cstdio>
int main() {
  const uint32_t c = 31720993u;
  uint32x4_t code = vdupq_n_u32(c);
  uint32x4_t mix = vmulq_n_u32(code, 0x9E3779B1u);
  alignas(16) uint32_t t[4];
  vst1q_u32(t, mix); std::printf("mul: %u (hand %u)\n", t[0], c * 0x9E3779B1u);
  mix = veorq_u32(mix, vshrq_n_u32(mix, 15)); vst1q_u32(t, mix);
  std::printf("mix: %u\n", t[0]);
  uint8x16_t one = vdupq_n_u8(1);
  uint16x8_t w = vmovl_u8(vget_low_u8(one));
  uint32x4_t q = vmovl_u16(vget_low_u16(w));
  vst1q_u32(t, q); std::printf("Quad32(one): %u %u %u %u\n", t[0], t[1], t[2], t[3]);
  uint32x4_t masked = vandq_u32(mix, q); vst1q_u32(t, masked); std::printf("masked: %u\n", t[0]);
  return 0;
}
