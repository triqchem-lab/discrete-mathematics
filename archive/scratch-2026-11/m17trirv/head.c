/* engineering/trirv/laderman23_gf3.c — M17: Laderman-23 在 GF(3) 上的三进制 VM 独立核验
 *
 * 被核验对象: GF(3) 上 ⟨3,3,3⟩ 的 23 项秩分解（与 src/Sovereign/Algebra/LinearAlgebra/
 * TensorRankLadermanGF3.agda 同一证书; 打包表 PK 由 engineering/oracle_rank3_witness_gf3.py
 * 的表发射: 第 k 门 = PK[k], PK[23+k], PK[46+k] 三个字, 每字 9 个三进制位, 低 3^0 位 = 行主序位置 0;
 * 值 2 读回成 -1）。打包原因: 621 个字会撑爆 16K 数据区, 打包后 69 字。
 *
 * 算法: 逐门解包 27 个系数, 外积累进 ACC[729]; 再对 729 个 (x,y,z) 逐点核对
 *   ACC 归约到 {0,1,2} 后 == mm(x,y,z) = [行x=行z][列x=行y][列y=列z]。
 *
 * 返回值 = mism*4 + (27-hits)*2 + (fires-27); 全对（mism=0, hits=27, fires=27）时为 0。
 * 负控制（PK[12] 最低位三进制位 2->0）: oracle 侧模拟预言 bad=16, hits=26 ⇒ 返回 66。
 *
 * C 三值方言纪律（~/ai-lab/trirv/docs/C-TERNARY-PITFALLS.md）: 全文不用 & | ^ ~ << >>;
 *   归约用 while 加减 3; 行/列查表, 不用位运算。
 *
 * 编译/运行: ~/ai-lab/trirv/cc/trirv_cc 本件 out.trv && ~/ai-lab/trirv/trirv_vm out.trv
 */

