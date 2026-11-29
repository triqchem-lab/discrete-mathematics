#!/bin/bash
# 流水线 v3(全离线: 完整 BCR 快照 + distdir)
# [1] 矩阵问题单测(F₃ 新测试 + F₂ 回归) → [2] verifier_test → [3] 构建 F₂ verifier
# → [4] C++ 地面真值(q02_n333) → [5] 构建 F₃ 搜索器(枚举器 + 下界 DP + verifier)
LOG=/tmp/pipeline3.log
REG="--registry=file:///tmp/bcr-full --distdir=/tmp/distdir"
B=~/tools/bin/bazelisk
COPT2="--per_file_copt=.*_main\\.cc@-DCP_MATRIX,-DCP_P=2,-DCP_M=1,-DCP_N0=3,-DCP_N1=3,-DCP_N2=3"
COPT3="--per_file_copt=.*_main\\.cc@-DCP_MATRIX,-DCP_P=3,-DCP_M=1,-DCP_N0=3,-DCP_N1=3,-DCP_N2=3"
cd /tmp/wang-tensor-rank || exit 1
echo "=== pipeline3 start $(date) ===" > $LOG

$B test $REG //problems/matrix:fq_matrix_test //problems/matrix:symmetry_test \
  //problems/matrix:f2_matrix_test //problems/matrix:f2_matrix_tables_test \
  //problems/matrix:tensor_test >> $LOG 2>&1
R=$?; echo "=== [1] matrix tests exit=$R $(date) ===" >> $LOG

$B test $REG //verifier:verifier_test >> $LOG 2>&1
R=$?; echo "=== [2] verifier_test exit=$R $(date) ===" >> $LOG

$B build $REG --config=opt //verifier:verifier_main "$COPT2" >> $LOG 2>&1
R=$?; echo "=== [3] build F2 verifier exit=$R $(date) ===" >> $LOG
[ $R -ne 0 ] && { echo "=== BUILD FAILED ===" >> $LOG; exit 1; }
cp bazel-bin/verifier/verifier_main /tmp/wang-shim/verifier_f2

cp /tmp/wang-tensor-rank/real_cert_matrix_q02_n333.pb.txt /tmp/wang-tensor-rank/certs/matrix/cert_matrix_q02_n333.pb.txt
cp /tmp/wang-tensor-rank/real_cert_matrix_q02_n333.btp /tmp/wang-tensor-rank/certs/matrix/cert_matrix_q02_n333.btp
/tmp/wang-shim/verifier_f2 certs/matrix/cert_matrix_q02_n333.pb.txt >> $LOG 2>&1
R=$?; echo "=== [4] C++ F2 verifier exit=$R (期望 0 且下界 20) $(date) ===" >> $LOG

$B build $REG --config=opt //search:orbit_enumerator_main //search:rank_lower_bound_main \
  //verifier:verifier_main "$COPT3" >> $LOG 2>&1
R=$?; echo "=== [5] build F3 search exit=$R $(date) ===" >> $LOG
[ $R -ne 0 ] && { echo "=== F3 BUILD FAILED ===" >> $LOG; exit 1; }
mkdir -p /tmp/wang-f3
cp bazel-bin/search/orbit_enumerator_main bazel-bin/search/rank_lower_bound_main \
   bazel-bin/verifier/verifier_main /tmp/wang-f3/
echo "F3 binaries:" >> $LOG; ls -la /tmp/wang-f3 >> $LOG
echo "=== pipeline3 done $(date) ===" >> $LOG
