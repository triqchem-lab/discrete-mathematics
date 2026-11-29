#!/bin/bash
# A-T3 监控流水线: distdir 镜像完成 → 离线 fetch → 构建 F₂ verifier → C++ 地面真值
LOG=/tmp/pipeline.log
echo "=== pipeline start $(date) ===" >> $LOG

# 1) 等 distdir 镜像(bcr_mirror)完成
until ! pgrep -f bcr_mirror > /dev/null 2>&1; do sleep 30; done
echo "=== [1] distdir mirror done $(date) ===" >> $LOG
ls /tmp/distdir 2>/dev/null | wc -l >> $LOG

# 2) 离线 fetch(registry + distdir 全本地)
cd /tmp/wang-tensor-rank
~/tools/bin/bazelisk --registry=file:///tmp/bcr-mirror --distdir=/tmp/distdir fetch //verifier:verifier_main >> $LOG 2>&1
FETCH=$?
echo "=== [2] fetch exit=$FETCH $(date) ===" >> $LOG
if [ $FETCH -ne 0 ]; then echo "=== FETCH FAILED, stop ===" >> $LOG; exit 1; fi

# 3) 构建 F₂ verifier(README 的 defines)
~/tools/bin/bazelisk --registry=file:///tmp/bcr-mirror --distdir=/tmp/distdir \
  build --config=opt //verifier:verifier_main \
  --per_file_copt='.*_main\.cc@-DCP_MATRIX,-DCP_P=2,-DCP_M=1,-DCP_N0=3,-DCP_N1=3,-DCP_N2=3' >> $LOG 2>&1
BUILD=$?
echo "=== [3] build exit=$BUILD $(date) ===" >> $LOG
if [ $BUILD -ne 0 ]; then echo "=== BUILD FAILED, stop ===" >> $LOG; exit 1; fi

# 4) C++ 地面真值: 跑 verifier 于 q02_n333(真身 pb.txt + .btp 同目录)
cp /tmp/wang-tensor-rank/real_cert_matrix_q02_n333.pb.txt /tmp/wang-tensor-rank/certs/matrix/cert_matrix_q02_n333.pb.txt 2>/dev/null
cp /tmp/wang-tensor-rank/real_cert_matrix_q02_n333.btp /tmp/wang-tensor-rank/certs/matrix/cert_matrix_q02_n333.btp 2>/dev/null
bazel-bin/verifier/verifier_main certs/matrix/cert_matrix_q02_n333.pb.txt >> $LOG 2>&1
VERIFY=$?
echo "=== [4] C++ verifier exit=$VERIFY (期望 0 = 20) $(date) ===" >> $LOG
echo "=== pipeline done $(date) ===" >> $LOG
