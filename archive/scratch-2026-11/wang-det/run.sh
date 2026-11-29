#!/bin/bash
set -e
OUT=/tmp/wang-det
bash /tmp/wang-shim/build.sh 3 verifier $OUT/b_tmp_wc_x
bash /tmp/wang-shim/build.sh 3 verifier $OUT/b_tmp_wc_yyyyyyyy
bash /Users/zesheng/work/discrete-mathematics/engineering/wang_f3ext/build.sh 3 verifier $OUT/b_repo_wc_x
WANG_REPO=/tmp/wang-pristine bash /Users/zesheng/work/discrete-mathematics/engineering/wang_f3ext/build.sh 3 verifier $OUT/b_repo_pr_x
bash /tmp/wang-det/tmpbuild_pristine.sh 3 verifier $OUT/b_tmp_pr_x
