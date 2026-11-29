#!/bin/bash
# build_check.sh <source.cc> <out>   —— 用与 build.sh 相同的编译器/旗标编译一个独立检查件(链接 dynamic_matrix.cc)
set -u
CXX=/opt/homebrew/opt/llvm/bin/clang++
REPO=${WANG_REPO:-/tmp/wang-tensor-rank}
HERE=/Users/zesheng/work/discrete-mathematics/engineering/wang_f3ext
"$CXX" -std=c++23 -O3 -march=native -DNDEBUG -w -I"$HERE/shim" -I"$REPO" "$1" "$REPO/core/dynamic_matrix.cc" -o "$2" -pthread
