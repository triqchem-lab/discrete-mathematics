#!/bin/bash
# Logic.Tryte729Split / Tryte729Table / TernaryTrie4 / TryteIsaField / TryteIsaFieldTable 的负控制：
# 每份 neg/Neg*.agda 断言一个错误的数值
#（NegTryte729* 由 gen_tryte729.py --write-neg 生成，NegTrie4* 由 gen_trie4.py --write-neg 生成，
#  NegField* 由 gen_trytefield.py --write-neg 生成；错误陈述都先在脚本的 Python 镜像里核对过「≠ 真值」），
# 内核必须以恰好一个 [UnequalTerms] 拒绝。只看 exit=42 不算数：
#   · 漏 import 同样是 exit=42，原因是 NotInScope；
#   · 陈述其实为真（控制件抄错实例）则 exit=0。
# 所以这里核对四样：rc、[UnequalTerms] 的个数（须为 1）、NotInScope 的个数（须为 0）、
# 报错位置（内核把 UnequalTerms 报在 wrong-* / no-* 定义的「= refl」那一行，不是签名行）。
# 用法：bash engineering/kernel_checks/probe-tryte729/neg_control.sh [AGDA]
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../../.." && pwd)"
AGDA="${1:-${SOVEREIGN_AGDA:-$HOME/.local/bin/agda}}"
LOGS="$(mktemp -d)"
trap 'rm -rf "$LOGS"' EXIT
fail=0
for f in NegTryte729WrongSplit NegTryte729WrongBoundary NegTryte729WrongCarry NegTryte729NoWrap \
         NegTryte729WrongPair27 NegTryte729WrongIncTryte NegTryte729NoCarryOut NegTryte729WrongDecode \
         NegTryte729CarryWeight9 NegTryte729CarryWeight81 \
         NegTrie4WrongCode3 NegTrie4WrongBlock NegTrie4WrongLevel4 \
         NegTrie4WrongState81 NegTrie4PrefixShared NegTrie4Split4+2 \
         NegFieldWrongBoundary NegFieldWrongCode NegFieldCtrlNotLast \
         NegFieldIncSpills NegFieldCtrlIncNoWrap NegFieldWordSplitTampered; do
  log="$LOGS/$f.log"
  "$AGDA" --no-write-interfaces -i "$ROOT/src" -i "$HERE/neg" "$HERE/neg/$f.agda" > "$log" 2>&1
  rc=$?
  ut=$(rg -c '\[UnequalTerms\]' "$log" || true)
  ns=$(rg -c 'NotInScope' "$log" || true)
  # 文件名里可能有 + 这样的正则元字符，所以用 Python 转义后再匹配
  where=$(python3 -I -c '
import re, sys
s = open(sys.argv[1], encoding="utf-8", errors="replace").read()
m = re.search(re.escape(sys.argv[2]) + r"\.agda:\d+", s)
print(m.group(0) if m else "")
' "$log" "$f")
  want="$f.agda:$(rg -n -o '^(wrong|no)-\S+ = refl' "$HERE/neg/$f.agda" | head -n 1 | cut -d: -f1)"
  if [ "$rc" -eq 42 ] && [ "${ut:-0}" = "1" ] && [ "${ns:-0}" = "0" ] && [ "$where" = "$want" ]; then
    echo "REJ  $f  rc=$rc  [UnequalTerms]=1  NotInScope=0  位置 $where"
  else
    echo "FAIL $f  rc=$rc  [UnequalTerms]=${ut:-0}  NotInScope=${ns:-0}  位置 ${where:-无}（期望 ${want}）"
    tail -n 8 "$log"; fail=1
  fi
done
if [ "$fail" -eq 0 ]; then echo "NEG_CONTROLS_ALL_REJECTED"; else echo "NEG_CONTROLS_BROKEN"; fi
exit "$fail"
