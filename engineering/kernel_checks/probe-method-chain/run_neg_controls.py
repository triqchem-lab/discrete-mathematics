#!/usr/bin/env python3
"""顺序跑 neg/ 下的负控制件（一次一个 Agda 进程），按事先定死的判据逐份判定。

判据（写在跑之前；本文件只实现，不改判据）。每份负对照件 neg/Neg*.agda 断言一个错误的陈述
（错误陈述由 gen_method_chain.py 算出并断言 ≠ 真值），内核必须拒绝，且拒绝必须归因于那个错：
  rc == 42；
  恰好一个 error 块；
  NotInScope 块数 == 0；
  首个 error 的位置落在负对照件里「篡改点」标记之后的那一段（到第一个空行为止）——即错误语句自己的行上；
  error 名必须属于「内核比较两个项 / 类型、发现不等」这一类: UnequalTerms / UnequalTypes / TypeMismatch；
  且不得属于「控制件自身写错」那一类
    （NotInScope / ParseError / NoParseForLHS / UnsolvedMetaVariables / 模块名或路径类错误 / IllegalPattern /
     CoverageIssue / UnreachableClauses）。

为什么不能只看 rc=42：漏 import 同样是 42，原因是 NotInScope；陈述其实为真（控制件抄错实例）则 rc=0。
为什么拒绝可以归因：每份负对照与 ../CheckMethodChain.agda 里某个能编译的条目只差一个子项（生成器保证），
所以两者之间唯一的差别就是那个子项。

日志: ${CHECK_LOGS:-${TMPDIR:-/tmp}/sovereign-kernel-checks}/probe-method-chain/neg-<名字>.log
用法: python3 -I run_neg_controls.py [AGDA 路径]
"""
from __future__ import annotations

import glob
import os
import re
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
NEG = os.path.join(HERE, "neg")
LOGS = os.path.join(os.environ.get("CHECK_LOGS") or os.path.join(os.environ.get("TMPDIR") or "/tmp", "sovereign-kernel-checks"),
                    "probe-method-chain")
AGDA = sys.argv[1] if len(sys.argv) > 1 else os.path.expanduser("~/.local/bin/agda")
TIMEOUT = 900
MARKER = "-- 篡改点（内核的报错必须落在这一段里）"

STATEMENT_ERRORS = {"UnequalTerms", "UnequalTypes", "TypeMismatch"}
CONSTRUCTION_ERRORS = {
    "NotInScope", "ParseError", "NoParseForLHS", "UnsolvedMetaVariables",
    "NoSuchModule", "ModuleDefinedInOtherFile", "ModuleNameDoesntMatchFileName",
    "IllegalPattern", "CoverageIssue", "UnreachableClauses",
}
ERR = re.compile(r"^(\S+?):(\d+)\.(\d+)-(\d+): error: \[([^\]]+)\]", re.M)


def tampered_block(src):
    """篡改点之后的行号集合（1 起, 到第一个空行为止）。"""
    try:
        m = src.index(MARKER) + 1
    except ValueError:
        return None
    lines = set()
    for i in range(m, len(src)):
        if not src[i].strip():
            break
        lines.add(i + 1)
    return lines


def judge(rc, out, src):
    block = tampered_block(src)
    errs = ERR.findall(out)
    n_err = len(errs)
    n_nis = sum(1 for e in errs if e[4] == "NotInScope")
    problems = []
    if block is None:
        problems.append("控制件里没有「篡改点」标记")
    if rc != 42:
        problems.append("rc=%d（应为 42）" % rc)
    if n_err != 1:
        problems.append("error 块 %d 个（应为 1）" % n_err)
    if n_nis != 0:
        problems.append("NotInScope %d 个（应为 0）" % n_nis)
    first = errs[0] if errs else None
    if first is not None:
        line = int(first[1])
        if block is not None and line not in block:
            problems.append("首个 error 在第 %d 行, 不在篡改点那一段（%s）" % (line, sorted(block)))
        if first[4] not in STATEMENT_ERRORS:
            problems.append("error 名 %s 不属于「项 / 类型不等」这一类" % first[4])
        if first[4] in CONSTRUCTION_ERRORS:
            problems.append("error 名 %s 属于控制件自身写错" % first[4])
    return problems, n_err, n_nis, first


def main():
    files = sorted(glob.glob(os.path.join(NEG, "Neg*.agda")))
    if not files:
        print("neg/ 下没有负对照件（先跑 gen_method_chain.py --write-neg）")
        return 2
    os.makedirs(LOGS, exist_ok=True)
    results = []
    for f in files:
        name = os.path.basename(f)[:-len(".agda")]
        src = open(f, encoding="utf-8").read().split("\n")
        # neg/ 自己也要一个 -i：否则模块名被推成 neg.NegX，与文件名对不上
        cmd = [AGDA, "+RTS", "-M6g", "-RTS", "--no-write-interfaces", "-i", "src", "-i", HERE, "-i", NEG, f]
        t0 = time.time()
        try:
            r = subprocess.run(cmd, capture_output=True, text=True, cwd=ROOT, timeout=TIMEOUT)
            wall = time.time() - t0
            out = r.stdout + ("\n--- stderr ---\n" + r.stderr if r.stderr.strip() else "")
            log = os.path.join(LOGS, "neg-%s.log" % name)
            open(log, "w", encoding="utf-8").write(out)
            problems, n_err, n_nis, first = judge(r.returncode, out, src)
            where = "%s:%s" % (first[4], first[1]) if first else "-"
            print("%s  %-36s rc=%d  error×%d  NotInScope=%d  首个 %-22s 墙钟 %4.1f s"
                  % ("OK  " if not problems else "FAIL", name, r.returncode, n_err, n_nis, where, wall))
            if first is not None:
                line = int(first[1])
                if 1 <= line <= len(src):
                    print("       位置行：%s" % src[line - 1].strip()[:100])
            for p in problems:
                print("       不符：%s" % p)
            results.append((name, not problems))
        except subprocess.TimeoutExpired:
            print("FAIL %-36s 超过 %d 秒上限" % (name, TIMEOUT))
            results.append((name, False))
    bad = [n for n, ok in results if not ok]
    print("NEG_CONTROLS_ALL_REJECTED %d / %d（日志在 %s）" % (len(results) - len(bad), len(results), LOGS)
          if not bad and results else "NEG_CONTROLS_NOT_CLEAN: %s" % bad)
    return 0 if not bad and results else 1


if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.exit(main())
