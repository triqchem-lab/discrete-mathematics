#!/usr/bin/env python3
"""顺序跑 neg/ 下的负控制件（一次一个 Agda 进程），按事先定死的判据逐份判定。

判据（见 gen_neg_controls.py 的文件说明；本文件只实现，不改判据）：
  rc == 42；
  恰好一个 error 块；
  NotInScope 块数 == 0；
  首个 error 的位置落在预期的行上
    （Bound13：定理的证明行；其余三份：rootHasTree 的签名行或子句行）；
  Bound13 的 error 名必须是 UnequalTerms；
  其余三份的 error 名不得属于「控制件自身写错」那一类
    （NotInScope / ParseError / NoParseForLHS / UnsolvedMetaVariables / 模块名或路径类错误）。

日志写到 logs/neg-<名字>.log（Agda 的 stdout 在前，time -l 的 stderr 在后）。
用法：python3 -I run_neg_controls.py [AGDA 路径]
"""
from __future__ import annotations

import os
import re
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
NEG = os.path.join(HERE, "neg")
LOGS = os.path.join(HERE, "logs")
AGDA = sys.argv[1] if len(sys.argv) > 1 else os.path.expanduser("~/.local/bin/agda")
TIMEOUT = 900

EXPECTED = {
    "NegNoTree2Bound13": (["V₃₅-bound-no-tree2 r ρ ="], "UnequalTerms"),
    "NegNoTree2NoLines": (["rootHasTree ()", "rootHasTree : rootBuild ≢ nothing"], None),
    "NegNoTree2DropPlane0": (["rootHasTree ()", "rootHasTree : rootBuild ≢ nothing"], None),
    "NegNoTree2RootEmpty": (["rootHasTree ()", "rootHasTree : rootBuild ≢ nothing"], None),
}
CONSTRUCTION_ERRORS = {
    "NotInScope", "ParseError", "NoParseForLHS", "UnsolvedMetaVariables",
    "NoSuchModule", "ModuleDefinedInOtherFile", "ModuleNameDoesntMatchFileName",
    "IllegalPattern", "CoverageIssue", "UnreachableClauses",
}
ERR = re.compile(r"^(\S+?):(\d+)\.(\d+)-(\d+): error: \[([^\]]+)\]", re.M)


def judge(name, rc, out, src):
    exp_lines, exp_name = EXPECTED[name]
    errs = ERR.findall(out)
    n_err = len(errs)
    n_nis = sum(1 for e in errs if e[4] == "NotInScope")
    problems = []
    if rc != 42:
        problems.append("rc=%d（应为 42）" % rc)
    if n_err != 1:
        problems.append("error 块 %d 个（应为 1）" % n_err)
    if n_nis != 0:
        problems.append("NotInScope %d 个（应为 0）" % n_nis)
    first = errs[0] if errs else None
    hit = None
    if first is not None:
        line = int(first[1])
        text = src[line - 1] if 1 <= line <= len(src) else ""
        hit = [s for s in exp_lines if s in text]
        if not hit:
            problems.append("首个 error 在第 %d 行「%s」，不在预期行上" % (line, text.strip()[:60]))
        if exp_name is not None and first[4] != exp_name:
            problems.append("error 名 %s（应为 %s）" % (first[4], exp_name))
        if exp_name is None and first[4] in CONSTRUCTION_ERRORS:
            problems.append("error 名 %s 属于控制件自身写错" % first[4])
    return problems, n_err, n_nis, first, hit


def main():
    names = sorted(EXPECTED)
    results = []
    for name in names:
        f = os.path.join(NEG, name + ".agda")
        if not os.path.exists(f):
            print("缺控制件 %s（先跑 gen_neg_controls.py）" % name)
            return 2
        src = open(f, encoding="utf-8").read().splitlines()
        # neg/ 自己也要一个 -i：否则模块名被推成 neg.NegX，与文件名对不上（第一版驱动就栽在这里）
        cmd = ["/usr/bin/time", "-l", AGDA, "+RTS", "-M6g", "-RTS", "--no-write-interfaces",
               "-i", "src", "-i", HERE, "-i", NEG, f]
        t0 = time.time()
        try:
            r = subprocess.run(cmd, capture_output=True, text=True, cwd=ROOT, timeout=TIMEOUT)
            wall = time.time() - t0
            out, err = r.stdout, r.stderr
            open(os.path.join(LOGS, "neg-%s.log" % name), "w").write(
                out + "\n--- stderr (time -l) ---\n" + err)
            m = re.search(r"(\d+)\s+maximum resident set size", err)
            rss = int(m.group(1)) / 2 ** 30 if m else float("nan")
            problems, n_err, n_nis, first, hit = judge(name, r.returncode, out, src)
            where = "%s:%s" % (first[4], first[1]) if first else "-"
            print("%s  %-24s rc=%d  error×%d  NotInScope=%d  首个 %-28s 墙钟 %5.1f s  峰值 %.2f GiB"
                  % ("OK  " if not problems else "FAIL", name, r.returncode, n_err, n_nis, where, wall, rss))
            if first:
                line = int(first[1])
                print("       位置行：%s" % src[line - 1].strip()[:100] if 1 <= line <= len(src) else "       位置行：?")
            for p in problems:
                print("       不符：%s" % p)
            results.append((name, not problems))
        except subprocess.TimeoutExpired:
            print("FAIL %-24s 超过 %d 秒上限" % (name, TIMEOUT))
            results.append((name, False))
    bad = [n for n, ok in results if not ok]
    print("NEG_CONTROLS_ALL_REJECTED" if not bad and results else "NEG_CONTROLS_NOT_CLEAN: %s" % bad)
    return 0 if not bad and results else 1


if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.exit(main())
