"""engineering/kernel_checks/probe-method-chain/gen_method_chain.py 的回归（方法论依赖链, 2026-12-20）。

钉住四件事：盘上的检查件与负对照就是生成器现在会生成的东西；Python 镜像与闭式一致；库内定义的形状一变
生成器就中止；每份负对照都指向检查件里一个真实存在的条目, 且与它只差一段连续的子项。
生成器只读文本, 所以用例把用到的库内文件复制进临时目录跑, 不碰仓库。
"""
import glob
import importlib.util
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = pathlib.Path(os.path.abspath(__file__)).parent
ROOT = HERE.parent.parent                # engineering/tests → 仓库根
PROBE = ROOT / "engineering" / "kernel_checks" / "probe-method-chain"
GEN = PROBE / "gen_method_chain.py"
CHECK = ROOT / "engineering" / "kernel_checks" / "CheckMethodChain.agda"
RUNNER = PROBE / "run_neg_controls.py"
CLOSURE = PROBE / "measure_closure.py"


def load_generator():
    spec = importlib.util.spec_from_file_location("gen_method_chain", GEN)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def copy_into(dst, g):
    n = 0
    for mod in g.GUARDS:
        p = ROOT / "src" / pathlib.Path(*mod.split(".")).with_suffix(".agda")
        q = dst / p.relative_to(ROOT)
        q.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(p, q)
        n += 1
    return n


class GenMethodChainTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.g = load_generator()

    def test_1_on_disk_files_match_generator(self):
        r = subprocess.run([sys.executable, "-I", str(GEN)], cwd=str(ROOT), capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stdout[-3000:] + r.stderr[-3000:])
        self.assertIn("GEN_METHOD_CHAIN_CLEAN", r.stdout)

    def test_2_mirrors_match_closed_forms(self):
        g = self.g
        for k in range(7):
            self.assertEqual(g.pow3(k), 3 ** k)
            self.assertEqual(g.dub(k), 2 * k)
            self.assertEqual(g.wt(2 * k), 2 * 3 ** k)        # wt-dub
            self.assertEqual(g.ws(2 * k), 0)                 # ws-dub
            self.assertEqual(g.wt(2 * k + 1), 0)             # wt-suc-dub
            self.assertEqual(g.ws(2 * k + 1), 2 * 3 ** k)    # ws-suc-dub
        # 迹递推与本征值幂的迹一致（M4 的核心）: t-rec 3 0 n = tr(πⁿ⁺¹)
        self.assertEqual([g.t_rec(3, 0, n) for n in range(6)], [0, -6, 0, 18, 0, -54])
        self.assertEqual([g.e_trace(g.e_pow(n + 1, g.PI)) for n in range(6)], [0, -6, 0, 18, 0, -54])
        # 全枚举核对（也是生成器自己每次都跑的那一组）
        g.check_identities()
        g.check_neg_values()

    def _tmp_root(self):
        tmp = pathlib.Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, tmp, True)
        self.assertEqual(copy_into(tmp, self.g), 21)        # 12 个被引用的既有模块 + 9 个新模块
        return tmp

    def test_3_mirror_guard_aborts_when_definition_changes(self):
        g = self.g
        g.check_mirror(str(ROOT))                           # 仓库里现在是好的
        tmp = self._tmp_root()
        p = tmp / "src/Sovereign/Application/Problems/BSD/BSD_L3.agda"
        t = p.read_text(encoding="utf-8")
        self.assertIn("step q t1 tn1 tn = (t1 * tn1) - (q * tn)", t)
        p.write_text(t.replace("step q t1 tn1 tn = (t1 * tn1) - (q * tn)", "step q t1 tn1 tn = (t1 * tn1) + (q * tn)"), encoding="utf-8")
        with self.assertRaises(SystemExit) as cm:
            g.check_mirror(str(tmp))
        self.assertIn("镜像失配", str(cm.exception))

    def test_4_every_negative_points_at_a_real_item_and_differs_in_one_span(self):
        g = self.g
        check = CHECK.read_text(encoding="utf-8")
        items = dict(re.findall(r"^\s*(chk-\S+)\s*:\s*(.+)$", check, re.M))
        negs = g.build_negs(str(ROOT))
        self.assertEqual(len(negs), 31)
        self.assertEqual(sorted(pathlib.Path(f).name[:-5] for f in glob.glob(str(PROBE / "neg" / "Neg*.agda"))),
                         sorted(negs))
        for name, text in negs.items():
            m = re.search(r"与检查件里的 (chk-\S+) 只差一个子项", text)
            self.assertIsNotNone(m, name)
            entry = m.group(1)
            self.assertIn(entry, items, "%s 指向的 %s 不在检查件里" % (name, entry))
            tampered = re.search(r"^\s*(chk-\S+)\s*:\s*(.+)$", text, re.M)
            self.assertIsNotNone(tampered, name)
            if name == "NegFrobIterOrder":
                continue        # 这一份的类型被整个换成 ⊥（给非空性定理喂一个 refl）, 不走「一段子项」的比较
            a, b = items[entry], tampered.group(2)
            # 只差登记的那一个子项: 把检查件条目里的原子项换成错值, 必须逐字得到负对照的类型
            reg = [(good, bad) for _, e, good, bad in g.NEGATIVES if e == entry]
            self.assertEqual(len(reg), 1, "%s / %s 在 NEGATIVES 里登记了 %d 次" % (name, entry, len(reg)))
            good, bad = reg[0]
            self.assertEqual(a.count(good), 1, "%s / %s: 原子项「%s」在检查件条目里出现 %d 次" % (name, entry, good, a.count(good)))
            self.assertEqual(a.replace(good, bad), b, "%s 与 %s 的差异不止登记的那个子项" % (name, entry))
            self.assertNotEqual(a, b)

    def test_5_runner_and_closure_scripts_exist_and_are_not_the_precedent(self):
        for p in (RUNNER, CLOSURE):
            self.assertTrue(p.exists(), p)
            self.assertEqual(p.stat().st_mode & 0o111, 0o111, "%s 应可执行" % p)
        self.assertIn("probe-method-chain", RUNNER.read_text(encoding="utf-8"))
        self.assertIn("CLOSURE_", CLOSURE.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
