# 从脚本里原样取出 own_warnings 的 python 片段, 用构造的日志自检（判别力）
import re, subprocess, tempfile, os, sys
sh = open('/Users/zesheng/work/discrete-mathematics/engineering/check_matrix_rank_chain.sh', encoding='utf-8').read()
m = re.search(r"own_warnings\(\) \{.*?python3 -I -c '\n(.*?)' \"\$1\" \"\$2\"", sh, re.S)
assert m, '没找到 own_warnings 的代码片段'
code = m.group(1)
open('/tmp/hk2/move/own_warnings_snippet.py', 'w', encoding='utf-8').write(code)
base = "/x/M.agda:%s: warning: -W[no]UserWarning\nWarning: ≤-step was deprecated in v2.0. Please use m≤n⇒m≤1+n instead. \nwhen scope checking ≤-step\n\n"
other = "/x/M.agda:9.1-2: warning: -W[no]UnreachableClauses\nUnreachable clause\nwhen checking the definition of f\n\n"
err = "/x/M.agda:9.1-2: error: [UnequalTerms]\nThe terms\n"
other_mod = "/x/src/Sovereign/Base/Trit.agda:78.1-11: warning: -W[no]UnreachableClauses\nUnreachable clause\n"
cases = [('空日志', '', '0 0'), ('一条弃用', base % '1.1-2', '1 1'), ('两条弃用', (base % '1.1-2') + (base % '2.1-2'), '2 2'),
         ('弃用 + 其它警告', (base % '1.1-2') + other, '2 1'), ('只有其它警告', other, '1 0'), ('弃用 + 错误', (base % '1.1-2') + err, '2 1'),
         ('别的模块的警告不算自身', other_mod, '0 0'), ('别的模块的弃用不算自身', other_mod.replace('UnreachableClauses\nUnreachable clause', 'UserWarning\nX was deprecated'), '0 0')]
ok = True
for name, text, exp in cases:
    with tempfile.NamedTemporaryFile('w', suffix='.log', delete=False, encoding='utf-8') as f:
        f.write(text); p = f.name
    r = subprocess.run([sys.executable, '-I', '/tmp/hk2/move/own_warnings_snippet.py', p, 'M'], capture_output=True, text=True)
    os.unlink(p)
    out = r.stdout.strip()
    good = out == exp
    ok &= good
    print('%s %s: 读数 %r（预期 %s）%s' % ('✓' if good else '✗', name, out, exp, '' if good else '  stderr: ' + r.stderr.strip()[-300:]))
print('自检', '通过' if ok else '失败')
sys.exit(0 if ok else 1)
