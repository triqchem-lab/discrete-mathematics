p = '/tmp/hk2/probe-rank3/m45/gen/m45_s1.agda'
s = open(p, encoding='utf-8').read()
a = "--   remQuot(Data.Fin) / remQuot-combine·combine-surjective(Data.Fin.Properties) / TritSolver(RingTheory/TritStdlibRing)。\n"
b = "--   remQuot(Data.Fin) / remQuot-combine·combine-surjective(Data.Fin.Properties) / TritSolver(RingTheory/TritStdlibRing) /\n--   vec₃(TensorRankLadermanPiecesGF3) / SL-cong(Matrix3HyperplaneGF3)。\n"
assert s.count(a) == 1
s = s.replace(a, b)
open(p, 'w', encoding='utf-8').write(s)
