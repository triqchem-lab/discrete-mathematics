# Orbit35 no-tree prototype — PASSED (kernel theorem accepted on M2)

**Status (2026-12-17): the no-tree orbit-35 check compiles clean.** `CheckOrbit35NoTree2.agda`
type-checks end to end (final-state verification: rc=0, 26.2 s, peak RSS 1.05 GiB, own
warnings 0). Its final theorem

```
V₃₅-bound-no-tree2 : ∀ r → RankLE (Fin 3 → Trit) (Pos 3) (Out 3) (TB B₃₅) r → 12 ≤ r
```

is accepted by the kernel, with the backtracking tree (2,663 leaves / 3,789 nodes / depth
11) recovered by evaluation from **19 compact subspace records** instead of a stored
explicit tree. The statement is byte-for-byte the stored-tree theorem
`V₃₅-bound` at `TensorRankLeaves3Heavy35GF3.agda:79` (only the tree name differs).

This establishes only that the d = 3 heavy entry orbit 35 admits a no-tree encoding on
this machine. It gives **no** cost estimate for d = 4, 5 and does not close F-T8d.

> **This file supersedes its own first draft (2026-12-17 16:48).** The first draft
> attributed the 12-15 failure to `with` on the recursive spine and the cost of the
> passing run to search evaluation (≈ 22 s, ≈ 5.8 ms/node). Bisection showed both
> attributions wrong. See "Corrections" at the end.

## What the Python side asserts

`audit_masks.py` replays the existing orbit-35 certificate and asserts:

- 2,663 certificate leaves and 3,789 internal nodes, bound 12;
- 13 plane types and 6 line types (19 subspace types total);
- each original leaf's selected positions are recovered exactly by the orthogonality
  filter: 2,104 plane leaves + 559 line leaves;
- a simulation of "leaf when `m + hb ≥ 12`, otherwise expand all legal children"
  visits 3,789 nodes / 2,663 leaves, max depth 11, and reconstructs exactly the
  certificate's 2,663 leaf paths.

`gen_no_tree_data.py` emits `Orbit35NoTreeLineData.agda` (12,871 bytes; `--check` is
reproducible). The replay is certificate-derived and is **not** an independent proof of
the bound — the independent check is the kernel run plus the negative controls below.

## Where the 12-15 version actually died (measured)

`probe_v1_bisect.py` truncates the 12-15 file (`CheckOrbit35NoTree.agda`, with-heavy)
layer by layer and appends a forcing probe or the absurd clause. `-M2G` unless noted.

| Probe | Content | Result |
|---|---|---|
| VA1 | v1 through `findLeaf` (classification layer, withs on `Dec`) | ok, 3.9 s |
| VA2 | + `buildKids` layer | ok, 3.5 s |
| VA3 | + `buildChild` (nested `with` on the `findLeaf` result and on `buildKids …`) | ok, 4.3 s |
| VA4 | + `rootKids` (builder applied at depth 12) | ok, 4.1 s |
| VA5 | + `rootBuild` written with an explicit helper (no `with`) | ok, 3.9 s |
| **VA6** | + `rootBuild` written `with rootKids`, as in v1 | **Heap exhausted, 13.1 s** |
| VA | all of v1 through `rootBuild` — no head forcing, no absurd clause | Heap exhausted, 14.2 s |
| VB / VC | VA + forced head / + absurd clause | Heap exhausted (never past VA) |
| VA7 | VA5 + forced head evaluation, `-M6G` | ok, 10.7 s |
| VA8 | **full v1 with only the root `with` replaced**, `-M6G` | **ok, 25.1 s / 1.00 GiB** |

Measured conclusions:

1. v1's heap exhaustion (64.95 GB allocated at `-M2G`) is caused by the single
   top-level `rootBuild with rootKids` — a `with` on a closed term of type
   `Maybe (kids 12 rootP)` — **during type checking**. It never reached search evaluation
   or `rootHasTree ()`. The 12-15 note "rootHasTree forces Agda to normalize the
   recursive search" was wrong.
2. The `with`s on the recursive spine and the by-name re-evaluation of `picksFromSlot`
   are harmless for both checking (VA3: 4.3 s) and head evaluation (VA7: 10.7 s versus
   11.6 s for the zero-with file).
3. A four-line change made v1 compile in 25.1 s — the same as the zero-with file. The
   zero-with rewrite was therefore **not** what made the prototype compile.

The mechanism of that one `with` blowing up was not investigated.

## Where the time goes in the checked file (measured)

`probe_cost_split.py` truncates the checked file after `rootBuild` and appends one
segment each (`-M6G`, two runs, swap ≈ 6 GB):

| Segment | Run 1 | Run 2 |
|---|---|---|
| A — closure + type-checking of all definitions | 4.2 s | 4.2 s |
| B − A — search head evaluation (forced by `refl : headTag rootBuild ≡ 1`) | 7.2 s | 7.4 s |
| C − B — emptiness check of the absurd clause `rootHasTree ()` | 16.7 s | 16.0 s |
| D — alternative proof: `one≢zero (cong headTag e)`, total (D − B) | 13.4 s (+1.8 s) | — |

- Head evaluation of the whole search: ≈ 7.3 s for 3,789 nodes ⇒ **≈ 1.9 ms per node**.
- The ≈ 16 s is a cost of the proof style (the kernel must refute `refl` and
  `primHComp` for `rootBuild ≡ nothing`), not of the search. It is avoidable (probe D:
  13.4 s total). The checked file keeps the original style; switching would require
  regenerating the controls with a different expected error class. Deferred as an
  engineering optimization, not a correctness issue (decided 2026-12-17).
- Full run: 26.2 s / 1.05 GiB (final state, swap ≈ 5.9 GB); an earlier reading was
  25.2 s / 1.26 GiB at swap ≈ 9 GB. Run-to-run variance is about ±3 s.
- Closure-only baseline (`probe-closure35.agda`, same imports, no business code):
  3.9 s / 1.05 GiB.

## Negative controls (4 of 4 rejected as predicted)

`neg_predict.py` first simulates each tamper in Python (after reproducing the untampered
3,789 / 2,663 / depth 11 and all 2,663 certificate leaf paths), so the expectation is
fixed before Agda runs. `gen_neg_controls.py` derives each control from the checked file
by exactly one substitution; `run_neg_controls.py` judges with a pre-registered
criterion: rc = 42, exactly one error block, `NotInScope` = 0, first error on the
expected line.

| Control | Tamper | Python prediction | Kernel result (final state) |
|---|---|---|---|
| `NegNoTree2Bound13` | theorem's bound 12 → 13 | — | `[UnequalTerms]` at the proof line ("12 ≤ r" vs "13 ≤ r"); 25.5 s |
| `NegNoTree2NoLines` | drop the 6 line types | incomplete: 1,151 nodes / 630 leaves, stuck at (8,7,6,5,4,3,2,1,1,0,0) | `[ShouldBeEmpty]` at `rootHasTree ()`; 3.3 s |
| `NegNoTree2DropPlane0` | skip plane type 0 | incomplete at once: 11 nodes / 0 leaves | `[ShouldBeEmpty]` at `rootHasTree ()`; 3.5 s |
| `NegNoTree2RootEmpty` | all 13 root children `nothing` | trivially incomplete | `[ShouldBeEmpty]` at `rootHasTree ()`; 3.2 s |

The rejection text for the three incomplete searches is direct evidence that the
kernel's acceptance of `rootHasTree ()` depends on the search completing:

```
error: [ShouldBeEmpty]
rootBuild ≡ nothing should be empty, but the following constructor patterns are valid:
  refl
  Agda.Primitive.Cubical.primHComp {._} {._} {_} _ _
when checking the clause left hand side
rootHasTree ()
```

Two driver bugs were caught by the criterion and are not readings: a first run gave four
`ModuleNameDoesntMatchFileName` in 0.1 s (the `neg/` subdir lacked its own `-i`); a
second gave "error×0" (the error regex lacked `re.M`).

Predictor observation (Python simulation only, not kernel-checked): dropping plane type
0 or 1 breaks coverage; dropping any of types 2–12 leaves the search complete with a
different tree (3,807–3,933 nodes, 2,671–2,822 leaves). Only two of the 13 plane types
are load-bearing for completeness. This bears on "how short can the per-leaf data be"
and is unverified beyond the simulation.

## Rules for the zero-with style (kept; real, but not what made this compile)

The checked file is written without `with` on its recursive spine. Writing that style
required three rules; the file's own second draft broke one each:

1. **Helpers precede callers** — Agda is declare-before-use; `-step` extraction placed
   after its caller is `[NotInScope]`.
2. **Helper extraction can create mutual recursion** that reordering cannot fix:
   `buildChild ↔ bc-step` was fused back into one function by passing the caller's
   `findLeaf` result as an argument and branching on it in the clause head (fuel still
   decreases structurally); `firstJust` threads the previous query result instead.
3. **When a decision influences a type index, the index must be produced by the
   recursion itself** — a separate count recursion leaves `count-step Sel i
   (lookupProof Sel i) …` stuck at a neutral term in `Fin m`; `picksOf` returns
   `Σ ℕ (λ m → Picks p Sel m)` so the count is the first component.

Also: the import line initially bound `to℀` (U+2100) instead of `toℕ` (U+2115) — a
Unicode confusable reported only as `NotInScope: did you mean Data.Fin.toℕ?`. Fixed
programmatically (transplant the known-good glyph, scan the Letterlike block).

## Source size and cost against the stored-tree version

| Representation | Bytes | Compile | Result |
|---|---|---|---|
| stored-tree five files (`Data`, `Part0/1/2`, main) | 2,288,900 | 84 s / 4.6 GB (previously recorded) | ok (`V₃₅-bound`) |
| no-tree: `Orbit35NoTreeLineData` + `CheckOrbit35NoTree2` | 27,562 (≈ 83× smaller) | 26.2 s / 1.05 GiB | ok (`V₃₅-bound-no-tree2`) |

**Where the arithmetic stops.** [未验证·路线推测] Two recorded figures, kept apart
because the first draft of this README mixed them: all 271 backtracking entries of
d = 4, 5 hold 18.7M leaves (`docs/plan/matrix-rank-line-plan.md:262`); the 141 of them
needed to close the d ≥ 6 transfer hold 6.36M leaves (PROVEN §四十). At orbit 35's
1.42 nodes per leaf and ≈ 1.9 ms per node those would be ≈ 9.0M nodes ≈ 4.8 h and
≈ 26.6M nodes ≈ 14 h of kernel evaluation **if** per-node cost stayed linear (it scales
with types scanned × path length, both larger at d = 4) and **if** those entries
admitted an equally compact classification. What is and is not known: PROVEN §四十
already counts 40–478 distinct leaf subspaces per entry (median 49) — the data side —
but no d = 4 entry's leaf rule has been checked for completeness, and no d = 4
constructor exists. Per the approved plan this experiment reports no d = 4, 5 cost.

## Verification hygiene (final state)

- Theorem statement verified identical to the stored-tree main module
  (`TensorRankLeaves3Heavy35GF3.agda:79–80`).
- Import closure: the check imports only `TensorRankBacktrackGF3` (BT interface), the
  shared data module `TensorRankLeaves3Heavy35DataGF3` (its own imports statically
  re-verified: no Part0/1/2 or main), and `Orbit35NoTreeLineData`. No `Heavy35` main or
  Part module appears in the compile log.
- Static audits: paren depth 0 at EOF; `dupscan` 32 top-level signatures, 0 identical;
  `audit0` postulate 0 / REWRITE 0 / with 0 / holes 2 (known false positives: the `?`
  in `_≟_` and `_≤?_`).
- Logs: 27 files under `logs/` (main check ×2, baseline probe, four controls, eleven
  v1 bisection probes, four cost-split probes, the forward-reference error, and the
  four 12-15 logs).

## Files

| File | Role |
|---|---|
| `audit_masks.py`, `gen_no_tree_data.py`, `Orbit35NoTreeLineData.agda` | stage 0 (2026-12-15): certificate replay, compact data |
| `CheckOrbit35NoTree.agda` | v1 (2026-12-15), with-heavy; dies at the root `with` |
| `CheckOrbit35NoTree2.agda` | the checked file (zero-with spine) |
| `neg_predict.py` → `gen_neg_controls.py` → `neg/*.agda` → `run_neg_controls.py` | negative controls, prediction first |
| `probe_cost_split.py` → `probes/ProbeNoTree2*.agda` | cost split of the checked file |
| `probe_v1_bisect.py` → `probes/ProbeV1*.agda` | bisection of the 12-15 file |
| `probe-closure35.agda` | closure-only baseline |
| `logs/` | all measurement logs |

`neg/*.agda` and `probes/*.agda` are generated by the scripts named above; `probes/` is
gitignored, and both regenerate with the commands below.

## Reproduce

From the repository root, one Agda process at a time:

```bash
E=engineering/kernel_checks/probe-no-tree-orbit35
python3 -I $E/audit_masks.py && python3 -I $E/gen_no_tree_data.py --check
python3 -I $E/neg_predict.py
python3 -I $E/gen_neg_controls.py && python3 -I $E/run_neg_controls.py [agda]
python3 -I $E/probe_cost_split.py [agda]
python3 -I $E/probe_v1_bisect.py [agda] [VA5 VA6 …]   # tags restrict the probes run
/usr/bin/time -l ~/.local/bin/agda +RTS -M6g -RTS --no-write-interfaces \
  -i src -i $E $E/CheckOrbit35NoTree2.agda
```

On Linux use the installed Agda path; single sequential run. Do not raise the heap
budget to make the v1 root-`with` probe pass — that it exhausts is the measurement.

## Corrections to this README's first draft

| First draft said | Measured instead |
|---|---|
| v1 died from `with` on the recursive spine (Set-valued kids + Dec) | v1 died from the single top-level `rootBuild with rootKids`, during type checking (VA5 vs VA6) |
| passing run = closure 3.1 s + search evaluation ≈ 22.1 s | closure + definitions 4.2 s, head evaluation ≈ 7.3 s, absurd-clause emptiness check ≈ 16 s |
| ≈ 5.8 ms per node | ≈ 1.9 ms per node |
| three design iterations were needed to compile | a four-line change to v1 compiles in 25.1 s |
| negative controls not produced | 4 of 4 rejected as predicted |
| logs in `/tmp` | archived under `logs/` |
| "d = 4, 5 entries (271 entries, 6.36M leaves)" | 271 backtracking entries hold 18.7M leaves; 6.36M is the 141-entry closure subset (PROVEN §四十) |

## Worktree state

Committed locally on 2026-12-17 (this directory only, `probes/` excluded by
`.gitignore`); **not pushed**. No `src` module, PROVEN entry, or plan status was
changed; registering the result in PROVEN and the Linux rerun remain open. The
repository is PUBLIC; push only after explicit authorization.
