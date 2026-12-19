# Lean verification of the modular decomposition algorithm

Lean 4 formalization (core Lean + Std only, **no Mathlib**) of the algorithm
implemented in `dm.c` and described in `articles/`:

1. `algo1` — factorizing permutation by partition refinement
   (Capelle–Habib–de Montgolfier, `articles/dmtcs.ps`);
2. `algo2` — modular decomposition tree from a factorizing permutation
   (Habib–de Montgolfier–Paul, `articles/swat04.pdf`; Bergeron et al. 2008).

## Setup

Toolchain is pinned in `lean-toolchain` (`leanprover/lean4:v4.37.1`).

Windows:

```powershell
# install elan (Lean version manager)
curl -O --location https://elan.lean-lang.org/elan-init.ps1
powershell -ExecutionPolicy Bypass -f elan-init.ps1
# then, in E:\PoEM\decmod
lake build
```

Editor: VS Code + the "Lean 4" extension, open the `decmod` folder.
No dependencies need to be downloaded; a full build takes a few seconds.

`.elan-linux/` (git-ignored, ~3.6 GB) is a Linux copy of the same toolchain
used by Claude's sandbox to check proofs. It is safe to delete; it only
speeds up future sessions.

## Layout

| File | Contents |
|---|---|
| `ModularDecomposition/Basic.lean` | `Graph`, `VSet`, `IsModule`; trivial modules; complement has the same modules; intersection, union of meeting modules, difference of overlapping modules are modules |
| `ModularDecomposition/Strong.lean` | `IsStrong`, laminarity, `IsPerm`, `IsInterval`, `IsFactorizing`; complement invariance |
| `ModularDecomposition/Tree.lean` | `Node`/`Kind` (mirror of `noeud`, `SERIE/PARALLELE/PREMIER`), spec `IsMDTree`; theorem `IsMDTree.isFactorizing` |
| `ModularDecomposition/Checker.lean` | `BGraph n` (graphs on `Fin n` like `dm.c`), `ofEdges`, executable `isModuleB` proven equal to `IsModule`, examples checked by `decide` |
| `ModularDecomposition/OrderedPartition.lean` | ordered partitions `List (List V)`, `pos`, `Before`; `before_of_split`: splitting a class only adds comparisons from the first half to the second |
| `ModularDecomposition/Refinement.lean` | phase 1: `Crosses`, `IsMFPO`, `CentredInv` (state `Pre ++ (L ++ [c] :: R) ++ Post`), pivot rule `PivotStep` (same orientation as `Raffiner`); `CentredInv.step`, `CentredInv.steps` |
| `ModularDecomposition/Algo1.lean` | phase 1 end to end: `Stable`, `Stable.relaunch`, `CentredInv.settle`, `Stable.isFactorizing`, abstract machine `AlgStep` (relaunch / pivot / settle), **`algo1_correct`** |
| `tools/mfpo_check.py` | brute-force search used to find the right invariant for phase 1 |

Status: everything builds with no `sorry`; axioms used are only
`propext`, `Classical.choice`, `Quot.sound`.

### Fixes to the first draft

* `IsFactorizing` required **every** module to be an interval — false (edgeless
  graph on 3 vertices). Now only strong modules, as in the papers.
* `Decomposition.modules` quantified `n ∈ root.vertices` with `n : Node`
  while `root.vertices : Finset V` — ill-typed. Replaced by `IsMDTree` with
  an explicit subtree relation.
* `Node.vertices` via `foldl` over a nested inductive did not pass the
  termination checker; replaced by mutual structural recursion
  `leaves`/`leavesList`.
* The draft did not state that nodes are *strong* modules nor that all
  strong modules appear, nor what the labels mean; all are in `IsMDTree`.

### Phase 1: what is proved

`algo1` is modelled as a machine `AlgStep` on states that are either *stable*
(classes are modules) or *active*: `Pre ++ (L ++ [c] :: R) ++ Post`, where
one class is being refined around the centre `c`. Classes of `L` hold
non-neighbours of `c` and classes of `R` hold neighbours.

* `Stable.relaunch`: in a stable partition, splitting any class `X` around
  any `c ∈ X` (the centre rule, the `Init Partition` code) gives a state that
  satisfies `CentredInv`. With `Pre = Post = []` and `X = σ`, this is the
  initial step.
* `CentredInv.step`: one pivot step preserves `CentredInv`. The step is the
  same as in `Raffiner`: a pivot `p ∉ X` splits `X`, and the neighbours of `p`
  go left exactly when `X` lies between `c` and `p`.
* `CentredInv.settle`: if no vertex of the active segment splits one of its
  classes (`NoSplit`, which is the state where `dm.c` has empty `pivot` and
  `module` stacks), every class is a module, so the partition is stable.
* `Stable.isFactorizing`: a stable partition into classes of size ≤ 1 is a
  factorizing permutation.
* **`algo1_correct`**: every run from `[σ]` that ends in a stable partition
  into classes of size ≤ 1 produces a factorizing permutation.

**Finding.** Lemma 1 of the SWAT 2004 paper says the pivot rule preserves the
MFPO property. MFPO on its own is not an inductive invariant. `tools/mfpo_check.py`
finds counterexamples, for instance the path `0-1-3` plus an isolated vertex `2`,
centre `2`, partition `[0,1] [3] [2]`, pivot `3`. These states cannot occur when
the algorithm actually runs. The invariant used is MFPO **plus** "no strong
module avoiding `c` overlaps a class" **plus** "the classes outside the active
segment, and the active segment as a whole, are modules".

**Still open in phase 1** (the link between the model and `dm.c`):

1. *Scheduling*: `dm.c` only relaunches when its stacks are empty. It has to be
   shown that the Hopcroft-style choice of pivots (only the smaller half goes on
   the `pivot` stack, plus the `module` stack) does reach `NoSplit`. In the
   model, `settle` takes `NoSplit` as a hypothesis.
2. *Termination / progress*: from every non-final state some step makes
   progress (more classes).

## Roadmap

1. **Partitive family theory** — symmetric difference of overlapping modules;
   maximal strong modules partition `V`; quotient graph; Gallai's theorem
   (quotient is edgeless, complete or prime); existence and uniqueness of the
   MD tree (`∃! t, IsMDTree G t` up to child order).
2. **Phase 2 (`algo2`)** — define, in Lean, the tree construction from a
   factorizing permutation (fractures / parenthesizing, then removing
   artefacts, `typenoeud`) as a pure function and prove
   `IsFactorizing G σ → IsMDTree G (algo2 G σ)`.
3. **Phase 1 (`algo1`)**: done at the level of the abstract machine
   (`algo1_correct`). Still needed: the pivot scheduling of `dm.c` and progress
   (see above).
4. **Link to C** — either a Lean reimplementation with the same data layout
   tested against `dm.c` (differential testing via `lake exe`), or a
   translation-validation checker: a verified Lean program that checks the
   tree printed by `dm.c` against `IsMDTree` for a given graph.
