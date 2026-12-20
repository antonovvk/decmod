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
| `ModularDecomposition/Connectivity.lean` | `Reach`, components; `comp_isStrong`; `not_connected_of_overlap`; `exists_minimal_strong`; prime case `exists_strong_between` |
| `ModularDecomposition/StrongIntervals.lean` | graphs on `Fin n` in permutation order, `rng i j`, `FactId`; **`isStrong_rng_iff`** |
| `ModularDecomposition/Generator.lean` | `Cut`, first/last cutters `fc`/`lc` (= `ps`/`ds`), generator `R2`/`L2`; **`isModule_rng_iff_gen`** |
| `ModularDecomposition/MDTree.lean` | phase 2 tree: `maxEnd`, `children` (left-to-right scan), `kind` (the `typenoeud` test), `build`, `mdTree`; **`mdTree_isMDTree`** |
| `ModularDecomposition/Transfer.lean` | `Node.map`, `comap` (pull-back graph), transfer of modules, strong modules and MD trees; `factId_of_isFactorizing`; `treeOfPerm`; **`modular_decomposition_correct`** |
| `ModularDecomposition/Progress.lean` | progress: `refine_run`, `progress_stable`, `algo1_terminates`; **`modular_decomposition_total`**, `exists_isMDTree` |
| `ModularDecomposition/Uniqueness.lean` | `Node.Equiv` (equal up to the order of children), laminarity of subtrees, children = maximal strong proper submodules, labels determined by the children; **`IsMDTree.unique`**, **`exists_unique_isMDTree`** |
| `ModularDecomposition/LinearGen.lean` | 2D: `ps`/`ds`, stack sweeps `r2Stack`/`l2Stack` ("algo 9"); **`r2Stack_eq`**, **`l2Stack_eq`** |
| `ModularDecomposition/Canonical.lean` | 2D: Algo 3 (`supR`, `supL`), Algo 5 (`canonR`, `canonL`); **`canonR_supR`**, **`canonL_supL`** (largest/smallest module interval from each position) |
| `ModularDecomposition/StackMatch.lean` | 2D: stack matching (`run`) of sorted tokens of a laminar list returns that list; **`matchSorted_perm`** |
| `ModularDecomposition/Algo6.lean` | 2D: `kind_prime_iff`, `R_child`/`L_child`, the list `P*`; **`algo6_spec`**, **`algo6_canonical`** |
| `ModularDecomposition/Algo7.lean` | 2D: `sortStrong`, `parse`/`algo7`, `kindTest`, computable `algo2Tree`; **`algo2Tree_eq`** (= `mdTree`), `algo2Tree_isMDTree` |
| `ModularDecomposition/Pipeline.lean` | `treeOfPermComputed` (computed phase 2 on the original graph); **`computed_correct`** |
| `tools/algo2_check.py` | brute-force check of all `algo2` passes (algo 9, 3, 5, 6) against their specifications |
| `tools/mfpo_check.py` | brute-force search used to find the right invariant for phase 1 |

Status: everything builds with no `sorry`; axioms used are only
`propext`, `Classical.choice`, `Quot.sound`.

## Main theorem

```lean
theorem modular_decomposition_correct [DecidableEq V] (G : Graph V) [DecidableRel G.adj]
    {σ : List V} (hσ : IsPerm σ) (hne : σ ≠ []) {P : OPart V}
    (hr : Star G.AlgStep (.stable [σ]) (.stable P)) (hlen : ∀ X ∈ P, X.length ≤ 1) :
    G.IsFactorizing P.flatten ∧ ∃ hpos, G.IsMDTree (treeOfPerm G hpos)
```

Any run of phase 1 (the `AlgStep` machine: relaunch, pivot, settle) that
starts from the trivial partition `[σ]` and ends in singleton classes produces
a factorizing permutation `τ = P.flatten`. Phase 2 applied to `τ`
(`treeOfPerm`: positional graph, tree of strong intervals, `typenoeud` labels,
leaves mapped back to vertices) gives a tree satisfying `IsMDTree`. That means:
the leaves are all the vertices, each exactly once; every node is a strong
module; every non-empty strong module is a node; internal nodes have at least
two children; and the labels series/parallel/prime are correct.

**Total correctness** (`Progress.lean`):

```lean
theorem modular_decomposition_total (G : Graph V) [DecidableRel G.adj] {σ : List V}
    (hσ : IsPerm σ) (hne : σ ≠ []) :
    (∃ P, Star G.AlgStep (.stable [σ]) (.stable P) ∧ ∀ X ∈ P, X.length ≤ 1) ∧
    ∀ P, Star G.AlgStep (.stable [σ]) (.stable P) → (∀ X ∈ P, X.length ≤ 1) →
      G.IsFactorizing P.flatten ∧ ∃ hpos, G.IsMDTree (treeOfPerm G hpos)
```

Phase 1 always has a run to singleton classes, and **every** such run is
correct. The termination measure is "number of vertices minus number of
nonempty classes":

* while some vertex splits a class of the active segment, a pivot step with both
  halves nonempty adds a class (`refine_run`); when none does, settle is allowed;
* a relaunch on a class of size ≥ 2 puts the centre and another vertex of that
  class into different classes (`progress_stable`).

As a corollary, every finite nonempty graph has a modular decomposition tree
(`exists_isMDTree`). It is **unique up to the order of children**
(`IsMDTree.unique`, `exists_unique_isMDTree` in `Uniqueness.lean`). In any MD
tree, the children of a node are exactly the maximal strong proper submodules
of its vertex set, and the label is determined by the children: series if every
two children are fully adjacent, parallel if no two are adjacent, prime if both
adjacent and non-adjacent pairs occur. So two MD trees match node by node.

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

### Phase 2: plan and status

Phase 2 of `dm.c` (`algo2`) follows Bergeron–Chauve–de Montgolfier–Raffinot,
not the DMTCS fracture tree. The proof works with vertices renumbered by their
position in the factorizing permutation (a graph on `Fin n`, intervals
`rng i j`).

| Step | `dm.c` | Lean | Status |
|---|---|---|---|
| 2A | `ps`/`ds` (first/last cutter of each pair), generator `L2`/`R2`, test `L2[j] ≤ i ∧ j ≤ R2[i]` | `fc`, `lc`, `R2`, `L2`, `isModule_rng_iff_gen` (holds for **any** order) | done (specification; `R2`/`L2` by direct search) |
| 2B | Algo 6: strong intervals = module intervals overlapping no module interval | `isStrong_rng_iff` (needs a factorizing order) | done |
| 2C | inclusion tree of the strong intervals; `typenoeud`: the node is degenerate iff the first two children form a module, then series or parallel by adjacency, otherwise prime | `children`, `kind`, `build`, `mdTree`; **`mdTree_isMDTree`** | done |
| 2D | linear-time computations: stack "algo 9" for `L2`/`R2`, canonical generator `L`/`R` (Algos 3, 5), Algo 6 with bucket sort | `r2Stack_eq`, `l2Stack_eq`, `canonR_supR`, `canonL_supL`, `algo6_canonical`, `algo2Tree_eq` | done (except the first pass `ps`/`ds` from sorted adjacency lists) |

2B is the key mathematical fact. If a module interval `M` is not strong, take
the minimal strong module `S ⊋ M`. If `G[S]` and its complement are both
connected, `M` lies in a proper strong submodule, which contradicts minimality.
If `G[S]` is disconnected, the component at the end of `M` together with the
next component is a module interval that overlaps `M`. The complement case is
symmetric.

2C. The children of the node `[i, j]` are found by a left-to-right scan: from
position `p`, take the longest strong proper interval `[p, q]`, then continue
from `q + 1`. The invariant is that no proper strong subinterval straddles the
current position. This yields exactly the maximal strong proper submodules, and
they partition `[i, j]`. For the labels (`Connectivity.lean`):

* if `G[S]` is disconnected, every child is a connected component (`IsChild.eqv_comp`),
  so two children form a module and no edge joins them: parallel;
* if the complement is disconnected, the same holds in the complement: series;
* if both are connected, two children never form a module
  (`IsChild.union_not_module`), and connectivity gives both an adjacent and a
  non-adjacent pair of children: prime.

So `typenoeud`'s test (the module test on the first two children, then adjacency
between the first vertex of the first child and the last vertex of the second
child) gives the right label.

In the proof, strong intervals are chosen classically. Pass 2D has to show that
`dm.c`'s linear-time stack procedures compute the same intervals and the same
tree.

## Roadmap

1. **Partitive family theory**: the parts the algorithm needs are done
   (components, children of a strong module, the prime case). Existence and
   uniqueness (up to the order of children) of the MD tree are proved
   (`exists_unique_isMDTree`).
2. **Phase 2 (`algo2`)**: 2A, 2B and 2C are done, and so is the transfer to
   the original graph (`modular_decomposition_correct`). 2D: "algo 9",
   Algos 3 and 5 are done, and so are
   * **Algo 6** and **Algo 7** (`algo6_canonical`, `algo2Tree_eq`).
     Proof of Algo 6: stack matching returns the unique laminar list with the
     given starts and ends (`StackMatch.lean`). The laminar list `P*` (root
     twice; children of a prime node: the first and last once, the middle ones
     twice; children of a degenerate node with `m` children once each, plus
     `m − 2` copies of the node) consists of strong intervals, contains all of
     them, and has exactly the tokens of Algo 6.
     Deviation from `dm.c`: duplicates are removed after sorting rather than
     only consecutive ones before sorting.
     The computed tree `algo2Tree` is executable (`#eval`) and equals `mdTree`.
   Still open: the first pass (`ps`/`ds` from sorted adjacency lists). In
   Lean, `fc`/`lc` are defined by direct search.
3. **Progress / termination of phase 1**: done (`modular_decomposition_total`).
4. **Phase 1 (`algo1`)**: done at the level of the abstract machine
   (`algo1_correct`). Still needed: the pivot scheduling of `dm.c` (Hopcroft
   stacks).
5. **Link to the implementation** — either a Lean reimplementation with the same data layout
   tested against `dm.c` (differential testing via `lake exe`), or a
   translation-validation checker: a verified Lean program that checks the
   tree printed by `dm.c` against `IsMDTree` for a given graph.
