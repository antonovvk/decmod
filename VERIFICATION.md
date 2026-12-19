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

## Roadmap

1. **Partitive family theory** — symmetric difference of overlapping modules;
   maximal strong modules partition `V`; quotient graph; Gallai's theorem
   (quotient is edgeless, complete or prime); existence and uniqueness of the
   MD tree (`∃! t, IsMDTree G t` up to child order).
2. **Phase 2 (`algo2`)** — define, in Lean, the tree construction from a
   factorizing permutation (fractures / parenthesizing, then removing
   artefacts, `typenoeud`) as a pure function and prove
   `IsFactorizing G σ → IsMDTree G (algo2 G σ)`.
3. **Phase 1 (`algo1`)** — partition refinement with pivots
   (`Raffiner`); invariant: every strong module not containing the pivot is
   contained in a class or is a union of consecutive classes; prove the result
   is a factorizing permutation.
4. **Link to C** — either a Lean reimplementation with the same data layout
   tested against `dm.c` (differential testing via `lake exe`), or a
   translation-validation checker: a verified Lean program that checks the
   tree printed by `dm.c` against `IsMDTree` for a given graph.
