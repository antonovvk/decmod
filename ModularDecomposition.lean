import ModularDecomposition.Basic
import ModularDecomposition.Strong
import ModularDecomposition.Tree
import ModularDecomposition.Checker
import ModularDecomposition.OrderedPartition
import ModularDecomposition.Refinement
import ModularDecomposition.Algo1
import ModularDecomposition.Connectivity
import ModularDecomposition.StrongIntervals
import ModularDecomposition.Generator
import ModularDecomposition.MDTree
import ModularDecomposition.Transfer
import ModularDecomposition.Progress
import ModularDecomposition.Uniqueness
import ModularDecomposition.LinearGen
import ModularDecomposition.Canonical
import ModularDecomposition.StackMatch
import ModularDecomposition.Algo6
import ModularDecomposition.Algo7
import ModularDecomposition.Pipeline

/-!
# Verification of the modular decomposition algorithm of `dm.c`

Algorithm: Capelle – Habib – de Montgolfier – Paul (factorizing permutation
by partition refinement, `algo1`) followed by the tree construction from a
factorizing permutation (`algo2`, Bergeron–Chauve–de Montgolfier–Raffinot).
See `articles/` and `VERIFICATION.md` for the plan and status.

* `ModularDecomposition.Basic`   – graphs, vertex sets, modules, partitive closure
* `ModularDecomposition.Strong`  – strong modules, intervals, factorizing permutations
* `ModularDecomposition.Tree`    – MD tree specification, leaves ⇒ factorizing permutation
* `ModularDecomposition.Checker` – Boolean graphs on `Fin n`, verified module test
* `ModularDecomposition.OrderedPartition` – ordered partitions, effect of splitting a class
* `ModularDecomposition.Refinement` – `algo1`: the pivot rule preserves the invariant
* `ModularDecomposition.Algo1` – relaunch, settling, abstract machine of `algo1`,
  end-to-end theorem `algo1_correct`
* `ModularDecomposition.Connectivity` – paths inside a set, components of strong modules,
  minimal strong modules, the prime case
* `ModularDecomposition.StrongIntervals` – phase 2 core: strong intervals = module intervals
  overlapping no module interval
* `ModularDecomposition.Generator` – phase 2 first pass: cutters `fc/lc`, generator `R2/L2`,
  module-interval test of `algo2`
* `ModularDecomposition.MDTree` – phase 2 tree: children scan, `typenoeud` labels,
  `mdTree_isMDTree`
* `ModularDecomposition.Transfer` – back to the original graph; **`modular_decomposition_correct`**
  (phase 1 then phase 2 gives the MD tree)
* `ModularDecomposition.Progress` – phase 1 always reaches singleton classes;
  **`modular_decomposition_total`**, `exists_isMDTree`
* `ModularDecomposition.Uniqueness` – uniqueness of the MD tree up to the order of children,
  **`exists_unique_isMDTree`**
* `ModularDecomposition.LinearGen` – linear stack sweeps for `R2`/`L2` ("algo 9")
* `ModularDecomposition.Canonical` – canonical generator `R`/`L` (Algos 3 and 5)
* `ModularDecomposition.StackMatch` – stack matching of a sorted token list recovers a laminar family
* `ModularDecomposition.Algo6` – Algo 6 returns exactly the strong intervals (`algo6_canonical`)
* `ModularDecomposition.Algo7` – sorting + Algo 7 + `typenoeud`: the computed tree `algo2Tree`
  equals `mdTree` (`algo2Tree_eq`, `algo2Tree_isMDTree`)
* `ModularDecomposition.Pipeline` – computed phase 2 on the original graph; **`computed_correct`**
-/
