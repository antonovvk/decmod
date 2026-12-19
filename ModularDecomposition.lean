import ModularDecomposition.Basic
import ModularDecomposition.Strong
import ModularDecomposition.Tree
import ModularDecomposition.Checker
import ModularDecomposition.OrderedPartition
import ModularDecomposition.Refinement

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
* `ModularDecomposition.Refinement` – `algo1`: centre/pivot rules preserve the invariant;
  a totally refined MFPO partition is a factorizing permutation
-/
