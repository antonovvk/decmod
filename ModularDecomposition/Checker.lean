import ModularDecomposition.Tree

/-!
# Executable graphs on `Fin n` and a verified module checker

`dm.c` works with graphs on vertices `0 … n-1` given by adjacency lists
(`graphe`, `adj`).  Here such a graph is modelled by a Boolean adjacency
function `Fin n → Fin n → Bool`, built e.g. from an edge list.

`isModuleB` is an executable test, proven equivalent to `Graph.IsModule`
(`isModuleB_iff`); it makes `IsModule` decidable, so concrete instances can
be checked by `decide`.
-/

namespace ModularDecomposition

/-- A simple graph on `Fin n` with Boolean adjacency. -/
structure BGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ i j, adj i j = adj j i
  loopless : ∀ i, adj i i = false

namespace BGraph

variable {n : Nat}

/-- The abstract graph described by a `BGraph`. -/
def toGraph (B : BGraph n) : Graph (Fin n) where
  adj i j := B.adj i j = true
  symm := by intro x y h; rw [B.symm]; exact h
  loopless := by intro i h; rw [B.loopless] at h; cases h

/-- Graph from an (undirected) edge list, as `dm.c`'s adjacency lists. -/
def ofEdges (n : Nat) (es : List (Nat × Nat)) : BGraph n where
  adj i j := i.val ≠ j.val &&
    es.any fun e => (e.1 == i.val && e.2 == j.val) || (e.1 == j.val && e.2 == i.val)
  symm := by
    intro i j
    simp only [ne_eq]
    congr 1
    · simp [eq_comm]
    · congr 1; funext e; exact Bool.or_comm _ _
  loopless := by intro i; simp

/-- Executable module test: for all `x y ∈ M`, `z ∉ M`, `adj x z = adj y z`. -/
def isModuleB (B : BGraph n) (m : Fin n → Bool) : Bool :=
  (List.finRange n).all fun x => (List.finRange n).all fun y =>
    (List.finRange n).all fun z =>
      !(m x && m y && !m z) || (B.adj x z == B.adj y z)

theorem isModuleB_iff (B : BGraph n) (m : Fin n → Bool) :
    isModuleB B m = true ↔ B.toGraph.IsModule (fun v => m v = true) := by
  simp only [isModuleB, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_imp, beq_iff_eq,
    Graph.IsModule, toGraph]
  constructor
  · intro h x y z hx hy hz
    rcases h x y z with h | h
    · simp [hx, hy, Bool.not_eq_true] at h hz; simp_all
    · rw [h]
  · intro h x y z
    by_cases hm : m x = true ∧ m y = true ∧ m z = false
    · obtain ⟨hx, hy, hz⟩ := hm
      have := @h x y z hx hy (by simp [hz])
      exact Or.inr (Bool.eq_iff_iff.2 this)
    · left
      intro hxy
      simp only [Bool.and_eq_true] at hxy
      cases hmz : m z <;> simp_all

instance (B : BGraph n) (m : Fin n → Bool) :
    Decidable (B.toGraph.IsModule (fun v => m v = true)) :=
  decidable_of_iff _ (isModuleB_iff B m)

end BGraph

/-! ### Examples -/

namespace Examples

/-- The path `0 - 1 - 2 - 3` (P₄), the smallest prime graph. -/
def P4 : BGraph 4 := BGraph.ofEdges 4 [(0, 1), (1, 2), (2, 3)]

/-- `{0, 3}` is not a module of P₄ (vertex 1 separates 0 and 3). -/
example : ¬ P4.toGraph.IsModule (fun v => [0, 3].contains v.val = true) := by decide

/-- `{1, 2, 3}` is not a module of P₄ (vertex 0 separates 1 and 2). -/
example : ¬ P4.toGraph.IsModule (fun v => [1, 2, 3].contains v.val = true) := by decide

/-- In the star `K_{1,3}` with centre 0, the leaves `{1,2,3}` form a module. -/
def star : BGraph 4 := BGraph.ofEdges 4 [(0, 1), (0, 2), (0, 3)]

example : star.toGraph.IsModule (fun v => [1, 2, 3].contains v.val = true) := by decide
example : star.toGraph.IsModule (fun v => [1, 2].contains v.val = true) := by decide

end Examples

end ModularDecomposition
