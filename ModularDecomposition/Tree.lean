import ModularDecomposition.Strong

/-!
# Modular decomposition trees

The tree returned by `decomposition_modulaire` in `dm.c` (struct `noeud`):
leaves (`FEUILLE`) carry a vertex, internal nodes are labelled `SERIE`,
`PARALLELE` or `PREMIER`.

`IsMDTree G t` is the specification: the vertex sets of the nodes of `t` are
exactly the non-empty strong modules of `G`, every vertex occurs once, and
labels describe the quotient (complete / edgeless / otherwise).

Main theorem: `IsMDTree.isFactorizing` — the left-to-right order of the leaves
of a modular decomposition tree is a factorizing permutation.  This is the
easy direction of the correspondence that `algo1`/`algo2` exploit.
-/

namespace ModularDecomposition

universe u

/-- Labels of internal nodes. -/
inductive Kind where
  | series    -- `SERIE`
  | parallel  -- `PARALLELE`
  | prime     -- `PREMIER`
  deriving DecidableEq, Repr

/-- Modular decomposition (rooted, ordered) tree. -/
inductive Node (V : Type u) where
  | leaf : V → Node V
  | node : Kind → List (Node V) → Node V
  deriving Repr

namespace Node

variable {V : Type u}

mutual
/-- Leaves of a tree, left to right. -/
def leaves : Node V → List V
  | leaf v => [v]
  | node _ cs => leavesList cs
/-- Concatenated leaves of a forest. -/
def leavesList : List (Node V) → List V
  | [] => []
  | c :: cs => leaves c ++ leavesList cs
end

@[simp] theorem leaves_leaf (v : V) : (leaf v).leaves = [v] := by simp [leaves]
@[simp] theorem leaves_node (k : Kind) (cs : List (Node V)) :
    (node k cs).leaves = leavesList cs := by simp [leaves]
@[simp] theorem leavesList_nil : leavesList ([] : List (Node V)) = [] := by
  simp [leavesList]
@[simp] theorem leavesList_cons (c : Node V) (cs : List (Node V)) :
    leavesList (c :: cs) = c.leaves ++ leavesList cs := by simp [leavesList]

/-- The vertex set of a node. -/
def vset (t : Node V) : VSet V := fun v => v ∈ t.leaves

/-- `IsSubtree t s` : `s` is a node of `t` (reflexive–transitive child relation). -/
inductive IsSubtree : Node V → Node V → Prop
  | refl (t : Node V) : IsSubtree t t
  | child {k : Kind} {cs : List (Node V)} {c s : Node V} :
      c ∈ cs → IsSubtree c s → IsSubtree (node k cs) s

theorem leaves_infix_leavesList {c : Node V} {cs : List (Node V)} (h : c ∈ cs) :
    c.leaves <:+: leavesList cs := by
  induction cs with
  | nil => simp at h
  | cons d ds ih =>
    rw [leavesList_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.prefix_append _ _ |>.isInfix
    · exact (ih h).trans (List.suffix_append _ _).isInfix

/-- The leaves of a subtree form a contiguous block of the leaves of the tree. -/
theorem IsSubtree.leaves_infix {t s : Node V} (h : IsSubtree t s) :
    s.leaves <:+: t.leaves := by
  induction h with
  | refl => exact List.infix_refl _
  | child hc _ ih =>
    rw [leaves_node]
    exact ih.trans (leaves_infix_leavesList hc)

theorem IsSubtree.trans {t s r : Node V} (h₁ : IsSubtree t s) (h₂ : IsSubtree s r) :
    IsSubtree t r := by
  induction h₁ with
  | refl => exact h₂
  | child hc _ ih => exact IsSubtree.child hc (ih h₂)

end Node

open Node

namespace Graph

variable {V : Type u} (G : Graph V)

/-- Label correctness for an internal node with children `cs`
(children are modules, so adjacency between two children is uniform). -/
def LabelOK : Kind → List (Node V) → Prop
  | .series, cs => ∀ (i j : Nat) (hi : i < cs.length) (hj : j < cs.length), i ≠ j →
      ∀ x y, cs[i].vset x → cs[j].vset y → G.adj x y
  | .parallel, cs => ∀ (i j : Nat) (hi : i < cs.length) (hj : j < cs.length), i ≠ j →
      ∀ x y, cs[i].vset x → cs[j].vset y → ¬ G.adj x y
  | .prime, cs =>
      (∃ (i j : Nat) (hi : i < cs.length) (hj : j < cs.length), i ≠ j ∧
        ∃ x y, cs[i].vset x ∧ cs[j].vset y ∧ G.adj x y) ∧
      (∃ (i j : Nat) (hi : i < cs.length) (hj : j < cs.length), i ≠ j ∧
        ∃ x y, cs[i].vset x ∧ cs[j].vset y ∧ ¬ G.adj x y)

/-- Specification of the modular decomposition tree of `G`. -/
structure IsMDTree (t : Node V) : Prop where
  /-- every vertex occurs exactly once -/
  perm : IsPerm t.leaves
  /-- internal nodes have at least two children -/
  arity : ∀ k cs, t.IsSubtree (node k cs) → 2 ≤ cs.length
  /-- every node is a strong module -/
  strong : ∀ s, t.IsSubtree s → G.IsStrong s.vset
  /-- every non-empty strong module is a node -/
  complete : ∀ M, G.IsStrong M → (∃ v, M v) → ∃ s, t.IsSubtree s ∧ VSet.Eqv M s.vset
  /-- labels describe the quotient -/
  label : ∀ k cs, t.IsSubtree (node k cs) → G.LabelOK k cs

variable {G}

/-- **The leaf order of a modular decomposition tree is a factorizing
permutation.** -/
theorem IsMDTree.isFactorizing {t : Node V} (h : G.IsMDTree t) :
    G.IsFactorizing t.leaves := by
  refine ⟨h.perm, fun M hM => ?_⟩
  by_cases hne : ∃ v, M v
  · obtain ⟨s, hs, hEq⟩ := h.complete M hM hne
    exact IsInterval.of_infix hs.leaves_infix hEq
  · refine ⟨[], [], t.leaves, by simp, fun v => ⟨fun hv => (hne ⟨v, hv⟩).elim, ?_⟩⟩
    intro hv; simp at hv

end Graph

end ModularDecomposition
