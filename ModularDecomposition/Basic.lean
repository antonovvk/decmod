/-!
# Modular decomposition: graphs, vertex sets and modules

Core-only (no Mathlib) foundations.

* A `Graph V` is a simple undirected graph given by a symmetric, irreflexive
  adjacency relation.
* A vertex set is a predicate `VSet V := V → Prop`.
* `G.IsModule M` : no vertex outside `M` distinguishes two vertices of `M`
  (the definition used in Habib–de Montgolfier–Paul, SWAT 2004, §1).

Main results of this file

* trivial modules: `∅`, `V`, `{v}`;
* modules of `G` and of its complement coincide (`isModule_compl_iff`);
* partitive-family closure properties:
  `IsModule.inter`, `IsModule.union_of_meet`, `IsModule.diff_of_overlap`.
-/

namespace ModularDecomposition

universe u

/-- A simple undirected graph on vertex type `V`. -/
structure Graph (V : Type u) where
  adj : V → V → Prop
  symm : ∀ {x y : V}, adj x y → adj y x
  loopless : ∀ v : V, ¬ adj v v

/-- Sets of vertices as predicates (core Lean has no `Set`). -/
abbrev VSet (V : Type u) := V → Prop

namespace VSet

variable {V : Type u}

def empty : VSet V := fun _ => False
def univ : VSet V := fun _ => True
def single (v : V) : VSet V := fun x => x = v
def inter (A B : VSet V) : VSet V := fun x => A x ∧ B x
def union (A B : VSet V) : VSet V := fun x => A x ∨ B x
def diff (A B : VSet V) : VSet V := fun x => A x ∧ ¬ B x

def Subset (A B : VSet V) : Prop := ∀ x, A x → B x
def Disjoint (A B : VSet V) : Prop := ∀ x, A x → B x → False
/-- Extensional equality of vertex sets. -/
def Eqv (A B : VSet V) : Prop := ∀ x, A x ↔ B x

/-- `A` and `B` overlap: they intersect and neither contains the other. -/
def Overlap (A B : VSet V) : Prop :=
  (∃ x, A x ∧ B x) ∧ (∃ x, A x ∧ ¬ B x) ∧ (∃ x, B x ∧ ¬ A x)

theorem Overlap.symm {A B : VSet V} (h : Overlap A B) : Overlap B A :=
  ⟨let ⟨x, ha, hb⟩ := h.1; ⟨x, hb, ha⟩, h.2.2, h.2.1⟩

theorem not_overlap_iff {A B : VSet V} :
    ¬ Overlap A B ↔ (Subset A B ∨ Subset B A ∨ Disjoint A B) := by
  constructor
  · intro h
    refine Classical.byContradiction fun hc => h ?_
    have h1 : ¬ Subset A B := fun hs => hc (Or.inl hs)
    have h2 : ¬ Subset B A := fun hs => hc (Or.inr (Or.inl hs))
    have h3 : ¬ Disjoint A B := fun hs => hc (Or.inr (Or.inr hs))
    refine ⟨?_, ?_, ?_⟩
    · exact Classical.byContradiction fun hne =>
        h3 fun x ha hb => hne ⟨x, ha, hb⟩
    · exact Classical.byContradiction fun hne =>
        h1 fun x ha => Classical.byContradiction fun hb => hne ⟨x, ha, hb⟩
    · exact Classical.byContradiction fun hne =>
        h2 fun x hb => Classical.byContradiction fun ha => hne ⟨x, hb, ha⟩
  · rintro (hs | hs | hd) ⟨⟨x, hxa, hxb⟩, ⟨y, hya, hyb⟩, ⟨z, hzb, hza⟩⟩
    · exact hyb (hs y hya)
    · exact hza (hs z hzb)
    · exact hd x hxa hxb

end VSet

open VSet

namespace Graph

variable {V : Type u} (G : Graph V)

/-- `M` is a module: every vertex outside `M` is adjacent either to all of `M`
or to none of it. -/
def IsModule (M : VSet V) : Prop :=
  ∀ ⦃x y z : V⦄, M x → M y → ¬ M z → (G.adj x z ↔ G.adj y z)

/-- Modules are invariant under extensional equality of vertex sets. -/
theorem IsModule.congr {G : Graph V} {M N : VSet V} (h : VSet.Eqv M N)
    (hM : G.IsModule M) : G.IsModule N := by
  intro x y z hx hy hz
  exact hM ((h x).2 hx) ((h y).2 hy) (fun hzM => hz ((h z).1 hzM))

theorem isModule_empty : G.IsModule VSet.empty := by
  intro x _ _ hx
  exact hx.elim

theorem isModule_univ : G.IsModule VSet.univ := by
  intro _ _ _ _ _ hz
  exact (hz trivial).elim

theorem isModule_single (v : V) : G.IsModule (VSet.single v) := by
  intro x y z hx hy _
  have hx : x = v := hx
  have hy : y = v := hy
  subst hx; subst hy
  exact Iff.rfl

/-- The complement graph. -/
def compl : Graph V where
  adj x y := ¬ G.adj x y ∧ x ≠ y
  symm := fun ⟨h, hne⟩ => ⟨fun h' => h (G.symm h'), fun e => hne e.symm⟩
  loopless := fun _ h => h.2 rfl

@[simp] theorem compl_adj (x y : V) : G.compl.adj x y ↔ ¬ G.adj x y ∧ x ≠ y :=
  Iff.rfl

theorem compl_compl_adj (x y : V) : G.compl.compl.adj x y ↔ G.adj x y := by
  simp only [compl_adj]
  constructor
  · rintro ⟨h, hne⟩
    exact Classical.byContradiction fun ha => h ⟨ha, hne⟩
  · intro h
    refine ⟨fun ⟨hn, _⟩ => hn h, fun e => ?_⟩
    subst e; exact G.loopless _ h

private theorem iff_of_not_iff_not {a b : Prop} (h : ¬ a ↔ ¬ b) : a ↔ b :=
  ⟨fun ha => Classical.byContradiction fun hb => h.2 hb ha,
   fun hb => Classical.byContradiction fun ha => h.1 ha hb⟩

/-- `G` and its complement have exactly the same modules. -/
theorem isModule_compl_iff (M : VSet V) : G.compl.IsModule M ↔ G.IsModule M := by
  have key : ∀ ⦃x z⦄, M x → ¬ M z → x ≠ z := by
    intro x z hx hz e; subst e; exact hz hx
  constructor
  · intro h x y z hx hy hz
    have := h hx hy hz
    simp only [compl_adj] at this
    exact iff_of_not_iff_not
      ⟨fun hnx => (this.1 ⟨hnx, key hx hz⟩).1, fun hny => (this.2 ⟨hny, key hy hz⟩).1⟩
  · intro h x y z hx hy hz
    have := h hx hy hz
    simp only [compl_adj]
    exact ⟨fun ⟨hnx, _⟩ => ⟨fun hay => hnx (this.2 hay), key hy hz⟩,
           fun ⟨hny, _⟩ => ⟨fun hax => hny (this.1 hax), key hx hz⟩⟩

/-! ### Closure properties (modules form a partitive family) -/

variable {G}

/-- The intersection of two modules is a module. -/
theorem IsModule.inter {M N : VSet V} (hM : G.IsModule M) (hN : G.IsModule N) :
    G.IsModule (VSet.inter M N) := by
  intro x y z ⟨hxM, hxN⟩ ⟨hyM, hyN⟩ hz
  by_cases hzM : M z
  · have hzN : ¬ N z := fun hzN => hz ⟨hzM, hzN⟩
    exact hN hxN hyN hzN
  · exact hM hxM hyM hzM

/-- The union of two intersecting modules is a module. -/
theorem IsModule.union_of_meet {M N : VSet V} (hM : G.IsModule M) (hN : G.IsModule N)
    {w : V} (hwM : M w) (hwN : N w) : G.IsModule (VSet.union M N) := by
  intro x y z hx hy hz
  have hzM : ¬ M z := fun h => hz (Or.inl h)
  have hzN : ¬ N z := fun h => hz (Or.inr h)
  -- every vertex of `M ∪ N` behaves like `w` with respect to `z`
  have hw : ∀ a, VSet.union M N a → (G.adj a z ↔ G.adj w z) := by
    rintro a (ha | ha)
    · exact hM ha hwM hzM
    · exact hN ha hwN hzN
  exact (hw x hx).trans (hw y hy).symm

/-- If `N` is a module not contained in the module `M`, then `M \ N` is a
module.  (In particular this holds when `M` and `N` overlap.) -/
theorem IsModule.diff_of_not_subset {M N : VSet V} (hM : G.IsModule M)
    (hN : G.IsModule N) {u : V} (huN : N u) (huM : ¬ M u) :
    G.IsModule (VSet.diff M N) := by
  intro x y z ⟨hxM, hxN⟩ ⟨hyM, hyN⟩ hz
  by_cases hzM : M z
  · have hzN : N z := Classical.byContradiction fun h => hz ⟨hzM, h⟩
    -- z and u lie in N, x and y lie outside N
    have h1 : G.adj z x ↔ G.adj u x := hN hzN huN hxN
    have h2 : G.adj z y ↔ G.adj u y := hN hzN huN hyN
    -- x and y lie in M, u lies outside M
    have h3 : G.adj x u ↔ G.adj y u := hM hxM hyM huM
    have h3' : G.adj u x ↔ G.adj u y :=
      ⟨fun h => G.symm (h3.1 (G.symm h)), fun h => G.symm (h3.2 (G.symm h))⟩
    have : G.adj z x ↔ G.adj z y := h1.trans (h3'.trans h2.symm)
    exact ⟨fun h => G.symm (this.1 (G.symm h)), fun h => G.symm (this.2 (G.symm h))⟩
  · exact hM hxM hyM hzM

theorem IsModule.diff_of_overlap {M N : VSet V} (hM : G.IsModule M)
    (hN : G.IsModule N) (h : VSet.Overlap M N) : G.IsModule (VSet.diff M N) :=
  let ⟨_, _, ⟨_, huN, huM⟩⟩ := h
  hM.diff_of_not_subset hN huN huM

end Graph

end ModularDecomposition
