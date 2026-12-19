import ModularDecomposition.Basic

/-!
# Strong modules and factorizing permutations

* `G.IsStrong M` : `M` is a module overlapping no other module.
* `IsInterval σ M` : the vertices of `M` form a contiguous block of the list `σ`.
* `G.IsFactorizing σ` : `σ` is a permutation of all vertices in which every
  strong module is an interval (Capelle; de Montgolfier's thesis; the output
  of the first phase of `dm.c`, function `algo1`).

The earlier draft required *every* module to be an interval; that is false in
general (in an edgeless graph on `{a,b,c}` every subset is a module, but `{a,c}`
and `{a,b}` cannot both be intervals together with `{b,c}`), so the definition
below only quantifies over strong modules, as in the papers.
-/

namespace ModularDecomposition

universe u

open VSet

namespace Graph

variable {V : Type u} (G : Graph V)

/-- A strong module is a module that overlaps no module. -/
def IsStrong (M : VSet V) : Prop :=
  G.IsModule M ∧ ∀ N, G.IsModule N → ¬ VSet.Overlap M N

theorem IsStrong.isModule {G : Graph V} {M : VSet V} (h : G.IsStrong M) :
    G.IsModule M := h.1

/-- Strong modules form a laminar family. -/
theorem IsStrong.not_overlap {G : Graph V} {M N : VSet V} (hM : G.IsStrong M)
    (hN : G.IsStrong N) : ¬ VSet.Overlap M N :=
  hM.2 N hN.1

theorem IsStrong.congr {G : Graph V} {M N : VSet V} (h : VSet.Eqv M N)
    (hM : G.IsStrong M) : G.IsStrong N := by
  refine ⟨hM.1.congr h, fun P hP ⟨⟨x, hxN, hxP⟩, ⟨y, hyN, hyP⟩, ⟨z, hzP, hzN⟩⟩ => ?_⟩
  exact hM.2 P hP
    ⟨⟨x, (h x).2 hxN, hxP⟩, ⟨y, (h y).2 hyN, hyP⟩, ⟨z, hzP, fun hz => hzN ((h z).1 hz)⟩⟩

theorem isStrong_empty : G.IsStrong VSet.empty :=
  ⟨G.isModule_empty, fun _ _ ⟨⟨_, hx, _⟩, _⟩ => hx⟩

theorem isStrong_univ : G.IsStrong VSet.univ :=
  ⟨G.isModule_univ, fun _ _ ⟨_, _, ⟨_, _, hz⟩⟩ => hz trivial⟩

theorem isStrong_single (v : V) : G.IsStrong (VSet.single v) := by
  refine ⟨G.isModule_single v, fun N _ ⟨⟨x, hx, hxN⟩, ⟨y, hy, hyN⟩, _⟩ => ?_⟩
  have hx : x = v := hx
  have hy : y = v := hy
  subst hx; subst hy
  exact hyN hxN

/-- `G` and its complement have the same strong modules. -/
theorem isStrong_compl_iff (M : VSet V) : G.compl.IsStrong M ↔ G.IsStrong M := by
  unfold IsStrong
  constructor
  · rintro ⟨hM, hN⟩
    exact ⟨(G.isModule_compl_iff M).1 hM,
      fun N hN' => hN N ((G.isModule_compl_iff N).2 hN')⟩
  · rintro ⟨hM, hN⟩
    exact ⟨(G.isModule_compl_iff M).2 hM,
      fun N hN' => hN N ((G.isModule_compl_iff N).1 hN')⟩

end Graph

/-! ### Permutations and intervals -/

section Perm

variable {V : Type u}

/-- `σ` lists every vertex exactly once. -/
def IsPerm (σ : List V) : Prop := σ.Nodup ∧ ∀ v, v ∈ σ

/-- `M` is exactly the set of entries of a contiguous block of `σ`. -/
def IsInterval (σ : List V) (M : VSet V) : Prop :=
  ∃ l₁ l l₂, σ = l₁ ++ l ++ l₂ ∧ ∀ v, M v ↔ v ∈ l

theorem isInterval_empty (σ : List V) : IsInterval σ VSet.empty :=
  ⟨[], [], σ, by simp, fun _ => ⟨False.elim, fun h => by simp at h⟩⟩

theorem isInterval_univ {σ : List V} (h : ∀ v, v ∈ σ) : IsInterval σ VSet.univ :=
  ⟨[], σ, [], by simp, fun v => ⟨fun _ => h v, fun _ => trivial⟩⟩

theorem isInterval_single {σ : List V} {v : V} (h : v ∈ σ) :
    IsInterval σ (VSet.single v) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  refine ⟨s, [v], t, by simp, fun x => ?_⟩
  simp [VSet.single]

/-- An interval of a list is an infix of it. -/
theorem IsInterval.of_infix {σ l : List V} {M : VSet V} (h : l <:+: σ)
    (hM : ∀ v, M v ↔ v ∈ l) : IsInterval σ M := by
  obtain ⟨l₁, l₂, rfl⟩ := h
  exact ⟨l₁, l, l₂, rfl, hM⟩

end Perm

namespace Graph

variable {V : Type u} (G : Graph V)

/-- A factorizing permutation: a vertex ordering in which every strong module
is an interval. -/
def IsFactorizing (σ : List V) : Prop :=
  IsPerm σ ∧ ∀ M, G.IsStrong M → IsInterval σ M

/-- Factorizing permutations of `G` and of its complement coincide. -/
theorem isFactorizing_compl_iff (σ : List V) :
    G.compl.IsFactorizing σ ↔ G.IsFactorizing σ := by
  unfold IsFactorizing
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun M hM => h M ((G.isStrong_compl_iff M).2 hM)⟩
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun M hM => h M ((G.isStrong_compl_iff M).1 hM)⟩

end Graph

end ModularDecomposition
