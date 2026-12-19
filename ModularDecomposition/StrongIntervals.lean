import ModularDecomposition.Connectivity

/-!
# Phase 2, core lemma: strong modules are the non-overlapped module intervals

Phase 2 of `dm.c` (`algo2`, after Bergeron–Chauve–de Montgolfier–Raffinot)
never looks at modules in general: it works only with **intervals** of the
factorizing permutation.  It computes all intervals that are modules (through the
generator `L2/R2`, then `L/R`) and keeps those that overlap no other module
interval (Algo 6, `fortg/fortd`).  This file proves that this is right.

We renumber vertices by their position in the factorizing permutation, so the
graph lives on `Fin n` and the permutation is the identity order; intervals are
`rng i j = {v | i ≤ v ≤ j}`.  `FactId G` says that this order is factorizing.

Main theorem (`isStrong_rng_iff`): for a factorizing order, an interval is a
strong module **iff** it is a module and overlaps no module interval.

Proof idea.  If a module interval `M` is not strong, take the minimal strong
module `S ⊋ M`.  If `G[S]` and its complement are connected, every proper
submodule of `S` lies in a proper strong submodule (`exists_strong_between`),
which contradicts minimality.  If `G[S]` is disconnected, `M` is a union of at
least two components; the component at the end of `M` together with the next
component of `S` is a module interval overlapping `M`.  The co-disconnected case
is the same argument in the complement.
-/

namespace ModularDecomposition

open VSet

namespace Graph

variable {n : Nat}

/-- The interval `[i, j]` of positions. -/
def rng (i j : Nat) : VSet (Fin n) := fun v => i ≤ v.val ∧ v.val ≤ j

/-- The identity order on `Fin n` is a factorizing permutation of `G`. -/
def FactId (G : Graph (Fin n)) : Prop :=
  ∀ M, G.IsStrong M → (∃ v, M v) → ∃ i j, VSet.Eqv M (rng i j)

variable {G : Graph (Fin n)}

theorem FactId.compl (h : FactId G) : FactId G.compl :=
  fun M hM hne => h M ((G.isStrong_compl_iff M).1 hM) hne

theorem mem_finRange' (v : Fin n) : v ∈ List.finRange n := List.mem_finRange v

/-- **Disconnected case.** -/
theorem overlap_of_disconnected (hF : FactId G) {S : VSet (Fin n)} (hS : G.IsStrong S)
    {i j : Nat} (hij : i ≤ j) (hjn : j < n) (hMS : VSet.Subset (rng i j) S)
    (hmin : ∀ T, G.IsStrong T → VSet.Subset (rng (n := n) i j) T → VSet.Subset T S →
      VSet.Subset S T)
    (hMod : G.IsModule (rng (n := n) i j)) (hns : ¬ G.IsStrong (rng (n := n) i j))
    (hdis : ¬ G.Connected S) :
    ∃ i' j', G.IsModule (rng (n := n) i' j') ∧ VSet.Overlap (rng (n := n) i j) (rng i' j') := by
  -- a component meeting `M` lies in `M`
  have compSub : ∀ v, rng (n := n) i j v → VSet.Subset (G.comp S v) (rng i j) := by
    intro v hv
    have hC := comp_isStrong hS v
    rcases VSet.not_overlap_iff.1 (hC.2 _ hMod) with hs | hs | hs
    · exact hs
    · exfalso
      have hSC := hmin _ hC hs comp_subset
      apply hdis
      intro x y hx hy
      exact (hSC x hx).symm.trans (hSC y hy)
    · exact (hs v (mem_comp_self (hMS v hv)) hv).elim
  -- a component through a vertex outside `M` misses `M`
  have compDisj : ∀ y, S y → ¬ rng (n := n) i j y → ∀ m, G.comp S y m → ¬ rng (n := n) i j m :=
    fun y _ hy m hm hmM => hy (compSub m hmM y hm.symm)
  -- `M` is not all of `S`
  have hs : ∃ s, S s ∧ ¬ rng (n := n) i j s := Classical.byContradiction fun hno =>
    hns (hS.congr fun v => ⟨fun hv => Classical.byContradiction fun h => hno ⟨v, hv, h⟩,
      fun hv => hMS v hv⟩)
  obtain ⟨s, hsS, hsM⟩ := hs
  obtain ⟨a, b, hab⟩ := hF S hS ⟨s, hsS⟩
  -- `M` is not a single component
  have notComp : ∀ v, ∃ m, rng (n := n) i j m ∧ ¬ G.comp S v m := by
    intro v
    refine Classical.byContradiction fun hno => hns ?_
    have hsub : VSet.Subset (rng (n := n) i j) (G.comp S v) := fun m hm =>
      Classical.byContradiction fun h => hno ⟨m, hm, h⟩
    have hv : rng (n := n) i j v := by
      obtain ⟨m, hm⟩ : ∃ m : Fin n, rng (n := n) i j m := ⟨⟨i, by omega⟩, Nat.le_refl _, hij⟩
      exact compSub m hm v (hsub m hm).symm
    exact (comp_isStrong hS v).congr fun m => ⟨fun h => compSub v hv m h, fun h => hsub m h⟩
  have hjS : S ⟨j, hjn⟩ := hMS _ ⟨hij, Nat.le_refl _⟩
  have hiS : S ⟨i, by omega⟩ := hMS _ ⟨Nat.le_refl _, hij⟩
  have habj := (hab ⟨j, hjn⟩).1 hjS
  have habi := (hab ⟨i, by omega⟩).1 hiS
  have habs := (hab s).1 hsS
  simp only [rng] at habj habi habs
  -- module made of two components
  have unionMod : ∀ x y, G.IsModule (fun v => G.comp S x v ∨ G.comp S y v) := by
    intro x y a' b' z ha hb hz
    by_cases hzS : S z
    · have hzx : ¬ G.comp S x z := fun h => hz (Or.inl h)
      have hzy : ¬ G.comp S y z := fun h => hz (Or.inr h)
      have na : ¬ G.adj a' z := by
        rcases ha with h | h
        · exact comp_no_edge h hzS hzx
        · exact comp_no_edge h hzS hzy
      have nb : ¬ G.adj b' z := by
        rcases hb with h | h
        · exact comp_no_edge h hzS hzx
        · exact comp_no_edge h hzS hzy
      exact ⟨fun h => (na h).elim, fun h => (nb h).elim⟩
    · have sa : S a' := ha.elim (comp_subset a') (comp_subset a')
      have sb : S b' := hb.elim (comp_subset b') (comp_subset b')
      exact hS.1 sa sb hzS
  by_cases hright : j < s.val
  · -- the component after `M`
    let y : Fin n := ⟨j + 1, by omega⟩
    let jj : Fin n := ⟨j, hjn⟩
    have hyS : S y := (hab y).2 ⟨by simp only [y]; omega, by simp only [y]; omega⟩
    have hyM : ¬ rng (n := n) i j y := by simp only [rng, y]; omega
    obtain ⟨c1, c2, hC⟩ := hF _ (comp_isStrong hS jj) ⟨jj, mem_comp_self hjS⟩
    obtain ⟨e1, e2, hE⟩ := hF _ (comp_isStrong hS y) ⟨y, mem_comp_self hyS⟩
    have hjC := (hC jj).1 (mem_comp_self hjS)
    have hyE := (hE y).1 (mem_comp_self hyS)
    simp only [rng, jj, y] at hjC hyE
    have hEv : ∀ v : Fin n, G.comp S y v → j < v.val := by
      intro v hv
      refine Classical.byContradiction fun hlt => ?_
      have hvE := (hE v).1 hv
      simp only [rng] at hvE
      have : G.comp S y jj := (hE jj).2 ⟨by simp only [jj]; omega, by simp only [jj]; omega⟩
      exact compDisj y hyS hyM jj this ⟨hij, Nat.le_refl _⟩
    have hN : VSet.Eqv (fun v => G.comp S jj v ∨ G.comp S y v) (rng c1 e2) := by
      intro v
      constructor
      · rintro (h | h)
        · have := (hC v).1 h
          have := (compSub jj ⟨hij, Nat.le_refl _⟩ v h).2
          simp only [rng] at *; omega
        · have := (hE v).1 h
          have := hEv v h
          simp only [rng] at *; omega
      · intro h
        simp only [rng] at h
        by_cases hv : v.val ≤ j
        · exact Or.inl ((hC v).2 ⟨by omega, by omega⟩)
        · exact Or.inr ((hE v).2 ⟨by omega, by omega⟩)
    refine ⟨c1, e2, (unionMod jj y).congr hN, ?_, ?_, ?_⟩
    · exact ⟨jj, ⟨hij, Nat.le_refl _⟩, (hN jj).1 (Or.inl (mem_comp_self hjS))⟩
    · obtain ⟨m, hm, hmC⟩ := notComp jj
      refine ⟨m, hm, fun h => ?_⟩
      rcases (hN m).2 h with h | h
      · exact hmC h
      · exact compDisj y hyS hyM m h hm
    · exact ⟨y, (hN y).1 (Or.inr (mem_comp_self hyS)), hyM⟩
  · -- the component before `M`
    have hsi : s.val < i := by
      simp only [rng] at hsM; omega
    let y : Fin n := ⟨i - 1, by omega⟩
    let ii : Fin n := ⟨i, by omega⟩
    have hyS : S y := (hab y).2 ⟨by simp only [y]; omega, by simp only [y]; omega⟩
    have hyM : ¬ rng (n := n) i j y := by simp only [rng, y]; omega
    have hiM : rng (n := n) i j ii := ⟨Nat.le_refl _, hij⟩
    obtain ⟨c1, c2, hC⟩ := hF _ (comp_isStrong hS ii) ⟨ii, mem_comp_self hiS⟩
    obtain ⟨e1, e2, hE⟩ := hF _ (comp_isStrong hS y) ⟨y, mem_comp_self hyS⟩
    have hiC := (hC ii).1 (mem_comp_self hiS)
    have hyE := (hE y).1 (mem_comp_self hyS)
    simp only [rng, ii, y] at hiC hyE
    have hEv : ∀ v : Fin n, G.comp S y v → v.val < i := by
      intro v hv
      refine Classical.byContradiction fun hlt => ?_
      have hvE := (hE v).1 hv
      simp only [rng] at hvE
      have : G.comp S y ii := (hE ii).2 ⟨by simp only [ii]; omega, by simp only [ii]; omega⟩
      exact compDisj y hyS hyM ii this hiM
    have hN : VSet.Eqv (fun v => G.comp S ii v ∨ G.comp S y v) (rng e1 c2) := by
      intro v
      constructor
      · rintro (h | h)
        · have := (hC v).1 h
          have := (compSub ii hiM v h).1
          simp only [rng] at *; omega
        · have := (hE v).1 h
          have := hEv v h
          simp only [rng] at *; omega
      · intro h
        simp only [rng] at h
        by_cases hv : i ≤ v.val
        · exact Or.inl ((hC v).2 ⟨by omega, by omega⟩)
        · exact Or.inr ((hE v).2 ⟨by omega, by omega⟩)
    refine ⟨e1, c2, (unionMod ii y).congr hN, ?_, ?_, ?_⟩
    · exact ⟨ii, hiM, (hN ii).1 (Or.inl (mem_comp_self hiS))⟩
    · obtain ⟨m, hm, hmC⟩ := notComp ii
      refine ⟨m, hm, fun h => ?_⟩
      rcases (hN m).2 h with h | h
      · exact hmC h
      · exact compDisj y hyS hyM m h hm
    · exact ⟨y, (hN y).1 (Or.inr (mem_comp_self hyS)), hyM⟩

/-- **Strong intervals.** For a factorizing order, an interval is a strong module
iff it is a module and overlaps no module interval. -/
theorem isStrong_rng_iff (hF : FactId G) {i j : Nat} (hij : i ≤ j) (hjn : j < n) :
    G.IsStrong (rng (n := n) i j) ↔
      G.IsModule (rng (n := n) i j) ∧
        ∀ i' j', G.IsModule (rng (n := n) i' j') → ¬ VSet.Overlap (rng (n := n) i j) (rng i' j') := by
  constructor
  · exact fun h => ⟨h.1, fun i' j' hm => h.2 _ hm⟩
  · rintro ⟨hMod, hno⟩
    refine Classical.byContradiction fun hns => ?_
    obtain ⟨S, hS, hMS, hmin⟩ := exists_minimal_strong (G := G) mem_finRange' (rng (n := n) i j)
    by_cases hc : G.Connected S
    · by_cases hc' : G.compl.Connected S
      · -- prime case: contradiction with minimality
        have hprop : ∃ v, S v ∧ ¬ rng (n := n) i j v := Classical.byContradiction fun hno' =>
          hns (hS.congr fun v => ⟨fun hv => Classical.byContradiction fun h => hno' ⟨v, hv, h⟩,
            fun hv => hMS v hv⟩)
        obtain ⟨T, hT, hMT, hTS, ⟨v, hvS, hvT⟩⟩ := exists_strong_between mem_finRange' hS hc hc'
          _ hMod hMS hprop ⟨⟨i, by omega⟩, Nat.le_refl _, hij⟩
        exact hvT (hmin T hT hMT hTS v hvS)
      · -- co-disconnected: the same argument in the complement
        obtain ⟨i', j', hm, hov⟩ := overlap_of_disconnected (G := G.compl) hF.compl
          ((G.isStrong_compl_iff S).2 hS) hij hjn hMS
          (fun T hT hMT hTS => hmin T ((G.isStrong_compl_iff T).1 hT) hMT hTS)
          ((G.isModule_compl_iff _).2 hMod)
          (fun h => hns ((G.isStrong_compl_iff _).1 h)) hc'
        exact hno i' j' ((G.isModule_compl_iff _).1 hm) hov
    · obtain ⟨i', j', hm, hov⟩ := overlap_of_disconnected hF hS hij hjn hMS hmin hMod hns hc
      exact hno i' j' hm hov

end Graph

end ModularDecomposition
