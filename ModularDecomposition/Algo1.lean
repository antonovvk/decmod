import ModularDecomposition.Refinement

/-!
# Phase 1 end to end: `algo1` computes a factorizing permutation

`algo1` in `dm.c` alternates two regimes:

* **refinement** around a centre `c` inside one class (pivot steps,
  `Raffiner`), and
* **relaunch**: when no pivot splits anything, every class is a module; the
  first non-singleton class `X` gets a new centre `x ∈ X` and is split into
  `N̄(x) ∩ X, {x}, N(x) ∩ X` (the code after `Init Partition`).

The abstract machine `AlgStep` has exactly these transitions, plus `settle`
(refinement is stable: no vertex of the active segment splits one of its
classes).  Main result: `algo1_correct` — a run from the trivial partition
`[σ]` that ends in a stable partition into classes of size ≤ 1 yields a
factorizing permutation.

What is *not* covered here: that the pivot scheduling of `dm.c` (Hopcroft-style
`pivot`/`module` stacks) reaches a stable state before relaunching, and
termination.
-/

namespace ModularDecomposition

universe u

open VSet OPart

variable {V : Type u} [DecidableEq V]

namespace Graph

variable (G : Graph V)

/-- A stable partition: classes are modules and disjoint strong modules do not
cross. -/
structure Stable (P : OPart V) : Prop where
  nodup : P.flatten.Nodup
  modules : ∀ X ∈ P, G.IsModule (fun v => v ∈ X)
  mfpo : G.IsMFPO P

variable {G}

omit [DecidableEq V] in
/-- A module avoiding `c` is seen uniformly by `c`. -/
theorem IsModule.adj_iff_of_not_mem {M : VSet V} (hM : G.IsModule M) {c x y : V}
    (hc : ¬ M c) (hx : M x) (hy : M y) : G.adj c x ↔ G.adj c y := by
  have h := hM hx hy hc
  exact ⟨fun h' => G.symm (h.1 (G.symm h')), fun h' => G.symm (h.2 (G.symm h'))⟩

/-- The trivial partition `[σ]` is stable. -/
theorem stable_init {σ : List V} (hσ : IsPerm σ) : G.Stable [σ] := by
  refine ⟨by simpa using hσ.1, ?_, ?_⟩
  · intro X hX x y z _ _ hz
    simp only [List.mem_singleton] at hX
    subst hX
    exact (hz (hσ.2 z)).elim
  · intro A B _ _ _ ⟨⟨a, b, _, _, ha, hb, h⟩, _⟩
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at ha hb
    simp [pos, ha, hb] at h

/-! ### Relaunch -/

variable [DecidableRel G.adj]

theorem centre_nodup {X : List V} {c : V} (hX : X.Nodup) :
    (X.filter (fun x => x ≠ c ∧ ¬ G.adj c x) ++ c :: X.filter (fun x => G.adj c x)).Nodup := by
  rw [List.nodup_append, List.nodup_cons]
  refine ⟨hX.filter _, ⟨?_, hX.filter _⟩, ?_⟩
  · intro h; simp [List.mem_filter, G.loopless] at h
  · intro a ha b hb
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_cons] at ha hb
    rcases hb with rfl | ⟨_, hb⟩
    · exact ha.2.1
    · rintro rfl; exact ha.2.2 hb

theorem mem_centre {X : List V} {c : V} (hc : c ∈ X) (a : V) :
    a ∈ X.filter (fun x => x ≠ c ∧ ¬ G.adj c x) ++ c :: X.filter (fun x => G.adj c x) ↔
      a ∈ X := by
  by_cases hac : a = c
  · subst hac; simp [hc]
  · by_cases ha : G.adj c a <;> simp [List.mem_filter, hac, ha]

theorem centre_perm {X : List V} {c : V} (hX : X.Nodup) (hc : c ∈ X) :
    (X.filter (fun x => x ≠ c ∧ ¬ G.adj c x) ++ c :: X.filter (fun x => G.adj c x)).Perm X :=
  (List.perm_ext_iff_of_nodup (centre_nodup hX) hX).2 (mem_centre hc)

theorem flatten_centreSplit (X : List V) (c : V) :
    ((G.centreSplit X c).1 ++ [c] :: (G.centreSplit X c).2).flatten =
      X.filter (fun x => x ≠ c ∧ ¬ G.adj c x) ++ c :: X.filter (fun x => G.adj c x) := by
  simp [centreSplit]

theorem pos_relaunch {Pre Post : OPart V} {X : List V} {c x : V}
    (hnd : (Pre ++ X :: Post).flatten.Nodup) (hx : x ∈ X) :
    pos (Pre ++ ((G.centreSplit X c).1 ++ [c] :: (G.centreSplit X c).2) ++ Post) x =
      Pre.length + (if x = c then 1 else if G.adj c x then 2 else 0) := by
  have hxPre : x ∉ Pre.flatten := by
    rw [List.flatten_append, List.nodup_append] at hnd
    exact fun h => hnd.2.2 x h x (by simp [hx]) rfl
  have e : Pre ++ ((G.centreSplit X c).1 ++ [c] :: (G.centreSplit X c).2) ++ Post =
      Pre ++ (X.filter (fun x => x ≠ c ∧ ¬ G.adj c x) :: [c] ::
        X.filter (fun x => G.adj c x) :: Post) := by simp [centreSplit]
  rw [e, pos_append_of_not_mem _ hxPre]
  by_cases hxc : x = c
  · subst hxc; simp [pos]
  · by_cases ha : G.adj c x <;> simp [pos, List.mem_filter, hx, hxc, ha]

/-- **Relaunch establishes the refinement invariant**: in a stable partition,
splitting a class `X` around any `c ∈ X` (centre rule) gives a state satisfying
`CentredInv`.  (For `Pre = Post = []`, `X = σ` this is the initial centre rule.) -/
theorem Stable.relaunch {Pre Post : OPart V} {X : List V} {c : V}
    (h : G.Stable (Pre ++ X :: Post)) (hc : c ∈ X) :
    G.CentredInv Pre c (G.centreSplit X c).1 (G.centreSplit X c).2 Post := by
  have hXnd : X.Nodup := by
    have := h.nodup
    rw [List.flatten_append, List.flatten_cons, List.nodup_append, List.nodup_append] at this
    exact this.2.1.1
  have hXmod := h.modules X (by simp)
  have hact : ∀ v, v ∈ ((G.centreSplit X c).1 ++ [c] :: (G.centreSplit X c).2).flatten ↔
      v ∈ X := fun v => by rw [flatten_centreSplit]; exact mem_centre hc v
  have hmods : ∀ Y, Y ∈ Pre ∨ Y ∈ Post → G.IsModule (fun v => v ∈ Y) := by
    rintro Y (hY | hY) <;> exact h.modules Y (by simp [hY])
  refine ⟨?_, ?_, ?_, ?_, fun Y hY => hmods Y (Or.inl hY), fun Y hY => hmods Y (Or.inr hY),
    ?_, ?_⟩
  · -- no repeated vertex
    have e1 : (Pre ++ ((G.centreSplit X c).1 ++ [c] :: (G.centreSplit X c).2) ++ Post).flatten =
        Pre.flatten ++ ((X.filter (fun x => x ≠ c ∧ ¬ G.adj c x) ++
          c :: X.filter (fun x => G.adj c x)) ++ Post.flatten) := by simp [centreSplit]
    have e2 : (Pre ++ X :: Post).flatten = Pre.flatten ++ (X ++ Post.flatten) := by simp
    have hnd := h.nodup
    rw [e2] at hnd
    rw [e1]
    exact (List.Perm.nodup_iff
      (List.Perm.append_left _ (List.Perm.append_right _ (centre_perm hXnd hc)))).2 hnd
  · intro Y hY x hx
    simp only [centreSplit, List.mem_singleton] at hY
    subst hY
    simp only [List.mem_filter, decide_eq_true_eq] at hx
    exact hx.2.2
  · intro Y hY x hx
    simp only [centreSplit, List.mem_singleton] at hY
    subst hY
    exact of_decide_eq_true (List.mem_filter.1 hx).2
  · exact hXmod.congr (fun v => (hact v).symm)
  · -- no strong module avoiding `c` overlaps a class
    intro M hM hcM Y hY hov
    simp only [centreSplit, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.cons_append, List.nil_append] at hY
    rcases hY with (hY | rfl | rfl | rfl) | hY
    · exact hM.2 _ (hmods Y (Or.inl hY)) hov
    · obtain ⟨⟨x, hxM, hxY⟩, ⟨y, hyM, hyY⟩, ⟨z, hzY, hzM⟩⟩ := hov
      simp only [List.mem_filter, decide_eq_true_eq] at hxY hyY hzY
      rcases VSet.not_overlap_iff.1 (hM.2 _ hXmod) with hs | hs | hs
      · have hyX : y ∈ X := hs y hyM
        have hyc : y ≠ c := fun e => hcM (e ▸ hyM)
        have huni := hM.1.adj_iff_of_not_mem hcM hxM hyM
        have hay : G.adj c y := Classical.byContradiction fun hn => hyY ⟨hyX, hyc, hn⟩
        exact hxY.2.2 (huni.2 hay)
      · exact hzM (hs z hzY.1)
      · exact hs x hxM hxY.1
    · obtain ⟨⟨x, hxM, hxY⟩, _⟩ := hov
      simp only [List.mem_singleton] at hxY
      exact hcM (hxY ▸ hxM)
    · obtain ⟨⟨x, hxM, hxY⟩, ⟨y, hyM, hyY⟩, ⟨z, hzY, hzM⟩⟩ := hov
      simp only [List.mem_filter, decide_eq_true_eq] at hxY hyY hzY
      rcases VSet.not_overlap_iff.1 (hM.2 _ hXmod) with hs | hs | hs
      · have hyX : y ∈ X := hs y hyM
        have huni := hM.1.adj_iff_of_not_mem hcM hxM hyM
        exact hyY ⟨hyX, huni.1 hxY.2⟩
      · exact hzM (hs z hzY.1)
      · exact hs x hxM hxY.1
    · exact hM.2 _ (hmods Y (Or.inr hY)) hov
  · -- MFPO
    intro A B hA hB hAB hcr
    have hrepl : ∀ x y,
        Before (Pre ++ ((G.centreSplit X c).1 ++ [c] :: (G.centreSplit X c).2) ++ Post) x y →
        Before (Pre ++ X :: Post) x y ∨ (x ∈ X ∧ y ∈ X) := by
      intro x y hxy
      have e : Pre ++ ((G.centreSplit X c).1 ++ [c] :: (G.centreSplit X c).2) ++ Post =
          Pre ++ (((G.centreSplit X c).1 ++ [c] :: (G.centreSplit X c).2) ++ Post) := by simp
      rw [e] at hxy
      exact before_of_replace hact hxy
    -- if one of the sets avoids `X`, every comparison is old
    have allOld : (¬ ∃ a, A a ∧ a ∈ X) ∨ (¬ ∃ b, B b ∧ b ∈ X) → False := by
      intro hno
      obtain ⟨⟨a1, b1, ha1, hb1, h1⟩, ⟨a2, b2, ha2, hb2, h2⟩⟩ := hcr
      apply h.mfpo A B hA hB hAB
      refine ⟨⟨a1, b1, ha1, hb1, ?_⟩, ⟨a2, b2, ha2, hb2, ?_⟩⟩
      · rcases hrepl _ _ h1 with h | ⟨hx, hy⟩
        · exact h
        · rcases hno with hno | hno
          · exact (hno ⟨a1, ha1, hx⟩).elim
          · exact (hno ⟨b1, hb1, hy⟩).elim
      · rcases hrepl _ _ h2 with h | ⟨hx, hy⟩
        · exact h
        · rcases hno with hno | hno
          · exact (hno ⟨a2, ha2, hy⟩).elim
          · exact (hno ⟨b2, hb2, hx⟩).elim
    by_cases hAX : ∃ a, A a ∧ a ∈ X
    · by_cases hBX : ∃ b, B b ∧ b ∈ X
      · obtain ⟨a0, ha0, ha0X⟩ := hAX
        obtain ⟨b0, hb0, hb0X⟩ := hBX
        -- strong modules meeting the module `X` without containing it lie inside `X`
        have inside : ∀ M N : VSet V, G.IsStrong M → VSet.Disjoint M N →
            (∃ m, M m ∧ m ∈ X) → (∃ n, N n ∧ n ∈ X) → ∀ m, M m → m ∈ X := by
          intro M N hM hMN ⟨m0, hm0, hm0X⟩ ⟨n0, hn0, hn0X⟩
          rcases VSet.not_overlap_iff.1 (hM.2 _ hXmod) with hs | hs | hs
          · exact hs
          · exact ((hMN n0 (hs n0 hn0X) hn0)).elim
          · exact (hs m0 hm0 hm0X).elim
        have hAs := inside A B hA hAB ⟨a0, ha0, ha0X⟩ ⟨b0, hb0, hb0X⟩
        have hBs := inside B A hB (fun x hb ha => hAB x ha hb) ⟨b0, hb0, hb0X⟩ ⟨a0, ha0, ha0X⟩
        obtain ⟨⟨a1, b1, ha1, hb1, _, _, h1⟩, ⟨a2, b2, ha2, hb2, _, _, h2⟩⟩ := hcr
        rw [pos_relaunch h.nodup (hAs _ ha1), pos_relaunch h.nodup (hBs _ hb1)] at h1
        rw [pos_relaunch h.nodup (hAs _ ha2), pos_relaunch h.nodup (hBs _ hb2)] at h2
        -- vertices of a module avoiding `c` get the same position, which is 0 or 2
        have same : ∀ M, G.IsModule M → ¬ M c → ∀ x y, M x → M y →
            (if x = c then 1 else if G.adj c x then 2 else 0) =
            (if y = c then 1 else if G.adj c y then 2 else 0) := by
          intro M hM hc x y hx hy
          have hxc : x ≠ c := fun e => hc (e ▸ hx)
          have hyc : y ≠ c := fun e => hc (e ▸ hy)
          have := hM.adj_iff_of_not_mem hc hx hy
          by_cases hax : G.adj c x
          · simp [hxc, hyc, hax, this.1 hax]
          · have hay : ¬ G.adj c y := fun h => hax (this.2 h)
            simp [hxc, hyc, hax, hay]
        have le2 : ∀ x : V, (if x = c then 1 else if G.adj c x then 2 else 0) ≤ 2 := by
          intro x; split <;> (try split) <;> omega
        have ne1 : ∀ M : VSet V, ¬ M c → ∀ x, M x →
            (if x = c then 1 else if G.adj c x then 2 else 0) ≠ 1 := by
          intro M hc x hx
          have hxc : x ≠ c := fun e => hc (e ▸ hx)
          simp only [hxc, ite_false]; split <;> omega
        by_cases hcA : A c
        · have hcB : ¬ B c := fun h => hAB c hcA h
          have e := same B hB.1 hcB b1 b2 hb1 hb2
          have n1 := ne1 B hcB b1 hb1
          have l1 := le2 a2
          omega
        · by_cases hcB : B c
          · have e := same A hA.1 hcA a1 a2 ha1 ha2
            have n1 := ne1 A hcA a1 ha1
            have l1 := le2 b1
            omega
          · have e1 := same A hA.1 hcA a1 a2 ha1 ha2
            have e2 := same B hB.1 hcB b1 b2 hb1 hb2
            omega
      · exact allOld (Or.inr hBX)
    · exact allOld (Or.inl hAX)

/-! ### Settling: a stable refinement makes every class a module -/

/-- No vertex of the active segment splits one of its
classes.  This is the state in which `algo1` has an empty pivot stack. -/
def NoSplit (Act : OPart V) : Prop :=
  ∀ Y ∈ Act, ∀ p, p ∈ Act.flatten → p ∉ Y → ∀ y y', y ∈ Y → y' ∈ Y →
    (G.adj p y ↔ G.adj p y')

omit [DecidableRel G.adj] in
/-- **When no pivot splits anything, the partition is stable.** -/
theorem CentredInv.settle {Pre Post L R : OPart V} {c : V}
    (h : G.CentredInv Pre c L R Post) (hst : NoSplit (G := G) (L ++ [c] :: R)) :
    G.Stable (Pre ++ (L ++ [c] :: R) ++ Post) := by
  refine ⟨h.nodup, ?_, h.mfpo⟩
  intro Y hY
  rcases List.mem_append.1 hY with hY | hY
  · rcases List.mem_append.1 hY with hY | hY
    · exact h.preModule Y hY
    · intro x y z hx hy hz
      by_cases hzS : z ∈ (L ++ [c] :: R).flatten
      · have := hst Y hY z hzS hz x y hx hy
        exact ⟨fun h' => G.symm (this.1 (G.symm h')), fun h' => G.symm (this.2 (G.symm h'))⟩
      · exact h.activeModule (List.mem_flatten.2 ⟨Y, hY, hx⟩)
          (List.mem_flatten.2 ⟨Y, hY, hy⟩) hzS
  · exact h.postModule Y hY

/-! ### Final partition -/

section Final

omit [DecidableEq V] in
theorem mem_takeWhile_imp {p : V → Bool} : ∀ {l : List V} {x : V},
    x ∈ l.takeWhile p → p x = true
  | [], _, h => by simp at h
  | a :: l, x, h => by
    by_cases ha : p a = true
    · rw [List.takeWhile_cons_of_pos ha, List.mem_cons] at h
      rcases h with rfl | h
      · exact ha
      · exact mem_takeWhile_imp h
    · rw [List.takeWhile_cons_of_neg ha] at h; simp at h

omit [DecidableEq V] in
/-- A set contained in a list and *convex* in it (no member after a non-member
that follows a member) is an interval of it. -/
theorem isInterval_of_convex (σ : List V) (M : VSet V) (hsub : ∀ v, M v → v ∈ σ)
    (hconv : ∀ l₁ l₂ l₃ x y z, σ = l₁ ++ x :: (l₂ ++ y :: l₃) → M x → ¬ M y → z ∈ l₃ →
      ¬ M z) :
    IsInterval σ M := by
  classical
  let l₁ := σ.takeWhile (fun v => !decide (M v))
  let r := σ.dropWhile (fun v => !decide (M v))
  let l := r.takeWhile (fun v => decide (M v))
  let l₂ := r.dropWhile (fun v => decide (M v))
  have hσ : σ = l₁ ++ l ++ l₂ := by
    simp only [l₁, l, l₂, r, List.append_assoc, List.takeWhile_append_dropWhile]
  refine ⟨l₁, l, l₂, hσ, fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩
  · have hv' := hsub v hv
    rw [hσ, List.mem_append, List.mem_append] at hv'
    rcases hv' with (h | h) | h
    · have := mem_takeWhile_imp h; simp [hv] at this
    · exact h
    · exfalso
      have hne : l₂ ≠ [] := by intro e; rw [e] at h; simp at h
      have hhd := List.head_dropWhile_not (fun v => decide (M v)) hne
      obtain ⟨h0, l₂', e₂⟩ : ∃ h0 l₂', l₂ = h0 :: l₂' := by
        cases hl : l₂ with
        | nil => exact absurd hl hne
        | cons a t => exact ⟨a, t, rfl⟩
      have hh0 : ¬ M h0 := by
        have : (l₂.head hne) = h0 := by simp [e₂]
        simp only [l₂] at this hhd; rw [this] at hhd; simpa using hhd
      have hv2 : v ∈ l₂' := by
        rw [e₂, List.mem_cons] at h
        rcases h with rfl | h
        · exact absurd hv hh0
        · exact h
      cases hlc : l with
      | nil =>
        have hr : r = h0 :: l₂' := by
          have : r = l ++ l₂ := by simp [l, l₂, List.takeWhile_append_dropWhile]
          rw [this, hlc, e₂]; rfl
        have hrne : r ≠ [] := by rw [hr]; simp
        have := List.head_dropWhile_not (fun v => !decide (M v)) hrne
        simp only [r] at hr; simp only [hr, List.head_cons] at this
        simp at this; exact hh0 this
      | cons x l' =>
        have hx : M x := by
          have : x ∈ l := by rw [hlc]; simp
          simpa using mem_takeWhile_imp this
        apply hconv l₁ l' l₂' x h0 v _ hx hh0 hv2 hv
        rw [hσ, hlc, e₂]; simp
  · simpa using mem_takeWhile_imp hv

omit [DecidableRel G.adj] in
/-- **A stable partition into classes of size ≤ 1 covering all vertices is a
factorizing permutation.** -/
theorem Stable.isFactorizing {P : OPart V} (h : G.Stable P)
    (hlen : ∀ X ∈ P, X.length ≤ 1) (hcov : ∀ v, v ∈ P.flatten) :
    G.IsFactorizing P.flatten := by
  refine ⟨⟨h.nodup, hcov⟩, fun M hMs => isInterval_of_convex _ M (fun v _ => hcov v) ?_⟩
  intro l₁ l₂ l₃ x y z hσ hx hy hz hzM
  apply h.mfpo M (VSet.single y) hMs (G.isStrong_single y) (single_disjoint hy)
  refine ⟨⟨x, y, hx, rfl, hcov x, hcov y, ?_⟩, ⟨z, y, hzM, rfl, hcov y, hcov z, ?_⟩⟩
  · exact pos_lt_of_mem_after hlen h.nodup hσ (by simp)
  · exact pos_lt_of_mem_after hlen h.nodup (l₁ := l₁ ++ x :: l₂) (by rw [hσ]; simp) hz

end Final

/-! ### The abstract machine and the end-to-end theorem -/

/-- States of `algo1`: a stable partition, or a refinement in progress around a
centre `c` inside the active segment `L ++ [c] :: R`. -/
inductive AState (V : Type u) where
  | stable : OPart V → AState V
  | active : OPart V → V → OPart V → OPart V → OPart V → AState V

/-- All vertices of a state, in order. -/
def AState.flat : AState V → List V
  | .stable P => P.flatten
  | .active Pre c L R Post => (Pre ++ (L ++ [c] :: R) ++ Post).flatten

variable (G) in
/-- Transitions of `algo1`. -/
inductive AlgStep : AState V → AState V → Prop
  /-- new centre `c` in a class `X` of a stable partition -/
  | relaunch (Pre Post : OPart V) (X : List V) (c : V) : c ∈ X →
      AlgStep (.stable (Pre ++ X :: Post))
        (.active Pre c (G.centreSplit X c).1 (G.centreSplit X c).2 Post)
  /-- one pivot step (`Raffiner`) -/
  | pivot (Pre Post : OPart V) (c : V) (L R L' R' : OPart V) :
      G.PivotStep c (L, R) (L', R') →
      AlgStep (.active Pre c L R Post) (.active Pre c L' R' Post)
  /-- refinement is stable: forget the centre -/
  | settle (Pre Post : OPart V) (c : V) (L R : OPart V) :
      NoSplit (G := G) (L ++ [c] :: R) →
      AlgStep (.active Pre c L R Post) (.stable (Pre ++ (L ++ [c] :: R) ++ Post))

variable (G) in
/-- The invariant of `algo1`. -/
def Good : AState V → Prop
  | .stable P => G.Stable P
  | .active Pre c L R Post => G.CentredInv Pre c L R Post

theorem AlgStep.good {s s' : AState V} (hs : G.AlgStep s s') (h : G.Good s) : G.Good s' := by
  cases hs with
  | relaunch Pre Post X c hc => exact Stable.relaunch (G := G) h hc
  | pivot Pre Post c L R L' R' hp => exact CentredInv.step (G := G) h hp
  | settle Pre Post c L R hst => exact CentredInv.settle (G := G) h hst

/-- Steps never lose a vertex. -/
theorem AlgStep.mem_flat {s s' : AState V} (hs : G.AlgStep s s') {v : V}
    (hv : v ∈ s.flat) : v ∈ s'.flat := by
  cases hs with
  | relaunch Pre Post X c hc =>
    simp only [AState.flat] at hv ⊢
    have e : Pre ++ ((G.centreSplit X c).1 ++ [c] :: (G.centreSplit X c).2) ++ Post =
        Pre ++ (((G.centreSplit X c).1 ++ [c] :: (G.centreSplit X c).2) ++ Post) := by simp
    rw [e, List.flatten_append, List.flatten_append, List.mem_append, List.mem_append,
      flatten_centreSplit, mem_centre hc]
    rw [mem_flatten_split] at hv
    rcases hv with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  | pivot Pre Post c L R L' R' hp =>
    simp only [AState.flat] at hv ⊢
    cases hp with
    | left L₁ L₂ R X p _ _ =>
      have e : Pre ++ (L₁ ++ X :: L₂ ++ [c] :: R) ++ Post =
          (Pre ++ L₁) ++ X :: (L₂ ++ [c] :: (R ++ Post)) := by simp
      have e' : ∀ X₁ X₂ : List V, Pre ++ (L₁ ++ X₁ :: X₂ :: L₂ ++ [c] :: R) ++ Post =
          (Pre ++ L₁) ++ X₁ :: X₂ :: (L₂ ++ [c] :: (R ++ Post)) := by simp
      rw [e] at hv; rw [e', mem_flatten_split_half]; exact hv
    | right L R₁ R₂ X p _ _ =>
      have e : Pre ++ (L ++ [c] :: (R₁ ++ X :: R₂)) ++ Post =
          (Pre ++ (L ++ [c] :: R₁)) ++ X :: (R₂ ++ Post) := by simp
      have e' : ∀ X₁ X₂ : List V, Pre ++ (L ++ [c] :: (R₁ ++ X₁ :: X₂ :: R₂)) ++ Post =
          (Pre ++ (L ++ [c] :: R₁)) ++ X₁ :: X₂ :: (R₂ ++ Post) := by simp
      rw [e] at hv; rw [e', mem_flatten_split_half]; exact hv
  | settle Pre Post c L R _ => exact hv

/-- Every state reachable from `[σ]` satisfies the invariant and contains all
vertices. -/
theorem reach_good {σ : List V} (hσ : IsPerm σ) {s : AState V}
    (hr : Star (G.AlgStep) (.stable [σ]) s) : G.Good s ∧ ∀ v, v ∈ s.flat := by
  induction hr with
  | refl => exact ⟨stable_init hσ, fun v => by simpa [AState.flat] using hσ.2 v⟩
  | tail _ hs ih => exact ⟨hs.good ih.1, fun v => hs.mem_flat (ih.2 v)⟩

/-- **Correctness of phase 1.**  Any run of `algo1` from the trivial partition
`[σ]` that stops in a stable partition whose classes have at most one vertex
produces a factorizing permutation. -/
theorem algo1_correct {σ : List V} (hσ : IsPerm σ) {P : OPart V}
    (hr : Star (G.AlgStep) (.stable [σ]) (.stable P)) (hlen : ∀ X ∈ P, X.length ≤ 1) :
    G.IsFactorizing P.flatten := by
  obtain ⟨hgood, hcov⟩ := reach_good hσ hr
  exact Stable.isFactorizing hgood hlen hcov

end Graph

end ModularDecomposition
