import ModularDecomposition.Transfer

/-!
# Progress: phase 1 always reaches a final partition

`modular_decomposition_correct` speaks about runs of the `AlgStep` machine that
end in singleton classes.  Here we show that such a run exists from every
start `[σ]`, which turns it into total correctness
(`modular_decomposition_total`), and in particular proves that every finite
nonempty graph has a modular decomposition tree.

Measure: number of vertices minus number of nonempty classes.

* `refine_run`: while some vertex of the active segment splits one of its
  classes, a pivot step with both halves nonempty adds a class; when none does,
  the machine may settle.
* `progress_stable`: from a stable partition with a class of size ≥ 2, relaunch
  on it (the centre and some other vertex end up in different classes), refine
  until stable, settle: at least one more class.
-/

namespace ModularDecomposition

universe u

open VSet OPart

/-! ### The reflexive–transitive closure -/

theorem Star.head {α : Type u} {r : α → α → Prop} {a b c : α} (h : r a b)
    (hs : Star r b c) : Star r a c := by
  induction hs with
  | refl => exact Star.tail (Star.refl a) h
  | tail _ h' ih => exact Star.tail ih h'

theorem Star.trans {α : Type u} {r : α → α → Prop} {a b c : α} (h₁ : Star r a b)
    (h₂ : Star r b c) : Star r a c := by
  induction h₂ with
  | refl => exact h₁
  | tail _ h' ih => exact Star.tail ih h'

variable {V : Type u} [DecidableEq V]

/-! ### Counting nonempty classes -/

/-- Number of nonempty classes. -/
def cnt (P : OPart V) : Nat := P.countP (fun X => !X.isEmpty)

omit [DecidableEq V] in
theorem cnt_le : ∀ P : OPart V, cnt P ≤ P.flatten.length
  | [] => by simp [cnt]
  | X :: P => by
    have := cnt_le P
    cases X with
    | nil => simp [cnt] at this ⊢; omega
    | cons a X => simp [cnt] at this ⊢; omega

omit [DecidableEq V] in
@[simp] theorem cnt_append (P Q : OPart V) : cnt (P ++ Q) = cnt P + cnt Q := by
  simp [cnt, List.countP_append]

omit [DecidableEq V] in
@[simp] theorem cnt_cons_ne {X : List V} (h : X ≠ []) (P : OPart V) :
    cnt (X :: P) = cnt P + 1 := by
  cases X with
  | nil => exact absurd rfl h
  | cons a X => simp [cnt]

omit [DecidableEq V] in
theorem cnt_cons_le (X : List V) (P : OPart V) : cnt P ≤ cnt (X :: P) := by
  cases X <;> simp [cnt]

namespace Graph

variable {G : Graph V} [DecidableRel G.adj]

omit [DecidableEq V] in
theorem halves_ne {p : V} {t : Bool} {Y : List V} {y y' : V} (hy : y ∈ Y) (hy' : y' ∈ Y)
    (h : G.adj p y) (h' : ¬ G.adj p y') :
    G.half p t Y ≠ [] ∧ G.half p (!t) Y ≠ [] := by
  have m1 : y ∈ G.half p true Y := mem_half.2 ⟨hy, by simp [h]⟩
  have m2 : y' ∈ G.half p false Y := mem_half.2 ⟨hy', by simp [h']⟩
  cases t
  · exact ⟨List.ne_nil_of_mem m2, List.ne_nil_of_mem m1⟩
  · exact ⟨List.ne_nil_of_mem m1, List.ne_nil_of_mem m2⟩

omit [DecidableEq V] in
theorem length_halves (p : V) (t : Bool) (Y : List V) :
    (G.half p t Y).length + (G.half p (!t) Y).length = Y.length := by
  have := (half_perm (G := G) p t Y).length_eq
  simpa using this

/-! ### Refinement reaches a stable state -/

/-- If some vertex splits a class of the active segment, one pivot step adds a
nonempty class (and keeps the number of vertices). -/
theorem exists_split_step {L R : OPart V} {c : V}
    (hsplit : ¬ NoSplit (G := G) (L ++ [c] :: R)) :
    ∃ L' R', G.PivotStep c (L, R) (L', R') ∧
      cnt (L' ++ [c] :: R') = cnt (L ++ [c] :: R) + 1 ∧
      (L' ++ [c] :: R').flatten.length = (L ++ [c] :: R).flatten.length := by
  -- a splitting pivot
  have : ∃ Y ∈ L ++ [c] :: R, ∃ p, p ∈ (L ++ [c] :: R).flatten ∧ p ∉ Y ∧
      ∃ y y', y ∈ Y ∧ y' ∈ Y ∧ G.adj p y ∧ ¬ G.adj p y' := by
    refine Classical.byContradiction fun hno => hsplit ?_
    intro Y hY p hp hpY y y' hy hy'
    constructor
    · intro h; exact Classical.byContradiction fun h' => hno ⟨Y, hY, p, hp, hpY, y, y', hy, hy', h, h'⟩
    · intro h; exact Classical.byContradiction fun h' => hno ⟨Y, hY, p, hp, hpY, y', y, hy', hy, h, h'⟩
  obtain ⟨Y, hY, p, hp, hpY, y, y', hy, hy', hpy, hpy'⟩ := this
  have hYne : Y ≠ [] := List.ne_nil_of_mem hy
  rcases List.mem_append.1 hY with hYL | hYc
  · obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hYL
    have hp' : p ∈ (L₁ ++ Y :: (L₂ ++ [c] :: R)).flatten := by
      have e : L₁ ++ Y :: L₂ ++ [c] :: R = L₁ ++ Y :: (L₂ ++ [c] :: R) := by simp
      rw [← e]; exact hp
    refine ⟨_, _, PivotStep.left L₁ L₂ R Y p hpY hp', ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := halves_ne (t := decide (p ∈ L₁.flatten)) hy hy' hpy hpy'
      have e1 : L₁ ++ G.half p (decide (p ∈ L₁.flatten)) Y ::
          G.half p (!decide (p ∈ L₁.flatten)) Y :: L₂ ++ [c] :: R =
          L₁ ++ (G.half p (decide (p ∈ L₁.flatten)) Y ::
            (G.half p (!decide (p ∈ L₁.flatten)) Y :: (L₂ ++ [c] :: R))) := by simp
      have e2 : L₁ ++ Y :: L₂ ++ [c] :: R = L₁ ++ (Y :: (L₂ ++ [c] :: R)) := by simp
      rw [e1, e2]
      simp only [cnt_append, cnt_cons_ne h1, cnt_cons_ne h2, cnt_cons_ne hYne]
      omega
    · have := length_halves (G := G) p (decide (p ∈ L₁.flatten)) Y
      simp only [List.flatten_append, List.flatten_cons, List.length_append]
      omega
  · rcases List.mem_cons.1 hYc with rfl | hYR
    · simp only [List.mem_singleton] at hy hy'
      subst hy; subst hy'
      exact absurd hpy hpy'
    · obtain ⟨R₁, R₂, rfl⟩ := List.append_of_mem hYR
      have hp' : p ∈ ((L ++ [c] :: R₁) ++ Y :: R₂).flatten := by
        have e : L ++ [c] :: (R₁ ++ Y :: R₂) = (L ++ [c] :: R₁) ++ Y :: R₂ := by simp
        rw [← e]; exact hp
      refine ⟨_, _, PivotStep.right L R₁ R₂ Y p hpY hp', ?_, ?_⟩
      · obtain ⟨h1, h2⟩ := halves_ne (t := decide (p ∈ R₂.flatten)) hy hy' hpy hpy'
        have e1 : L ++ [c] :: (R₁ ++ G.half p (decide (p ∈ R₂.flatten)) Y ::
            G.half p (!decide (p ∈ R₂.flatten)) Y :: R₂) =
            (L ++ [c] :: R₁) ++ (G.half p (decide (p ∈ R₂.flatten)) Y ::
              (G.half p (!decide (p ∈ R₂.flatten)) Y :: R₂)) := by simp
        have e2 : L ++ [c] :: (R₁ ++ Y :: R₂) = (L ++ [c] :: R₁) ++ (Y :: R₂) := by simp
        rw [e1, e2]
        simp only [cnt_append, cnt_cons_ne h1, cnt_cons_ne h2, cnt_cons_ne hYne]
        omega
      · have := length_halves (G := G) p (decide (p ∈ R₂.flatten)) Y
        simp only [List.flatten_append, List.flatten_cons, List.length_append]
        omega

/-- **Refinement terminates**: from any active state satisfying the invariant,
pivot steps reach a state where no vertex splits a class. -/
theorem refine_run {Pre Post : OPart V} {c : V} : ∀ m L R,
    G.CentredInv Pre c L R Post →
    (L ++ [c] :: R).flatten.length - cnt (L ++ [c] :: R) ≤ m →
    ∃ L' R', Star G.AlgStep (.active Pre c L R Post) (.active Pre c L' R' Post) ∧
      G.CentredInv Pre c L' R' Post ∧ NoSplit (G := G) (L' ++ [c] :: R') ∧
      cnt (L ++ [c] :: R) ≤ cnt (L' ++ [c] :: R') ∧
      (L' ++ [c] :: R').flatten.length = (L ++ [c] :: R).flatten.length := by
  intro m
  induction m with
  | zero =>
    intro L R h hm
    by_cases hs : NoSplit (G := G) (L ++ [c] :: R)
    · exact ⟨L, R, Star.refl _, h, hs, Nat.le_refl _, rfl⟩
    · obtain ⟨L', R', hstep, hc, hl⟩ := exists_split_step hs
      have := cnt_le (L' ++ [c] :: R')
      omega
  | succ m ih =>
    intro L R h hm
    by_cases hs : NoSplit (G := G) (L ++ [c] :: R)
    · exact ⟨L, R, Star.refl _, h, hs, Nat.le_refl _, rfl⟩
    · obtain ⟨L', R', hstep, hc, hl⟩ := exists_split_step hs
      have hle := cnt_le (L' ++ [c] :: R')
      obtain ⟨L'', R'', hrun, hinv, hns, hc', hl'⟩ :=
        ih L' R' (h.step hstep) (by omega)
      exact ⟨L'', R'', Star.head (AlgStep.pivot Pre Post c L R L' R' hstep) hrun,
        hinv, hns, by omega, by omega⟩

/-! ### From stable to final -/

/-- **Phase 1 terminates**: from any stable partition, the machine reaches a
stable partition into classes of size at most one. -/
theorem progress_stable : ∀ m (P : OPart V), G.Stable P →
    P.flatten.length - cnt P ≤ m →
    ∃ P', Star G.AlgStep (.stable P) (.stable P') ∧ ∀ X ∈ P', X.length ≤ 1 := by
  intro m
  induction m with
  | zero =>
    intro P hP hm
    by_cases hfin : ∀ X ∈ P, X.length ≤ 1
    · exact ⟨P, Star.refl _, hfin⟩
    · exfalso
      -- a class of size ≥ 2 makes `cnt P < length`
      have : ∃ X ∈ P, 2 ≤ X.length := Classical.byContradiction fun hno =>
        hfin fun X hX => Classical.byContradiction fun h => hno ⟨X, hX, by omega⟩
      obtain ⟨X, hX, hX2⟩ := this
      obtain ⟨Pre, Post, rfl⟩ := List.append_of_mem hX
      have h1 := cnt_le Pre
      have h2 := cnt_le Post
      have hXne : X ≠ [] := by intro e; subst e; simp at hX2
      simp only [cnt_append, cnt_cons_ne hXne, List.flatten_append, List.flatten_cons,
        List.length_append] at hm
      omega
  | succ m ih =>
    intro P hP hm
    by_cases hfin : ∀ X ∈ P, X.length ≤ 1
    · exact ⟨P, Star.refl _, hfin⟩
    · have : ∃ X ∈ P, 2 ≤ X.length := Classical.byContradiction fun hno =>
        hfin fun X hX => Classical.byContradiction fun h => hno ⟨X, hX, by omega⟩
      obtain ⟨X, hX, hX2⟩ := this
      obtain ⟨Pre, Post, rfl⟩ := List.append_of_mem hX
      obtain ⟨c, d, rest, rfl⟩ : ∃ c d rest, X = c :: d :: rest := by
        match X, hX2 with
        | c :: d :: rest, _ => exact ⟨c, d, rest, rfl⟩
      have hc : c ∈ c :: d :: rest := List.mem_cons_self
      have hXnd : (c :: d :: rest).Nodup := by
        have := hP.nodup
        rw [List.flatten_append, List.flatten_cons, List.nodup_append, List.nodup_append] at this
        exact this.2.1.1
      have hdc : d ≠ c := by
        intro e; subst e
        rw [List.nodup_cons] at hXnd
        exact hXnd.1 (List.mem_cons_self)
      -- relaunch
      have hinv := Stable.relaunch hP hc
      have hA0len : ((G.centreSplit (c :: d :: rest) c).1 ++ [c] ::
          (G.centreSplit (c :: d :: rest) c).2).flatten.length = (c :: d :: rest).length := by
        rw [flatten_centreSplit]; exact (centre_perm hXnd hc).length_eq
      have hA0cnt : 2 ≤ cnt ((G.centreSplit (c :: d :: rest) c).1 ++ [c] ::
          (G.centreSplit (c :: d :: rest) c).2) := by
        simp only [centreSplit, List.cons_append, List.nil_append]
        by_cases had : G.adj c d
        · have hne : (c :: d :: rest).filter (fun x => G.adj c x) ≠ [] :=
            List.ne_nil_of_mem ((List.mem_filter (x := d)).2 ⟨by simp, by simp [had]⟩)
          have := cnt_cons_le ((c :: d :: rest).filter (fun x => x ≠ c ∧ ¬ G.adj c x))
            ([c] :: [(c :: d :: rest).filter (fun x => G.adj c x)])
          rw [cnt_cons_ne (List.cons_ne_nil c []), cnt_cons_ne hne] at this
          simp [cnt] at this ⊢; omega
        · have hne : (c :: d :: rest).filter (fun x => x ≠ c ∧ ¬ G.adj c x) ≠ [] :=
            List.ne_nil_of_mem ((List.mem_filter (x := d)).2 ⟨by simp, by simp [hdc, had]⟩)
          rw [cnt_cons_ne hne, cnt_cons_ne (List.cons_ne_nil c [])]
          omega
      obtain ⟨L', R', hrun, hinv', hns, hcnt, hlen⟩ := refine_run (G := G) _ _ _ hinv (Nat.le_refl _)
      have hP'' := hinv'.settle hns
      have hle := cnt_le (Pre ++ (L' ++ [c] :: R') ++ Post)
      have hXne : (c :: d :: rest) ≠ [] := List.cons_ne_nil _ _
      have eL : (Pre ++ (L' ++ [c] :: R') ++ Post).flatten.length = Pre.flatten.length +
          (L' ++ [c] :: R').flatten.length + Post.flatten.length := by
        rw [List.flatten_append, List.flatten_append, List.length_append, List.length_append]
      have eC : cnt (Pre ++ (L' ++ [c] :: R') ++ Post) =
          cnt Pre + cnt (L' ++ [c] :: R') + cnt Post := by
        rw [cnt_append, cnt_append]
      have oL : (Pre ++ (c :: d :: rest) :: Post).flatten.length =
          Pre.flatten.length + (c :: d :: rest).length + Post.flatten.length := by
        rw [List.flatten_append, List.flatten_cons, List.length_append, List.length_append]
        omega
      have oC : cnt (Pre ++ (c :: d :: rest) :: Post) = cnt Pre + 1 + cnt Post := by
        rw [cnt_append, cnt_cons_ne hXne]; omega
      rw [eL, eC] at hle
      rw [oL, oC] at hm
      obtain ⟨P', hrun', hfin'⟩ := ih (Pre ++ (L' ++ [c] :: R') ++ Post) hP'' (by
        rw [eL, eC]; omega)
      refine ⟨P', ?_, hfin'⟩
      exact Star.head (AlgStep.relaunch Pre Post _ c hc)
        (Star.trans hrun (Star.head (AlgStep.settle Pre Post c L' R' hns) hrun'))

/-- From the trivial partition `[σ]` the machine reaches a final partition. -/
theorem algo1_terminates {σ : List V} (hσ : IsPerm σ) :
    ∃ P, Star G.AlgStep (.stable [σ]) (.stable P) ∧ ∀ X ∈ P, X.length ≤ 1 :=
  progress_stable _ [σ] (stable_init hσ) (Nat.le_refl _)

/-- **Total correctness of the modular decomposition algorithm.**  For every
graph with a nonempty list `σ` of all its vertices, phase 1 has a run from `[σ]`
to singleton classes, and for **every** such run, phase 2 applied to the
resulting permutation yields the modular decomposition tree. -/
theorem modular_decomposition_total (G : Graph V) [DecidableRel G.adj] {σ : List V}
    (hσ : IsPerm σ) (hne : σ ≠ []) :
    (∃ P, Star G.AlgStep (.stable [σ]) (.stable P) ∧ ∀ X ∈ P, X.length ≤ 1) ∧
    ∀ P, Star G.AlgStep (.stable [σ]) (.stable P) → (∀ X ∈ P, X.length ≤ 1) →
      G.IsFactorizing P.flatten ∧ ∃ hpos, G.IsMDTree (treeOfPerm (τ := P.flatten) G hpos) :=
  ⟨algo1_terminates hσ, fun _ hr hlen => modular_decomposition_correct G hσ hne hr hlen⟩

/-- Every finite nonempty graph has a modular decomposition tree. -/
theorem exists_isMDTree (G : Graph V) {σ : List V} (hσ : IsPerm σ) (hne : σ ≠ []) :
    ∃ t, G.IsMDTree t := by
  classical
  obtain ⟨P, hr, hlen⟩ := algo1_terminates (G := G) hσ
  obtain ⟨_, hpos, ht⟩ := modular_decomposition_correct G hσ hne hr hlen
  exact ⟨_, ht⟩

end Graph

end ModularDecomposition
