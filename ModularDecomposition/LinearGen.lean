import ModularDecomposition.Generator

/-!
# Pass 2D, part 1: linear-time computation of the generator (`dm.c`, "algo 9")

`dm.c` computes `R2` and `L2` in one left-to-right (resp. right-to-left) sweep
with a stack:

```c
for (v = 0; v <= n-1; v++)
  if (ps[v] != -1) { R2[v] = v; while (pile[top] > ps[v]) R2[pile[top--]] = v; }
  else pile[++top] = v;
while (top >= 0) R2[pile[top--]] = n-1;
```

Here the same procedures are written as pure functions (`r2Stack`, `l2Stack`;
the stack is a list, the output array is a function) and proved equal to the
specification `R2`/`L2` of `Generator.lean`.

Note on the C code: the loops read `ps[n-1]` (never written) and `ds[-1]`
(out of bounds). The values read do not change the result, but the reads are
undefined behaviour in C; a reimplementation should run the sweep over the
pairs `0 … n-2` only, as done here.
-/

namespace ModularDecomposition

namespace Graph

variable {n : Nat} (G : Graph (Fin n)) [DecidableRel G.adj]

/-- `ps[v]` of `dm.c`: first cutter of the pair `(v, v+1)`. -/
def ps (v : Nat) : Option Nat := if hv : v + 1 < n then G.fc v hv else none

/-- `ds[v]` of `dm.c`: last cutter of the pair `(v, v+1)`. -/
def ds (v : Nat) : Option Nat := if hv : v + 1 < n then G.lc v hv else none

variable {G}

/-! ### Facts about the specification -/

theorem fc_lt {k : Nat} {hk : k + 1 < n} {p : Nat} (h : G.fc k hk = some p) : p < k := by
  have := List.mem_of_find?_eq_some h
  simpa using this

theorem lc_gt {k : Nat} {hk : k + 1 < n} {p : Nat} (h : G.lc k hk = some p) : k + 1 < p := by
  have := List.mem_of_find?_eq_some h
  simp only [List.mem_filter, List.mem_reverse, List.mem_range, decide_eq_true_eq] at this
  exact this.2

theorem okL_iff {i k : Nat} (hk : k + 1 < n) :
    G.okL i k = true ↔ ∀ p, G.ps k = some p → i ≤ p := by
  simp [okL, ps, hk, Option.all_eq_true]

theorem okR_iff {j k : Nat} (hk : k + 1 < n) :
    G.okR j k = true ↔ ∀ p, G.ds k = some p → p ≤ j := by
  simp [okR, ds, hk, Option.all_eq_true]

theorem okL_last {i k : Nat} (hk : n ≤ k + 1) : G.okL i k = false := by
  simp [okL, show ¬ (k + 1 < n) by omega]

theorem okR_last {j k : Nat} (hk : n ≤ k + 1) : G.okR j k = false := by
  simp [okR, show ¬ (k + 1 < n) by omega]

theorem R2_go_lt (i : Nat) : ∀ f k, k < n → k + f ≤ n → R2.go G i k f < n := by
  intro f
  induction f with
  | zero => intro k hk _; simpa [R2.go] using hk
  | succ f ih =>
    intro k hk hf
    simp only [R2.go]
    split
    · rename_i hok
      have : k + 1 < n := by
        refine Classical.byContradiction fun h => ?_
        rw [okL_last (by omega)] at hok; exact absurd hok (by simp)
      exact ih (k + 1) this (by omega)
    · exact hk

theorem R2_lt {i : Nat} (hi : i < n) : G.R2 i < n := R2_go_lt i (n - i) i hi (by omega)

theorem R2_eq {i v : Nat} (hiv : i ≤ v) (hv : v < n)
    (hall : ∀ m, i ≤ m → m < v → G.okL i m = true) (hnot : G.okL i v = false) :
    G.R2 i = v := by
  have h1 := (le_R2_iff hiv hv).2 hall
  refine Nat.le_antisymm ?_ h1
  refine Classical.byContradiction fun h => ?_
  have hlt := R2_lt (G := G) (by omega : i < n)
  have := (le_R2_iff (G := G) (j := v + 1) (by omega) (by omega)).1 (by omega) v hiv (by omega)
  rw [hnot] at this; exact absurd this (by simp)

theorem L2_eq {j v : Nat} (hvj : v ≤ j) (hj : j < n)
    (hall : ∀ m, v ≤ m → m < j → G.okR j m = true) (hnot : v = 0 ∨ G.okR j (v - 1) = false) :
    G.L2 j = v := by
  have h1 := (L2_le_iff hvj hj).2 hall
  refine Nat.le_antisymm h1 ?_
  refine Classical.byContradiction fun h => ?_
  rcases hnot with h0 | hnot
  · omega
  · have := (L2_le_iff (G := G) (i := v - 1) (by omega) hj).1 (by omega) (v - 1) (Nat.le_refl _)
      (by omega)
    rw [hnot] at this; exact absurd this (by simp)

/-! ### Lists sorted along a monotone predicate -/

theorem mem_dropWhile_iff {α : Type} {R : α → α → Prop} {P : α → Bool}
    (hmono : ∀ a b, R a b → P a = false → P b = false) :
    ∀ {l : List α}, l.Pairwise R → ∀ x, (x ∈ l.dropWhile P ↔ x ∈ l ∧ P x = false)
  | [], _, x => by simp
  | a :: l, hl, x => by
    rw [List.pairwise_cons] at hl
    by_cases ha : P a = true
    · rw [List.dropWhile_cons_of_pos ha, mem_dropWhile_iff hmono hl.2 x, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · rw [ha] at h2; exact absurd h2 (by simp)
        · exact ⟨h1, h2⟩
    · have ha' : P a = false := by simpa using ha
      rw [List.dropWhile_cons_of_neg (by simpa using ha)]
      constructor
      · intro h
        refine ⟨h, ?_⟩
        rcases List.mem_cons.1 h with rfl | h
        · exact ha'
        · exact hmono a x (hl.1 x h) ha'
      · exact fun h => h.1

theorem mem_takeWhile_iff {α : Type} {R : α → α → Prop} {P : α → Bool}
    (hmono : ∀ a b, R a b → P a = false → P b = false) :
    ∀ {l : List α}, l.Pairwise R → ∀ x, (x ∈ l.takeWhile P ↔ x ∈ l ∧ P x = true)
  | [], _, x => by simp
  | a :: l, hl, x => by
    rw [List.pairwise_cons] at hl
    by_cases ha : P a = true
    · rw [List.takeWhile_cons_of_pos ha, List.mem_cons, mem_takeWhile_iff hmono hl.2 x,
        List.mem_cons]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
    · have ha' : P a = false := by simpa using ha
      rw [List.takeWhile_cons_of_neg (by simpa using ha)]
      simp only [List.not_mem_nil, false_iff, not_and]
      intro hx hPx
      rcases List.mem_cons.1 hx with rfl | h
      · rw [ha'] at hPx; exact absurd hPx (by simp)
      · rw [hmono a x (hl.1 x h) ha'] at hPx; exact absurd hPx (by simp)

/-! ### The stack sweep for `R2` -/

variable (G)

/-- One step of the left-to-right sweep (pair `(v, v+1)`). -/
def r2Step (st : List Nat × (Nat → Nat)) (v : Nat) : List Nat × (Nat → Nat) :=
  match G.ps v with
  | some p => (st.1.dropWhile (fun i => decide (p < i)),
      fun i => if i = v ∨ i ∈ st.1.takeWhile (fun i => decide (p < i)) then v else st.2 i)
  | none => (v :: st.1, st.2)

/-- State after the pairs `0 … v-1`. -/
def r2Loop : Nat → List Nat × (Nat → Nat)
  | 0 => ([], fun _ => 0)
  | v + 1 => G.r2Step (r2Loop v) v

/-- `R2` computed by the stack sweep. -/
def r2Stack (i : Nat) : Nat :=
  let st := G.r2Loop (n - 1)
  if i ∈ st.1 ∨ i = n - 1 then n - 1 else st.2 i

variable {G}

/-- Invariant of the sweep after the pairs `0 … v-1`. -/
structure R2Inv (v : Nat) (st : List Nat × (Nat → Nat)) : Prop where
  sorted : st.1.Pairwise (· > ·)
  lt : ∀ i ∈ st.1, i < v
  mem : ∀ i < v, (i ∈ st.1 ↔ ∀ m, i ≤ m → m < v → G.okL i m = true)
  out : ∀ i < v, i ∉ st.1 → st.2 i = G.R2 i

theorem r2Inv_step {v : Nat} (hv : v + 1 < n) {st : List Nat × (Nat → Nat)}
    (h : R2Inv (G := G) v st) : R2Inv (G := G) (v + 1) (G.r2Step st v) := by
  obtain ⟨hs, hlt, hmem, hout⟩ := h
  have hmono : ∀ (p : Nat) (a b : Nat), a > b → decide (p < a) = false → decide (p < b) = false := by
    intro p a b hab h; simp at h ⊢; omega
  unfold r2Step
  cases hp : G.ps v with
  | some p =>
    have hpv : p < v := by
      simp only [ps, hv, dite_true] at hp; exact fc_lt hp
    have hokv : ∀ i, G.okL i v = true ↔ i ≤ p := by
      intro i; rw [okL_iff hv]
      constructor
      · intro h; exact h p hp
      · intro h q hq; rw [hp] at hq; cases hq; exact h
    have hD := mem_dropWhile_iff (hmono p) hs
    have hT := mem_takeWhile_iff (hmono p) hs
    simp only [decide_eq_false_iff_not, Nat.not_lt, decide_eq_true_eq] at hD hT
    refine ⟨hs.sublist (List.dropWhile_sublist _), ?_, ?_, ?_⟩
    · intro i hi; have := hlt i ((hD i).1 hi).1; omega
    · intro i hi
      rw [hD i]
      by_cases hiv : i = v
      · subst hiv
        constructor
        · rintro ⟨h, _⟩; have := hlt i h; omega
        · intro h; have := (hokv i).1 (h i (Nat.le_refl _) (by omega)); omega
      · have hiv' : i < v := by omega
        rw [hmem i hiv']
        constructor
        · rintro ⟨h1, h2⟩ m hm1 hm2
          by_cases hmv : m = v
          · subst hmv; exact (hokv i).2 h2
          · exact h1 m hm1 (by omega)
        · intro h
          exact ⟨fun m hm1 hm2 => h m hm1 (by omega), (hokv i).1 (h v (Nat.le_of_lt hiv') (by omega))⟩
    · intro i hi hni
      simp only
      by_cases hiv : i = v
      · subst hiv
        simp only [true_or, ite_true]
        exact (R2_eq (Nat.le_refl _) (by omega) (fun m h1 h2 => absurd h2 (by omega))
          (Bool.eq_false_iff.mpr fun h => absurd ((hokv i).1 h) (by omega))).symm
      · have hiv' : i < v := by omega
        by_cases hiT : i ∈ st.1.takeWhile (fun i => decide (p < i))
        · simp only [hiT, or_true, ite_true]
          obtain ⟨hiS, hpi⟩ := (hT i).1 hiT
          refine (R2_eq (Nat.le_of_lt hiv') (by omega) ((hmem i hiv').1 hiS) ?_).symm
          exact Bool.eq_false_iff.mpr fun h => absurd ((hokv i).1 h) (by omega)
        · simp only [hiv, hiT, or_false, ite_false]
          apply hout i hiv'
          intro hiS
          by_cases hpi : p < i
          · exact hiT ((hT i).2 ⟨hiS, hpi⟩)
          · exact hni ((hD i).2 ⟨hiS, by omega⟩)
  | none =>
    have hokv : ∀ i, G.okL i v = true := by
      intro i; rw [okL_iff hv]; intro q hq; rw [hp] at hq; cases hq
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact List.Pairwise.cons (fun a ha => hlt a ha) hs
    · intro i hi
      rcases List.mem_cons.1 hi with rfl | hi
      · omega
      · have := hlt i hi; omega
    · intro i hi
      by_cases hiv : i = v
      · subst hiv
        simp only [List.mem_cons, true_or, true_iff]
        intro m hm1 hm2
        have : m = i := by omega
        subst this; exact hokv m
      · have hiv' : i < v := by omega
        simp only [List.mem_cons, hiv, false_or]
        rw [hmem i hiv']
        constructor
        · intro h m hm1 hm2
          by_cases hmv : m = v
          · subst hmv; exact hokv i
          · exact h m hm1 (by omega)
        · intro h m hm1 hm2; exact h m hm1 (by omega)
    · intro i hi hni
      simp only [List.mem_cons, not_or] at hni
      exact hout i (by omega) hni.2

theorem r2Inv_loop : ∀ v, v ≤ n - 1 → R2Inv (G := G) v (G.r2Loop v)
  | 0, _ => ⟨List.Pairwise.nil, fun _ h => by simp [r2Loop] at h, fun i h => by omega,
      fun i h => by omega⟩
  | v + 1, hv => r2Inv_step (by omega) (r2Inv_loop v (by omega))

/-- **The stack sweep computes `R2`.** -/
theorem r2Stack_eq {i : Nat} (hi : i < n) : G.r2Stack i = G.R2 i := by
  have hinv := r2Inv_loop (G := G) (n - 1) (Nat.le_refl _)
  unfold r2Stack
  simp only
  by_cases hlast : i = n - 1
  · simp only [hlast, or_true, ite_true]
    exact (R2_eq (Nat.le_refl _) (by omega) (fun m h1 h2 => absurd h2 (by omega))
      (okL_last (by omega))).symm
  · have hi' : i < n - 1 := by omega
    by_cases hS : i ∈ (G.r2Loop (n - 1)).1
    · simp only [hS, true_or, ite_true]
      exact (R2_eq (by omega) (by omega) ((hinv.mem i hi').1 hS) (okL_last (by omega))).symm
    · simp only [hS, hlast, or_self, ite_false]
      exact hinv.out i hi' hS

/-! ### The stack sweep for `L2` -/

variable (G)

/-- One step of the right-to-left sweep (pair `(m, m+1)`). -/
def l2Step (st : List Nat × (Nat → Nat)) (m : Nat) : List Nat × (Nat → Nat) :=
  match G.ds m with
  | some d => (st.1.dropWhile (fun j => decide (j < d)),
      fun j => if j = m + 1 ∨ j ∈ st.1.takeWhile (fun j => decide (j < d)) then m + 1 else st.2 j)
  | none => ((m + 1) :: st.1, st.2)

/-- State after the pairs `n-2, n-3, …, n-1-t`. -/
def l2Loop : Nat → List Nat × (Nat → Nat)
  | 0 => ([], fun _ => 0)
  | t + 1 => G.l2Step (l2Loop t) (n - 2 - t)

/-- `L2` computed by the stack sweep. -/
def l2Stack (j : Nat) : Nat :=
  let st := G.l2Loop (n - 1)
  if j ∈ st.1 ∨ j = 0 then 0 else st.2 j

variable {G}

/-- Invariant of the sweep once the pairs `w, …, n-2` are processed. -/
structure L2Inv (w : Nat) (st : List Nat × (Nat → Nat)) : Prop where
  sorted : st.1.Pairwise (· < ·)
  gt : ∀ j ∈ st.1, w < j ∧ j < n
  mem : ∀ j, w < j → j < n → (j ∈ st.1 ↔ ∀ m, w ≤ m → m < j → G.okR j m = true)
  out : ∀ j, w < j → j < n → j ∉ st.1 → st.2 j = G.L2 j

theorem l2Inv_step {m : Nat} (hm : m + 1 < n) {st : List Nat × (Nat → Nat)}
    (h : L2Inv (G := G) (m + 1) st) : L2Inv (G := G) m (G.l2Step st m) := by
  obtain ⟨hs, hgt, hmem, hout⟩ := h
  have hmono : ∀ (d : Nat) (a b : Nat), a < b → decide (a < d) = false → decide (b < d) = false := by
    intro d a b hab h; simp at h ⊢; omega
  unfold l2Step
  cases hd : G.ds m with
  | some d =>
    have hdm : m + 1 < d := by
      simp only [ds, hm, dite_true] at hd; exact lc_gt hd
    have hokm : ∀ j, G.okR j m = true ↔ d ≤ j := by
      intro j; rw [okR_iff hm]
      constructor
      · intro h; exact h d hd
      · intro h q hq; rw [hd] at hq; cases hq; exact h
    have hD := mem_dropWhile_iff (hmono d) hs
    have hT := mem_takeWhile_iff (hmono d) hs
    simp only [decide_eq_false_iff_not, Nat.not_lt, decide_eq_true_eq] at hD hT
    refine ⟨hs.sublist (List.dropWhile_sublist _), ?_, ?_, ?_⟩
    · intro j hj; have := hgt j ((hD j).1 hj).1; omega
    · intro j hj1 hj2
      rw [hD j]
      by_cases hjm : j = m + 1
      · subst hjm
        constructor
        · rintro ⟨h, _⟩; have := hgt _ h; omega
        · intro h; have := (hokm _).1 (h m (Nat.le_refl _) (by omega)); omega
      · have hjm' : m + 1 < j := by omega
        rw [hmem j hjm' hj2]
        constructor
        · rintro ⟨h1, h2⟩ k hk1 hk2
          by_cases hkm : k = m
          · subst hkm; exact (hokm j).2 h2
          · exact h1 k (by omega) hk2
        · intro h
          exact ⟨fun k hk1 hk2 => h k (by omega) hk2, (hokm j).1 (h m (Nat.le_refl _) (by omega))⟩
    · intro j hj1 hj2 hnj
      simp only
      by_cases hjm : j = m + 1
      · subst hjm
        simp only [true_or, ite_true]
        refine (L2_eq (Nat.le_refl _) hj2 (fun k h1 h2 => absurd h2 (by omega)) (Or.inr ?_)).symm
        exact Bool.eq_false_iff.mpr fun h => absurd ((hokm (m + 1)).1 (by simpa using h)) (by omega)
      · have hjm' : m + 1 < j := by omega
        by_cases hjT : j ∈ st.1.takeWhile (fun j => decide (j < d))
        · simp only [hjT, or_true, ite_true]
          obtain ⟨hjS, hjd⟩ := (hT j).1 hjT
          refine (L2_eq (by omega) hj2 ((hmem j hjm' hj2).1 hjS) (Or.inr ?_)).symm
          exact Bool.eq_false_iff.mpr fun h => absurd ((hokm j).1 (by simpa using h)) (by omega)
        · simp only [hjm, hjT, or_false, ite_false]
          apply hout j hjm' hj2
          intro hjS
          by_cases hjd : j < d
          · exact hjT ((hT j).2 ⟨hjS, hjd⟩)
          · exact hnj ((hD j).2 ⟨hjS, by omega⟩)
  | none =>
    have hokm : ∀ j, G.okR j m = true := by
      intro j; rw [okR_iff hm]; intro q hq; rw [hd] at hq; cases hq
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact List.Pairwise.cons (fun a ha => (hgt a ha).1) hs
    · intro j hj
      rcases List.mem_cons.1 hj with rfl | hj
      · omega
      · have := hgt j hj; omega
    · intro j hj1 hj2
      by_cases hjm : j = m + 1
      · subst hjm
        simp only [List.mem_cons, true_or, true_iff]
        intro k hk1 hk2
        have : k = m := by omega
        subst this; exact hokm _
      · have hjm' : m + 1 < j := by omega
        simp only [List.mem_cons, hjm, false_or]
        rw [hmem j hjm' hj2]
        constructor
        · intro h k hk1 hk2
          by_cases hkm : k = m
          · subst hkm; exact hokm j
          · exact h k (by omega) hk2
        · intro h k hk1 hk2; exact h k (by omega) hk2
    · intro j hj1 hj2 hnj
      simp only [List.mem_cons, not_or] at hnj
      exact hout j (by omega) hj2 hnj.2

theorem l2Inv_loop : ∀ t, t ≤ n - 1 → L2Inv (G := G) (n - 1 - t) (G.l2Loop t)
  | 0, _ => ⟨List.Pairwise.nil, fun _ h => by simp [l2Loop] at h, fun j h1 h2 => by omega,
      fun j h1 h2 => by omega⟩
  | t + 1, ht => by
    have := l2Inv_step (G := G) (m := n - 2 - t) (by omega)
      (by
        have h := l2Inv_loop t (by omega)
        rw [show n - 2 - t + 1 = n - 1 - t by omega]; exact h)
    rw [show n - 1 - (t + 1) = n - 2 - t by omega]
    exact this

/-- **The stack sweep computes `L2`.** -/
theorem l2Stack_eq {j : Nat} (hj : j < n) : G.l2Stack j = G.L2 j := by
  have hinv := l2Inv_loop (G := G) (n - 1) (Nat.le_refl _)
  rw [show n - 1 - (n - 1) = 0 by omega] at hinv
  unfold l2Stack
  simp only
  by_cases h0 : j = 0
  · simp only [h0, or_true, ite_true]
    exact (L2_eq (Nat.le_refl _) (by omega) (fun m h1 h2 => absurd h2 (by omega))
      (Or.inl rfl)).symm
  · have hj' : 0 < j := by omega
    by_cases hS : j ∈ (G.l2Loop (n - 1)).1
    · simp only [hS, true_or, ite_true]
      exact (L2_eq (Nat.zero_le _) hj ((hinv.mem j hj' hj).1 hS) (Or.inl rfl)).symm
    · simp only [hS, h0, or_self, ite_false]
      exact hinv.out j hj' hj hS

end Graph

end ModularDecomposition
