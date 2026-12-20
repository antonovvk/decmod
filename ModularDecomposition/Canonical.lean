import ModularDecomposition.LinearGen
import ModularDecomposition.Algo1

/-!
# Pass 2D, part 2: the canonical generator (`dm.c`, "Algo 3" and "Algo 5")

From the generator `R2`/`L2` (module test `L2[j] ≤ i ∧ j ≤ R2[i]`), `dm.c`
computes the **canonical generator**: `R[i]` is the largest `j` such that `[i, j]`
is a module (and symmetrically `L[j]`).

* Algo 3 (`supR`): with a stack, `SupR[k]` = the largest `i < k` with `R2[i] ≥ k`.
* Algo 5 (`canonR`): `R[k] := k` (`R[0] := n-1`); for `k = n-1 … 1`, if
  `[SupR[k], R[k]]` is a module, `R[SupR[k]] := max(R[k], R[SupR[k]])`.

Main theorems: `supR_spec` and `canonR_spec` (`R[i]` is the largest end of a
module interval starting at `i`).

Key fact behind Algo 5 (`exists_sup_witness`): if `[k, j]` is a module with `j > k`,
let `k₁` be the smallest `k₁ > k` with `[k₁, j]` a module; then `SupR[k₁] = k`.
-/

namespace ModularDecomposition

open VSet

namespace Graph

variable {n : Nat} {G : Graph (Fin n)} [DecidableRel G.adj]

/-! ### The module test on intervals -/

variable (G) in
/-- `[i, j]` passes the generator test. -/
def inF (i j : Nat) : Prop := G.L2 j ≤ i ∧ j ≤ G.R2 i

instance (i j : Nat) : Decidable (G.inF i j) := by unfold inF; infer_instance

theorem inF_iff {i j : Nat} (hij : i ≤ j) (hjn : j < n) :
    G.inF i j ↔ G.IsModule (rng (n := n) i j) := (isModule_rng_iff_gen hij hjn).symm

theorem R2_ge {i : Nat} (hi : i < n) : i ≤ G.R2 i :=
  (le_R2_iff (Nat.le_refl _) hi).2 fun m h1 h2 => absurd h2 (by omega)

theorem L2_le {j : Nat} (hj : j < n) : G.L2 j ≤ j :=
  (L2_le_iff (Nat.le_refl _) hj).2 fun m h1 h2 => absurd h2 (by omega)

theorem okL_mono {i i' m : Nat} (h : G.okL i m = true) (hi : i' ≤ i) : G.okL i' m = true := by
  by_cases hm : m + 1 < n
  · rw [okL_iff hm] at h ⊢
    intro p hp; have := h p hp; omega
  · rw [okL_last (by omega)] at h; exact absurd h (by simp)

theorem R2_zero (hn : 0 < n) : n - 1 ≤ G.R2 0 :=
  (le_R2_iff (Nat.zero_le _) (by omega)).2 fun m _ hm => (okL_iff (by omega)).2 fun p _ => Nat.zero_le _

theorem inF_self {i : Nat} (hi : i < n) : G.inF i i :=
  ⟨L2_le hi, R2_ge hi⟩

theorem inF_full (hn : 0 < n) : G.inF 0 (n - 1) :=
  (inF_iff (Nat.zero_le _) (by omega)).2 (G.isModule_univ.congr fun v => by
    simp only [VSet.univ, rng, true_iff]; omega)

/-- Union of two overlapping module intervals. -/
theorem inF_union {a b c d : Nat} (hab : G.inF a b) (hcd : G.inF c d) (hac : a < c) (hcb : c ≤ b)
    (hbd : b < d) (hdn : d < n) : G.inF a d := by
  have hM := (inF_iff (by omega) (by omega)).1 hab
  have hN := (inF_iff (by omega) (by omega)).1 hcd
  have hU := hM.union_of_meet hN (w := ⟨c, by omega⟩) ⟨by simp; omega, by simp; omega⟩
    ⟨by simp, by simp; omega⟩
  refine (inF_iff (by omega) hdn).2 (hU.congr fun v => ?_)
  simp only [VSet.union, rng]; omega

/-! ### Algo 3 -/

variable (G) in
/-- One step of Algo 3 at index `i`. -/
def supStep (st : List Nat × (Nat → Nat)) (i : Nat) : List Nat × (Nat → Nat) :=
  let S := st.1.dropWhile (fun t => decide (G.R2 t < i))
  (i :: S, fun x => if x = i then S.headD 0 else st.2 x)

variable (G) in
/-- State after indices `1 … k`. -/
def supLoop : Nat → List Nat × (Nat → Nat)
  | 0 => ([0], fun _ => 0)
  | k + 1 => G.supStep (supLoop k) (k + 1)

variable (G) in
/-- `SupR` computed by Algo 3. -/
def supR (i : Nat) : Nat := (G.supLoop (n - 1)).2 i

variable (G) in
/-- Specification of `SupR[i]`: the largest `s < i` with `R2[s] ≥ i`. -/
def SupOK (i s : Nat) : Prop := s < i ∧ i ≤ G.R2 s ∧ ∀ i', s < i' → i' < i → G.R2 i' < i

theorem SupOK.unique {i s s' : Nat} (h : G.SupOK i s) (h' : G.SupOK i s') : s = s' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  rcases Nat.lt_trichotomy s s' with hl | he | hl
  · have := h3 s' hl h1'; omega
  · exact he
  · have := h3' s hl h1; omega

structure SupInv (k : Nat) (st : List Nat × (Nat → Nat)) : Prop where
  sorted : st.1.Pairwise (· > ·)
  le : ∀ x ∈ st.1, x ≤ k
  zero : 0 ∈ st.1
  popped : ∀ x ≤ k, x ∉ st.1 → G.R2 x < k + 1
  out : ∀ x, 1 ≤ x → x ≤ k → G.SupOK x (st.2 x)

theorem supInv_step {k : Nat} (hk : k + 1 < n) {st : List Nat × (Nat → Nat)}
    (h : SupInv (G := G) k st) : SupInv (G := G) (k + 1) (G.supStep st (k + 1)) := by
  obtain ⟨hs, hle, hz, hpop, hout⟩ := h
  have hsplit := List.takeWhile_append_dropWhile (p := fun t => decide (G.R2 t < k + 1))
    (l := st.1)
  have hR0 : k + 1 ≤ G.R2 0 := by have := R2_zero (G := G) (by omega); omega
  -- `0` survives the popping
  have h0D : 0 ∈ st.1.dropWhile (fun t => decide (G.R2 t < k + 1)) := by
    have h0 : 0 ∈ st.1 := hz
    rw [← hsplit, List.mem_append] at h0
    rcases h0 with h | h
    · have := mem_takeWhile_imp h; simp at this; omega
    · exact h
  have hne : st.1.dropWhile (fun t => decide (G.R2 t < k + 1)) ≠ [] := List.ne_nil_of_mem h0D
  have hhead := List.head_dropWhile_not (fun t => decide (G.R2 t < k + 1)) hne
  have hpw : (st.1.takeWhile (fun t => decide (G.R2 t < k + 1)) ++
      st.1.dropWhile (fun t => decide (G.R2 t < k + 1))).Pairwise (· > ·) := by rw [hsplit]; exact hs
  rw [List.pairwise_append] at hpw
  obtain ⟨_, hDs, hTD⟩ := hpw
  -- the head is the largest surviving element
  have hheadMax : ∀ x ∈ st.1.dropWhile (fun t => decide (G.R2 t < k + 1)),
      x ≤ (st.1.dropWhile (fun t => decide (G.R2 t < k + 1))).head hne := by
    generalize hD : st.1.dropWhile (fun t => decide (G.R2 t < k + 1)) = D at hDs hne ⊢
    cases D with
    | nil => exact absurd rfl hne
    | cons a D =>
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Nat.le_refl _
      · rw [List.pairwise_cons] at hDs; have := hDs.1 x hx; simp; omega
  have memSub : ∀ x ∈ st.1.dropWhile (fun t => decide (G.R2 t < k + 1)), x ∈ st.1 :=
    fun x hx => (List.dropWhile_sublist _).subset hx
  unfold supStep
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine List.Pairwise.cons (fun a ha => ?_) hDs
    have := hle a (memSub a ha); omega
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_refl _
    · have := hle x (memSub x hx); omega
  · exact List.mem_cons_of_mem _ h0D
  · intro x hx hnx
    simp only [List.mem_cons, not_or] at hnx
    by_cases hxS : x ∈ st.1
    · rw [← hsplit, List.mem_append] at hxS
      rcases hxS with h | h
      · have := mem_takeWhile_imp h; simp at this; omega
      · exact absurd h hnx.2
    · have := hpop x (by omega) hxS; omega
  · intro x hx1 hx2
    by_cases hxk : x = k + 1
    · subst hxk
      simp only [ite_true]
      have hhd : (st.1.dropWhile (fun t => decide (G.R2 t < k + 1))).headD 0 =
          (st.1.dropWhile (fun t => decide (G.R2 t < k + 1))).head hne := by
        generalize hD : st.1.dropWhile (fun t => decide (G.R2 t < k + 1)) = D at hne ⊢
        cases D with
        | nil => exact absurd rfl hne
        | cons a D => rfl
      rw [hhd]
      have hmem := List.head_mem hne
      refine ⟨?_, ?_, ?_⟩
      · have := hle _ (memSub _ hmem); omega
      · simpa using hhead
      · intro i' hi'1 hi'2
        by_cases hi'S : i' ∈ st.1
        · rw [← hsplit, List.mem_append] at hi'S
          rcases hi'S with h | h
          · have := mem_takeWhile_imp h; simpa using this
          · have := hheadMax i' h; omega
        · have := hpop i' (by omega) hi'S; omega
    · simp only [hxk, ite_false]
      exact hout x hx1 (by omega)

theorem supInv_loop : ∀ k, k < n → SupInv (G := G) k (G.supLoop k)
  | 0, _ => ⟨List.pairwise_singleton _ _, fun x hx => by simp [supLoop] at hx; omega,
      by simp [supLoop], fun x hx _ => by
        have : x = 0 := by omega
        subst this; simp [supLoop] at *, fun x h1 h2 => by omega⟩
  | k + 1, hk => supInv_step hk (supInv_loop k (by omega))

/-- **Algo 3 computes `SupR`.** -/
theorem supR_spec {i : Nat} (hi1 : 1 ≤ i) (hin : i < n) : G.SupOK i (G.supR i) :=
  (supInv_loop (G := G) (n - 1) (by omega)).out i hi1 (by omega)

/-! ### Algo 5 -/

variable (G) in
/-- One step of Algo 5 at `k`. -/
def r5Step (sup : Nat → Nat) (R : Nat → Nat) (k : Nat) : Nat → Nat :=
  if G.inF (sup k) (R k) then fun x => if x = sup k then max (R k) (R x) else R x else R

variable (G) in
/-- State after `k = n-1, …, n-t`. -/
def r5Loop (sup : Nat → Nat) : Nat → Nat → Nat
  | 0 => fun i => if i = 0 then n - 1 else i
  | t + 1 => G.r5Step sup (r5Loop sup t) (n - 1 - t)

variable (G) in
/-- `R` computed by Algo 5. -/
def canonR (sup : Nat → Nat) : Nat → Nat := G.r5Loop sup (n - 1)

variable (G) in
/-- `r` is the largest end of a module interval starting at `i`. -/
def CanonR (i r : Nat) : Prop := i ≤ r ∧ r < n ∧ G.inF i r ∧ ∀ j, j < n → G.inF i j → j ≤ r

/-- A smallest element above `k` satisfying `P`. -/
theorem exists_min_above (P : Nat → Prop) {k j : Nat} (hkj : k < j) (hP : P j) :
    ∃ k₁, k < k₁ ∧ k₁ ≤ j ∧ P k₁ ∧ ∀ i', k < i' → i' < k₁ → ¬ P i' := by
  have : ∀ B, ∀ j, j - k ≤ B → k < j → P j →
      ∃ k₁, k < k₁ ∧ k₁ ≤ j ∧ P k₁ ∧ ∀ i', k < i' → i' < k₁ → ¬ P i' := by
    intro B
    induction B with
    | zero => intro j hj hkj; omega
    | succ B ih =>
      intro j hj hkj hP
      by_cases h : ∃ i', k < i' ∧ i' < j ∧ P i'
      · obtain ⟨i', h1, h2, h3⟩ := h
        obtain ⟨k₁, a, b, c, d⟩ := ih i' (by omega) h1 h3
        exact ⟨k₁, a, by omega, c, d⟩
      · exact ⟨j, hkj, Nat.le_refl _, hP, fun i' h1 h2 h3 => h ⟨i', h1, h2, h3⟩⟩
  exact this _ j (Nat.le_refl _) hkj hP

/-- **The witness for Algo 5.** -/
theorem exists_sup_witness {k j : Nat} (hkj : k < j) (hjn : j < n) (hF : G.inF k j) :
    ∃ k₁, k < k₁ ∧ k₁ ≤ j ∧ G.inF k₁ j ∧ G.SupOK k₁ k := by
  obtain ⟨k₁, h1, h2, h3, h4⟩ := exists_min_above (fun x => G.inF x j) hkj (inF_self hjn)
  refine ⟨k₁, h1, h2, h3, h1, by have := hF.2; omega, fun i' hi'1 hi'2 => ?_⟩
  refine Classical.byContradiction fun hge => h4 i' hi'1 hi'2 ⟨by have := hF.1; omega, ?_⟩
  refine (le_R2_iff (by omega) hjn).2 fun m hm1 hm2 => ?_
  by_cases hmk : m < k₁
  · exact (le_R2_iff (G := G) (i := i') (j := k₁) (by omega) (by omega)).1 (by omega) m hm1 hmk
  · exact okL_mono ((le_R2_iff (G := G) (i := k₁) (j := j) (by omega) hjn).1 h3.2 m (by omega) hm2)
      (by omega)

structure R5Inv (sup : Nat → Nat) (K : Nat) (Rs : Nat → Nat) : Prop where
  bounds : ∀ i < n, i ≤ Rs i ∧ Rs i < n
  sound : ∀ i < n, G.inF i (Rs i)
  zero : 0 < n → Rs 0 = n - 1
  canon : ∀ i, K < i → i < n → G.CanonR i (Rs i)
  reach : ∀ i < n, ∀ k', K < k' → k' < n → sup k' = i → G.inF i (Rs k') → Rs k' ≤ Rs i

theorem r5Inv_step {sup : Nat → Nat} (hsup : ∀ k, 1 ≤ k → k < n → G.SupOK k (sup k))
    {k : Nat} (hk1 : 1 ≤ k) (hkn : k < n) {Rs : Nat → Nat} (h : R5Inv (G := G) sup k Rs) :
    R5Inv (G := G) sup (k - 1) (G.r5Step sup Rs k) := by
  obtain ⟨hb, hsd, hz, hc, hr⟩ := h
  have hsk := hsup k hk1 hkn
  -- `R[k]` is already canonical
  have hck : G.CanonR k (Rs k) := by
    refine ⟨(hb k hkn).1, (hb k hkn).2, hsd k hkn, fun j hjn hF => ?_⟩
    by_cases hjk : j ≤ k
    · have := (hb k hkn).1; omega
    · obtain ⟨k₁, h1, h2, h3, h4⟩ := exists_sup_witness (by omega) hjn hF
      have hsk₁ : sup k₁ = k := SupOK.unique (hsup k₁ (by omega) (by omega)) h4
      obtain ⟨c1, c2, c3, c4⟩ := hc k₁ h1 (by omega)
      have hj1 := c4 j hjn h3
      have hF' : G.inF k (Rs k₁) := by
        by_cases e : Rs k₁ = j
        · rw [e]; exact hF
        · exact inF_union hF c3 h1 h2 (by omega) c2
      have := hr k hkn k₁ h1 (by omega) hsk₁ hF'
      omega
  have hsl : sup k < k := hsk.1
  unfold r5Step
  by_cases hin : G.inF (sup k) (Rs k)
  · simp only [hin, ite_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      by_cases e : i = sup k
      · subst e; simp only [ite_true]
        have := hb k hkn; have := hb (sup k) hi; omega
      · simp only [e, ite_false]; exact hb i hi
    · intro i hi
      by_cases e : i = sup k
      · subst e; simp only [ite_true]
        by_cases hm : Rs k ≤ Rs (sup k)
        · rw [Nat.max_eq_right hm]; exact hsd _ hi
        · rw [Nat.max_eq_left (by omega)]; exact hin
      · simp only [e, ite_false]; exact hsd i hi
    · intro hn
      by_cases e : 0 = sup k
      · simp only [e, ite_true]
        have := hb k hkn; have h0 := hz hn; rw [e] at h0; omega
      · simp only [e, ite_false]; exact hz hn
    · intro i hi1 hi2
      have e : i ≠ sup k := by omega
      simp only [e, ite_false]
      by_cases hik : i = k
      · subst hik; exact hck
      · exact hc i (by omega) hi2
    · intro i hi k' hk'1 hk'2 hsupk' hF
      have ek' : k' ≠ sup k := by
        intro e; have := (hsup k' (by omega) hk'2).1; omega
      simp only [ek', ite_false] at hF ⊢
      by_cases hk'k : k' = k
      · subst hk'k
        rw [hsupk'] at hin ⊢
        simp only [ite_true]; omega
      · have := hr i hi k' (by omega) hk'2 hsupk' hF
        by_cases e : i = sup k
        · subst e; simp only [ite_true]; omega
        · simp only [e, ite_false]; exact this
  · simp only [hin, ite_false]
    refine ⟨hb, hsd, hz, ?_, ?_⟩
    · intro i hi1 hi2
      by_cases hik : i = k
      · subst hik; exact hck
      · exact hc i (by omega) hi2
    · intro i hi k' hk'1 hk'2 hsupk' hF
      by_cases hk'k : k' = k
      · subst hk'k; rw [hsupk'] at hin; exact absurd hF hin
      · exact hr i hi k' (by omega) hk'2 hsupk' hF

theorem r5Inv_loop {sup : Nat → Nat} (hsup : ∀ k, 1 ≤ k → k < n → G.SupOK k (sup k)) :
    ∀ t, t ≤ n - 1 → R5Inv (G := G) sup (n - 1 - t) (G.r5Loop sup t)
  | 0, _ => by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; simp only [r5Loop]; split <;> omega
    · intro i hi; simp only [r5Loop]; split
      · subst_vars; exact inF_full hi
      · exact inF_self hi
    · intro hn; simp [r5Loop]
    · intro i h1 h2; omega
    · intro i _ k' h1 h2; omega
  | t + 1, ht => by
    have := r5Inv_step (G := G) hsup (k := n - 1 - t) (by omega) (by omega)
      (r5Inv_loop hsup t (by omega))
    rw [show n - 1 - (t + 1) = n - 1 - t - 1 by omega]
    exact this

/-- **Algo 5 computes the canonical generator `R`.** -/
theorem canonR_spec {sup : Nat → Nat} (hsup : ∀ k, 1 ≤ k → k < n → G.SupOK k (sup k))
    {i : Nat} (hi : i < n) : G.CanonR i (G.canonR sup i) := by
  have hinv := r5Inv_loop (G := G) hsup (n - 1) (Nat.le_refl _)
  rw [show n - 1 - (n - 1) = 0 by omega] at hinv
  unfold canonR
  by_cases h0 : i = 0
  · subst h0
    rw [hinv.zero hi]
    exact ⟨Nat.zero_le _, by omega, inF_full hi, fun j hj _ => by omega⟩
  · exact hinv.canon i (by omega) hi

/-- **Algos 3 + 5 compute the canonical generator `R`.** -/
theorem canonR_supR {i : Nat} (hi : i < n) : G.CanonR i (G.canonR G.supR i) :=
  canonR_spec (fun _ h1 h2 => supR_spec h1 h2) hi

/-! ### Mirror: Algo 3 and Algo 5 for `L` -/

theorem okR_mono {j j' m : Nat} (h : G.okR j m = true) (hj : j ≤ j') : G.okR j' m = true := by
  by_cases hm : m + 1 < n
  · rw [okR_iff hm] at h ⊢
    intro p hp; have := h p hp; omega
  · rw [okR_last (by omega)] at h; exact absurd h (by simp)

theorem lc_lt {k : Nat} {hk : k + 1 < n} {p : Nat} (h : G.lc k hk = some p) : p < n := by
  have := List.mem_of_find?_eq_some h
  simp only [List.mem_filter, List.mem_reverse, List.mem_range, decide_eq_true_eq] at this
  exact this.1

theorem L2_last (hn : 0 < n) : G.L2 (n - 1) = 0 := by
  have := (L2_le_iff (G := G) (i := 0) (j := n - 1) (Nat.zero_le _) (by omega)).2
    fun m _ hm => (okR_iff (by omega)).2 fun p hp => by
      simp only [ds, show m + 1 < n by omega, dite_true] at hp
      have := lc_lt hp; omega
  omega

variable (G) in
/-- One step of Algo 3 for `L` at index `i` (sweep right to left). -/
def supLStep (st : List Nat × (Nat → Nat)) (i : Nat) : List Nat × (Nat → Nat) :=
  let S := st.1.dropWhile (fun t => decide (i < G.L2 t))
  (i :: S, fun x => if x = i then S.headD 0 else st.2 x)

variable (G) in
/-- State after indices `n-2, …, n-1-t`. -/
def supLLoop : Nat → List Nat × (Nat → Nat)
  | 0 => ([n - 1], fun _ => 0)
  | t + 1 => G.supLStep (supLLoop t) (n - 2 - t)

variable (G) in
/-- `SupL` computed by Algo 3. -/
def supL (i : Nat) : Nat := (G.supLLoop (n - 1)).2 i

variable (G) in
/-- Specification of `SupL[i]`: the smallest `s > i` with `L2[s] ≤ i`. -/
def SupLOK (i s : Nat) : Prop := i < s ∧ G.L2 s ≤ i ∧ ∀ i', i < i' → i' < s → i < G.L2 i'

theorem SupLOK.unique {i s s' : Nat} (h : G.SupLOK i s) (h' : G.SupLOK i s') : s = s' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  rcases Nat.lt_trichotomy s s' with hl | he | hl
  · have := h3' s h1 hl; omega
  · exact he
  · have := h3 s' h1' hl; omega

structure SupLInv (w : Nat) (st : List Nat × (Nat → Nat)) : Prop where
  sorted : st.1.Pairwise (· < ·)
  ge : ∀ x ∈ st.1, w ≤ x ∧ x < n
  last : n - 1 ∈ st.1
  popped : ∀ x, w ≤ x → x < n → x ∉ st.1 → w < G.L2 x
  out : ∀ x, w ≤ x → x + 1 < n → G.SupLOK x (st.2 x)

theorem supLInv_step {i : Nat} (hi : i + 1 < n) {st : List Nat × (Nat → Nat)}
    (h : SupLInv (G := G) (i + 1) st) : SupLInv (G := G) i (G.supLStep st i) := by
  obtain ⟨hs, hge, hl, hpop, hout⟩ := h
  have hsplit := List.takeWhile_append_dropWhile (p := fun t => decide (i < G.L2 t)) (l := st.1)
  have hL0 : G.L2 (n - 1) ≤ i := by have := L2_last (G := G) (by omega); omega
  have hlD : n - 1 ∈ st.1.dropWhile (fun t => decide (i < G.L2 t)) := by
    have h0 : n - 1 ∈ st.1 := hl
    rw [← hsplit, List.mem_append] at h0
    rcases h0 with h | h
    · have := mem_takeWhile_imp h; simp at this; omega
    · exact h
  have hne : st.1.dropWhile (fun t => decide (i < G.L2 t)) ≠ [] := List.ne_nil_of_mem hlD
  have hhead := List.head_dropWhile_not (fun t => decide (i < G.L2 t)) hne
  have hpw : (st.1.takeWhile (fun t => decide (i < G.L2 t)) ++
      st.1.dropWhile (fun t => decide (i < G.L2 t))).Pairwise (· < ·) := by rw [hsplit]; exact hs
  rw [List.pairwise_append] at hpw
  obtain ⟨_, hDs, hTD⟩ := hpw
  have hheadMin : ∀ x ∈ st.1.dropWhile (fun t => decide (i < G.L2 t)),
      (st.1.dropWhile (fun t => decide (i < G.L2 t))).head hne ≤ x := by
    generalize hD : st.1.dropWhile (fun t => decide (i < G.L2 t)) = D at hDs hne ⊢
    cases D with
    | nil => exact absurd rfl hne
    | cons a D =>
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Nat.le_refl _
      · rw [List.pairwise_cons] at hDs; have := hDs.1 x hx; simp; omega
  have memSub : ∀ x ∈ st.1.dropWhile (fun t => decide (i < G.L2 t)), x ∈ st.1 :=
    fun x hx => (List.dropWhile_sublist _).subset hx
  unfold supLStep
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine List.Pairwise.cons (fun a ha => ?_) hDs
    have := hge a (memSub a ha); omega
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · have := hge x (memSub x hx); omega
  · exact List.mem_cons_of_mem _ hlD
  · intro x hx1 hx2 hnx
    simp only [List.mem_cons, not_or] at hnx
    by_cases hxS : x ∈ st.1
    · rw [← hsplit, List.mem_append] at hxS
      rcases hxS with h | h
      · have := mem_takeWhile_imp h; simpa using this
      · exact absurd h hnx.2
    · have := hpop x (by omega) hx2 hxS; omega
  · intro x hx1 hx2
    by_cases hxi : x = i
    · subst hxi
      simp only [ite_true]
      have hhd : (st.1.dropWhile (fun t => decide (x < G.L2 t))).headD 0 =
          (st.1.dropWhile (fun t => decide (x < G.L2 t))).head hne := by
        generalize hD : st.1.dropWhile (fun t => decide (x < G.L2 t)) = D at hne ⊢
        cases D with
        | nil => exact absurd rfl hne
        | cons a D => rfl
      rw [hhd]
      have hmem := List.head_mem hne
      refine ⟨?_, ?_, ?_⟩
      · have := hge _ (memSub _ hmem); omega
      · simpa using hhead
      · intro i' hi'1 hi'2
        by_cases hi'S : i' ∈ st.1
        · rw [← hsplit, List.mem_append] at hi'S
          rcases hi'S with h | h
          · have := mem_takeWhile_imp h; simpa using this
          · have := hheadMin i' h; omega
        · have := hpop i' (by omega) (by have := hge _ (memSub _ hmem); omega) hi'S; omega
    · simp only [hxi, ite_false]
      exact hout x (by omega) hx2

theorem supLInv_loop (hn : 0 < n) : ∀ t, t ≤ n - 1 → SupLInv (G := G) (n - 1 - t) (G.supLLoop t)
  | 0, _ => by
    refine ⟨List.pairwise_singleton _ _, ?_, by simp [supLLoop], ?_, fun x h1 h2 => by omega⟩
    · intro x hx; simp [supLLoop] at hx; omega
    · intro x h1 h2 hx
      have : x = n - 1 := by omega
      subst this; simp [supLLoop] at hx
  | t + 1, ht => by
    have := supLInv_step (G := G) (i := n - 2 - t) (by omega)
      (by
        have h := supLInv_loop hn t (by omega)
        rw [show n - 2 - t + 1 = n - 1 - t by omega]; exact h)
    rw [show n - 1 - (t + 1) = n - 2 - t by omega]
    exact this

/-- **Algo 3 computes `SupL`.** -/
theorem supL_spec {i : Nat} (hi : i + 1 < n) : G.SupLOK i (G.supL i) := by
  have := (supLInv_loop (G := G) (by omega) (n - 1) (Nat.le_refl _)).out i (by omega) hi
  exact this

variable (G) in
/-- One step of Algo 5 for `L` at `k`. -/
def l5Step (sup : Nat → Nat) (Ls : Nat → Nat) (k : Nat) : Nat → Nat :=
  if G.inF (Ls k) (sup k) then fun x => if x = sup k then min (Ls k) (Ls x) else Ls x else Ls

variable (G) in
/-- State after `k = 0, …, t-1`. -/
def l5Loop (sup : Nat → Nat) : Nat → Nat → Nat
  | 0 => fun j => if j = n - 1 then 0 else j
  | t + 1 => G.l5Step sup (l5Loop sup t) t

variable (G) in
/-- `L` computed by Algo 5. -/
def canonL (sup : Nat → Nat) : Nat → Nat := G.l5Loop sup (n - 1)

variable (G) in
/-- `l` is the smallest start of a module interval ending at `j`. -/
def CanonL (j l : Nat) : Prop := l ≤ j ∧ G.inF l j ∧ ∀ i, i ≤ j → G.inF i j → l ≤ i

theorem exists_max_below (P : Nat → Prop) {i k : Nat} (hik : i < k) (hP : P i) :
    ∃ k₁, i ≤ k₁ ∧ k₁ < k ∧ P k₁ ∧ ∀ i', k₁ < i' → i' < k → ¬ P i' := by
  have : ∀ B, ∀ i, k - i ≤ B → i < k → P i →
      ∃ k₁, i ≤ k₁ ∧ k₁ < k ∧ P k₁ ∧ ∀ i', k₁ < i' → i' < k → ¬ P i' := by
    intro B
    induction B with
    | zero => intro i hi hik; omega
    | succ B ih =>
      intro i hi hik hP
      by_cases h : ∃ i', i < i' ∧ i' < k ∧ P i'
      · obtain ⟨i', h1, h2, h3⟩ := h
        obtain ⟨k₁, a, b, c, d⟩ := ih i' (by omega) h2 h3
        exact ⟨k₁, by omega, b, c, d⟩
      · exact ⟨i, Nat.le_refl _, hik, hP, fun i' h1 h2 h3 => h ⟨i', h1, h2, h3⟩⟩
  exact this _ i (Nat.le_refl _) hik hP

/-- **The witness for Algo 5 (mirror).** -/
theorem exists_supL_witness {i k : Nat} (hik : i < k) (hkn : k < n) (hF : G.inF i k) :
    ∃ k₁, i ≤ k₁ ∧ k₁ < k ∧ G.inF i k₁ ∧ G.SupLOK k₁ k := by
  obtain ⟨k₁, h1, h2, h3, h4⟩ := exists_max_below (fun x => G.inF i x) hik (inF_self (by omega))
  refine ⟨k₁, h1, h2, h3, h2, by have := hF.1; omega, fun i' hi'1 hi'2 => ?_⟩
  refine Classical.byContradiction fun hle => h4 i' hi'1 hi'2 ⟨?_, by have := hF.2; omega⟩
  refine (L2_le_iff (by omega) (by omega)).2 fun m hm1 hm2 => ?_
  by_cases hmk : k₁ ≤ m
  · exact (L2_le_iff (G := G) (i := k₁) (j := i') (by omega) (by omega)).1 (by omega) m hmk hm2
  · exact okR_mono ((L2_le_iff (G := G) (i := i) (j := k₁) h1 (by omega)).1 h3.1 m hm1 (by omega))
      (by omega)

structure L5Inv (sup : Nat → Nat) (K : Nat) (Ls : Nat → Nat) : Prop where
  bounds : ∀ j < n, Ls j ≤ j
  sound : ∀ j < n, G.inF (Ls j) j
  last : 0 < n → Ls (n - 1) = 0
  canon : ∀ j, j < K → G.CanonL j (Ls j)
  reach : ∀ j < n, ∀ k', k' < K → sup k' = j → G.inF (Ls k') j → Ls j ≤ Ls k'

theorem l5Inv_step {sup : Nat → Nat} (hsup : ∀ k, k + 1 < n → G.SupLOK k (sup k))
    {k : Nat} (hkn : k + 1 < n) {Ls : Nat → Nat} (h : L5Inv (G := G) sup k Ls) :
    L5Inv (G := G) sup (k + 1) (G.l5Step sup Ls k) := by
  obtain ⟨hb, hsd, hl, hc, hr⟩ := h
  have hsk := hsup k hkn
  have hck : G.CanonL k (Ls k) := by
    refine ⟨hb k (by omega), hsd k (by omega), fun i hik hF => ?_⟩
    by_cases hik' : k ≤ i
    · have := hb k (by omega); omega
    · obtain ⟨k₁, h1, h2, h3, h4⟩ := exists_supL_witness (by omega) (by omega) hF
      have hsk₁ : sup k₁ = k := SupLOK.unique (hsup k₁ (by omega)) h4
      obtain ⟨c1, c2, c4⟩ := hc k₁ h2
      have hi1 := c4 i h1 h3
      have hF' : G.inF (Ls k₁) k := by
        by_cases e : Ls k₁ = i
        · rw [e]; exact hF
        · exact inF_union c2 hF (by omega) h1 h2 (by omega)
      have := hr k (by omega) k₁ h2 hsk₁ hF'
      omega
  have hsl : k < sup k := hsk.1
  have hsn : sup k < n := by
    refine Classical.byContradiction fun h => ?_
    have := hsk.2.2 (n - 1) (by omega) (by omega)
    have := L2_last (G := G) (by omega); omega
  unfold l5Step
  by_cases hin : G.inF (Ls k) (sup k)
  · simp only [hin, ite_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      by_cases e : j = sup k
      · subst e; simp only [ite_true]
        have := hb k (by omega); have := hb (sup k) hj; omega
      · simp only [e, ite_false]; exact hb j hj
    · intro j hj
      by_cases e : j = sup k
      · subst e; simp only [ite_true]
        by_cases hm : Ls k ≤ Ls (sup k)
        · rw [Nat.min_eq_left hm]; exact hin
        · rw [Nat.min_eq_right (by omega)]; exact hsd _ hj
      · simp only [e, ite_false]; exact hsd j hj
    · intro hn
      by_cases e : n - 1 = sup k
      · simp only [e, ite_true]
        have h0 := hl hn; rw [e] at h0; omega
      · simp only [e, ite_false]; exact hl hn
    · intro j hj
      have e : j ≠ sup k := by omega
      simp only [e, ite_false]
      by_cases hjk : j = k
      · subst hjk; exact hck
      · exact hc j (by omega)
    · intro j hj k' hk' hsupk' hF
      have ek' : k' ≠ sup k := by
        intro e; have := (hsup k' (by omega)).1; omega
      simp only [ek', ite_false] at hF ⊢
      by_cases hk'k : k' = k
      · subst hk'k
        rw [hsupk'] at hin ⊢
        simp only [ite_true]; omega
      · have := hr j hj k' (by omega) hsupk' hF
        by_cases e : j = sup k
        · subst e; simp only [ite_true]; omega
        · simp only [e, ite_false]; exact this
  · simp only [hin, ite_false]
    refine ⟨hb, hsd, hl, ?_, ?_⟩
    · intro j hj
      by_cases hjk : j = k
      · subst hjk; exact hck
      · exact hc j (by omega)
    · intro j hj k' hk' hsupk' hF
      by_cases hk'k : k' = k
      · subst hk'k; rw [hsupk'] at hin; exact absurd hF hin
      · exact hr j hj k' (by omega) hsupk' hF

theorem l5Inv_loop {sup : Nat → Nat} (hsup : ∀ k, k + 1 < n → G.SupLOK k (sup k)) :
    ∀ t, t ≤ n - 1 → L5Inv (G := G) sup t (G.l5Loop sup t)
  | 0, _ => by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j hj; simp only [l5Loop]; split <;> omega
    · intro j hj; simp only [l5Loop]; split
      · subst_vars; exact inF_full (by omega)
      · exact inF_self hj
    · intro hn; simp [l5Loop]
    · intro j h; omega
    · intro j _ k' h; omega
  | t + 1, ht => l5Inv_step (G := G) hsup (by omega) (l5Inv_loop hsup t (by omega))

/-- **Algo 5 computes the canonical generator `L`.** -/
theorem canonL_spec {sup : Nat → Nat} (hsup : ∀ k, k + 1 < n → G.SupLOK k (sup k))
    {j : Nat} (hj : j < n) : G.CanonL j (G.canonL sup j) := by
  have hinv := l5Inv_loop (G := G) hsup (n - 1) (Nat.le_refl _)
  unfold canonL
  by_cases hl : j = n - 1
  · subst hl
    rw [hinv.last (by omega)]
    exact ⟨Nat.zero_le _, inF_full (by omega), fun i _ _ => Nat.zero_le _⟩
  · exact hinv.canon j (by omega)

/-- **Algos 3 + 5 compute the canonical generator `L`.** -/
theorem canonL_supL {j : Nat} (hj : j < n) : G.CanonL j (G.canonL G.supL j) :=
  canonL_spec (fun _ h => supL_spec h) hj

end Graph

end ModularDecomposition
