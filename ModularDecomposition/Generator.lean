import ModularDecomposition.StrongIntervals

/-!
# Phase 2, first pass: cutters of consecutive pairs and the module-interval test

`algo2` in `dm.c` starts by computing, for each consecutive pair `(k, k+1)` of
the factorizing permutation,

* `ps[k]`: the leftmost vertex left of `k` that separates `k` and `k+1`
  (first cutter), and
* `ds[k]`: the rightmost vertex right of `k+1` that separates them (last cutter).

From these it derives the generator `R2/L2` and tests "`[i, j]` is a module" as
`L2[j] ≤ i ∧ j ≤ R2[i]`.

This file proves that test correct, for **any** vertex order (being factorizing is
not needed):

* `isModule_rng_iff_pairs`: an interval is a module iff no outside vertex cuts a
  consecutive pair inside it;
* `isModule_rng_iff_cutters`: the same, stated with first/last cutters (`fc`, `lc`);
* `isModule_rng_iff_gen`: the same, stated with the generator (`R2`, `L2`).

`R2`/`L2` are defined here by a direct search; `dm.c` computes them in linear time
with a stack ("algo 9"), which remains to be verified (pass 2D).
-/

namespace ModularDecomposition

open VSet

namespace Graph

variable {n : Nat} (G : Graph (Fin n))

/-- `z` separates `x` and `y`. -/
def Cut (z x y : Fin n) : Prop := ¬ (G.adj z x ↔ G.adj z y)

variable {G}

/-- **Module test on consecutive pairs.** -/
theorem isModule_rng_iff_pairs {i j : Nat} (hjn : j < n) :
    G.IsModule (rng (n := n) i j) ↔
      ∀ k (hk : k + 1 < n), i ≤ k → k < j → ∀ z, ¬ rng (n := n) i j z →
        ¬ G.Cut z ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
  constructor
  · intro h k hk hik hkj z hz hcut
    have := h (x := ⟨k, by omega⟩) (y := ⟨k + 1, hk⟩) ⟨hik, by simp; omega⟩
      ⟨by simp; omega, by simp; omega⟩ hz
    exact hcut ⟨fun h' => G.symm (this.1 (G.symm h')), fun h' => G.symm (this.2 (G.symm h'))⟩
  · intro h x y z hx hy hz
    -- every vertex of `[i, j]` is seen by `z` like the vertex `i`
    have hi : i < n := by simp only [rng] at hx; omega
    have walk : ∀ d (hd : i + d ≤ j), (G.adj z ⟨i + d, by omega⟩ ↔ G.adj z ⟨i, hi⟩) := by
      intro d
      induction d with
      | zero => intro _; exact Iff.rfl
      | succ d ih =>
        intro hd
        have hc := h (i + d) (by omega) (by omega) (by omega) z hz
        have hc' : G.adj z ⟨i + d, by omega⟩ ↔ G.adj z ⟨i + d + 1, by omega⟩ :=
          Classical.byContradiction hc
        exact hc'.symm.trans (ih (by omega))
    simp only [rng] at hx hy
    have ex : x = ⟨i + (x.val - i), by omega⟩ := Fin.ext (by simp; omega)
    have ey : y = ⟨i + (y.val - i), by omega⟩ := Fin.ext (by simp; omega)
    have h1 := walk (x.val - i) (by omega)
    have h2 := walk (y.val - i) (by omega)
    rw [← ex] at h1; rw [← ey] at h2
    have h3 := h1.trans h2.symm
    exact ⟨fun h' => G.symm (h3.1 (G.symm h')), fun h' => G.symm (h3.2 (G.symm h'))⟩

/-! ### First and last cutters -/

variable (G) [DecidableRel G.adj]

instance (z x y : Fin n) : Decidable (G.Cut z x y) := by unfold Cut; infer_instance

/-- First cutter of the pair `(k, k+1)`: the smallest position `< k` that cuts it. -/
def fc (k : Nat) (hk : k + 1 < n) : Option Nat :=
  (List.range k).find? fun p =>
    if hp : p < n then decide (G.Cut ⟨p, hp⟩ ⟨k, by omega⟩ ⟨k + 1, hk⟩) else false

/-- Last cutter of the pair `(k, k+1)`: the largest position `> k + 1` that cuts it. -/
def lc (k : Nat) (hk : k + 1 < n) : Option Nat :=
  ((List.range n).reverse.filter (fun p => k + 1 < p)).find? fun p =>
    if hp : p < n then decide (G.Cut ⟨p, hp⟩ ⟨k, by omega⟩ ⟨k + 1, hk⟩) else false

variable {G}

/-- No cutter of `(k, k+1)` lies left of `i` (for `i ≤ k`). -/
theorem fc_spec {k i : Nat} (hk : k + 1 < n) (hik : i ≤ k) :
    (∀ z : Fin n, z.val < i → ¬ G.Cut z ⟨k, by omega⟩ ⟨k + 1, hk⟩) ↔
      ∀ p, G.fc k hk = some p → i ≤ p := by
  constructor
  · intro h p hp
    obtain ⟨hpt, hpmem⟩ := List.find?_some hp, List.mem_of_find?_eq_some hp
    rw [List.mem_range] at hpmem
    refine Classical.byContradiction fun hlt => ?_
    have hpn : p < n := by omega
    simp only [hpn, dite_true, decide_eq_true_eq] at hpt
    exact h ⟨p, hpn⟩ (by simp; omega) hpt
  · intro h z hz hcut
    -- `find?` returns some position `≤ z`
    have hz' : z.val ∈ List.range k := List.mem_range.2 (by omega)
    have hzt : (fun p => if hp : p < n then decide (G.Cut ⟨p, hp⟩ ⟨k, by omega⟩ ⟨k + 1, hk⟩)
        else false) z.val = true := by simp [z.isLt, hcut]
    cases hf : G.fc k hk with
    | none =>
      unfold fc at hf
      rw [List.find?_eq_none] at hf
      exact absurd hzt (by simpa using hf z.val hz')
    | some p =>
      have hip := h p hf
      unfold fc at hf
      -- elements before the found one fail the test
      obtain ⟨as, bs, hsplit, hfail⟩ : ∃ as bs, List.range k = as ++ p :: bs ∧
          ∀ a ∈ as, ¬ ((fun p => if hp : p < n then
            decide (G.Cut ⟨p, hp⟩ ⟨k, by omega⟩ ⟨k + 1, hk⟩) else false) a = true) := by
        rw [List.find?_eq_some_iff_append] at hf
        obtain ⟨_, as, bs, h1, h2⟩ := hf
        exact ⟨as, bs, h1, fun a ha => by simpa using h2 a ha⟩
      -- positions in `range k` are increasing, so `z < i ≤ p` lies in `as`
      have hzas : z.val ∈ as := by
        have hmem : z.val ∈ as ++ p :: bs := hsplit ▸ hz'
        rcases List.mem_append.1 hmem with h' | h'
        · exact h'
        · exfalso
          rcases List.mem_cons.1 h' with h'' | h''
          · omega
          · -- `z` after `p` in `range k`, impossible since `z < p`
            have hsorted : (List.range k).Pairwise (· < ·) := List.pairwise_lt_range
            rw [hsplit, List.pairwise_append] at hsorted
            have := hsorted.2.1
            rw [List.pairwise_cons] at this
            have := this.1 z.val h''
            omega
      exact hfail z.val hzas hzt

/-- No cutter of `(k, k+1)` lies right of `j` (for `k + 1 ≤ j`). -/
theorem lc_spec {k j : Nat} (hk : k + 1 < n) (hkj : k + 1 ≤ j) :
    (∀ z : Fin n, j < z.val → ¬ G.Cut z ⟨k, by omega⟩ ⟨k + 1, hk⟩) ↔
      ∀ p, G.lc k hk = some p → p ≤ j := by
  constructor
  · intro h p hp
    have hpt := List.find?_some hp
    have hpmem := List.mem_of_find?_eq_some hp
    simp only [List.mem_filter, List.mem_reverse, List.mem_range, decide_eq_true_eq] at hpmem
    refine Classical.byContradiction fun hlt => ?_
    simp only [hpmem.1, dite_true, decide_eq_true_eq] at hpt
    exact h ⟨p, hpmem.1⟩ (by simp; omega) hpt
  · intro h z hz hcut
    have hz' : z.val ∈ (List.range n).reverse.filter (fun p => k + 1 < p) := by
      simp [List.mem_filter]; omega
    have hzt : (fun p => if hp : p < n then decide (G.Cut ⟨p, hp⟩ ⟨k, by omega⟩ ⟨k + 1, hk⟩)
        else false) z.val = true := by simp [z.isLt, hcut]
    cases hf : G.lc k hk with
    | none =>
      unfold lc at hf
      rw [List.find?_eq_none] at hf
      exact absurd hzt (by simpa using hf z.val hz')
    | some p =>
      have hpj := h p hf
      unfold lc at hf
      obtain ⟨as, bs, hsplit, hfail⟩ : ∃ as bs,
          (List.range n).reverse.filter (fun p => k + 1 < p) = as ++ p :: bs ∧
          ∀ a ∈ as, ¬ ((fun p => if hp : p < n then
            decide (G.Cut ⟨p, hp⟩ ⟨k, by omega⟩ ⟨k + 1, hk⟩) else false) a = true) := by
        rw [List.find?_eq_some_iff_append] at hf
        obtain ⟨_, as, bs, h1, h2⟩ := hf
        exact ⟨as, bs, h1, fun a ha => by simpa using h2 a ha⟩
      have hzas : z.val ∈ as := by
        have hmem : z.val ∈ as ++ p :: bs := hsplit ▸ hz'
        rcases List.mem_append.1 hmem with h' | h'
        · exact h'
        · exfalso
          rcases List.mem_cons.1 h' with h'' | h''
          · omega
          · have hsorted : ((List.range n).reverse.filter (fun p => k + 1 < p)).Pairwise
                (· > ·) := by
              apply List.Pairwise.filter
              rw [List.pairwise_reverse]
              exact List.pairwise_lt_range
            rw [hsplit, List.pairwise_append] at hsorted
            have := hsorted.2.1
            rw [List.pairwise_cons] at this
            have := this.1 z.val h''
            omega
      exact hfail z.val hzas hzt

/-- **Module test with first/last cutters** (what `ps`/`ds` give). -/
theorem isModule_rng_iff_cutters {i j : Nat} (hjn : j < n) :
    G.IsModule (rng (n := n) i j) ↔
      ∀ k (hk : k + 1 < n), i ≤ k → k < j →
        (∀ p, G.fc k hk = some p → i ≤ p) ∧ (∀ p, G.lc k hk = some p → p ≤ j) := by
  rw [isModule_rng_iff_pairs hjn]
  constructor
  · intro h k hk hik hkj
    refine ⟨(fc_spec hk hik).1 fun z hz => h k hk hik hkj z ?_,
            (lc_spec hk (by omega)).1 fun z hz => h k hk hik hkj z ?_⟩
    · simp only [rng]; omega
    · simp only [rng]; omega
  · intro h k hk hik hkj z hz
    simp only [rng] at hz
    by_cases hzi : z.val < i
    · exact (fc_spec hk hik).2 (h k hk hik hkj).1 z hzi
    · exact (lc_spec hk (by omega)).2 (h k hk hik hkj).2 z (by omega)

/-! ### The generator `R2`, `L2` -/

variable (G)

/-- The pair `(k, k+1)` has no cutter left of `i`. -/
def okL (i k : Nat) : Bool :=
  if hk : k + 1 < n then (G.fc k hk).all (fun p => decide (i ≤ p)) else false

/-- The pair `(k, k+1)` has no cutter right of `j`. -/
def okR (j k : Nat) : Bool :=
  if hk : k + 1 < n then (G.lc k hk).all (fun p => decide (p ≤ j)) else false

/-- `R2 i`: the largest `j` such that no pair in `[i, j]` has a cutter left of `i`. -/
def R2 (i : Nat) : Nat := go i (n - i)
where
  go (k : Nat) : Nat → Nat
    | 0 => k
    | fuel + 1 => if G.okL i k then go (k + 1) fuel else k

/-- `L2 j`: the smallest `i` such that no pair in `[i, j]` has a cutter right of `j`. -/
def L2 (j : Nat) : Nat := go j j
where
  go (k : Nat) : Nat → Nat
    | 0 => k
    | fuel + 1 => if G.okR j (k - 1) then go (k - 1) fuel else k

variable {G}

theorem R2_go_spec (i : Nat) : ∀ fuel k, k + fuel ≤ n → ∀ j, k ≤ j → j < n →
    (j ≤ R2.go G i k fuel ↔ (∀ m, k ≤ m → m < j → G.okL i m = true) ∧ j ≤ k + fuel) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k _ j hkj _
    simp only [R2.go, Nat.add_zero]
    constructor
    · intro h; exact ⟨fun m hm hmj => absurd hmj (by omega), h⟩
    · intro h; exact h.2
  | succ fuel ih =>
    intro k hk j hkj hjn
    simp only [R2.go]
    by_cases hok : G.okL i k = true
    · simp only [hok, ↓reduceIte]
      by_cases hj : j = k
      · subst hj
        constructor
        · intro _; exact ⟨fun m hm hmj => absurd hmj (by omega), by omega⟩
        · intro _
          -- `R2.go` is at least its starting point
          have hge : ∀ f k', k' ≤ R2.go G i k' f := by
            intro f; induction f with
            | zero => intro k'; simp [R2.go]
            | succ f ihf =>
              intro k'; simp only [R2.go]; split
              · exact Nat.le_trans (Nat.le_succ k') (ihf (k' + 1))
              · exact Nat.le_refl _
          exact Nat.le_trans (Nat.le_succ j) (hge fuel (j + 1))
      · rw [ih (k + 1) (by omega) j (by omega) hjn]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun m hm hmj => ?_, by omega⟩
          by_cases hmk : m = k
          · subst hmk; exact hok
          · exact h1 m (by omega) hmj
        · rintro ⟨h1, h2⟩
          exact ⟨fun m hm hmj => h1 m (by omega) hmj, by omega⟩
    · have hok' : G.okL i k = false := by simpa using hok
      simp only [hok', Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h
        have : j = k := by omega
        subst this
        exact ⟨fun m hm hmj => absurd hmj (by omega), by omega⟩
      · rintro ⟨h1, _⟩
        refine Classical.byContradiction fun hlt => ?_
        have hjk : k < j := by omega
        exact hok (h1 k (Nat.le_refl _) hjk)

/-- `j ≤ R2 i` iff every pair in `[i, j]` is free of cutters left of `i`. -/
theorem le_R2_iff {i j : Nat} (hij : i ≤ j) (hjn : j < n) :
    j ≤ G.R2 i ↔ ∀ m, i ≤ m → m < j → G.okL i m = true := by
  unfold R2
  rw [R2_go_spec i (n - i) i (by omega) j hij hjn]
  constructor
  · rintro ⟨h, _⟩; exact h
  · intro h; exact ⟨h, by omega⟩

theorem L2_go_spec (j : Nat) : ∀ fuel k, fuel ≤ k → k ≤ j → j < n → ∀ i, i ≤ k →
    (L2.go G j k fuel ≤ i ↔ (∀ m, i ≤ m → m < k → G.okR j m = true) ∧ k - fuel ≤ i) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k _ _ _ i hik
    simp only [L2.go, Nat.sub_zero]
    constructor
    · intro h
      exact ⟨fun m hm hmk => absurd hmk (by omega), h⟩
    · intro h; exact h.2
  | succ fuel ih =>
    intro k hfk hkj hjn i hik
    simp only [L2.go]
    by_cases hok : G.okR j (k - 1) = true
    · simp only [hok, ↓reduceIte]
      by_cases hi : i = k
      · subst hi
        constructor
        · intro _; exact ⟨fun m hm hmk => absurd hmk (by omega), by omega⟩
        · intro _
          have hle : ∀ f k', L2.go G j k' f ≤ k' := by
            intro f; induction f with
            | zero => intro k'; simp [L2.go]
            | succ f ihf =>
              intro k'; simp only [L2.go]; split
              · exact Nat.le_trans (ihf (k' - 1)) (Nat.sub_le _ _)
              · exact Nat.le_refl _
          exact Nat.le_trans (hle fuel (i - 1)) (Nat.sub_le _ _)
      · rw [ih (k - 1) (by omega) (by omega) hjn i (by omega)]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun m hm hmk => ?_, by omega⟩
          by_cases hmk' : m = k - 1
          · subst hmk'; exact hok
          · exact h1 m hm (by omega)
        · rintro ⟨h1, h2⟩
          exact ⟨fun m hm hmk => h1 m hm (by omega), by omega⟩
    · have hok' : G.okR j (k - 1) = false := by simpa using hok
      simp only [hok', Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h
        have : i = k := by omega
        subst this
        exact ⟨fun m hm hmk => absurd hmk (by omega), by omega⟩
      · rintro ⟨h1, _⟩
        refine Classical.byContradiction fun hlt => ?_
        have hik' : i < k := by omega
        have := h1 (k - 1) (by omega) (by omega)
        exact hok this

/-- `L2 j ≤ i` iff every pair in `[i, j]` is free of cutters right of `j`. -/
theorem L2_le_iff {i j : Nat} (hij : i ≤ j) (hjn : j < n) :
    G.L2 j ≤ i ↔ ∀ m, i ≤ m → m < j → G.okR j m = true := by
  unfold L2
  rw [L2_go_spec j j j (Nat.le_refl _) (Nat.le_refl _) hjn i hij]
  constructor
  · rintro ⟨h, _⟩; exact h
  · intro h; exact ⟨h, by omega⟩

/-- **The generator test of `dm.c`**: `[i, j]` is a module iff
`L2[j] ≤ i ∧ j ≤ R2[i]`. -/
theorem isModule_rng_iff_gen {i j : Nat} (hij : i ≤ j) (hjn : j < n) :
    G.IsModule (rng (n := n) i j) ↔ G.L2 j ≤ i ∧ j ≤ G.R2 i := by
  rw [isModule_rng_iff_cutters hjn, L2_le_iff hij hjn, le_R2_iff hij hjn]
  constructor
  · intro h
    refine ⟨fun m hm hmj => ?_, fun m hm hmj => ?_⟩
    · have hk : m + 1 < n := by omega
      have := (h m hk hm hmj).2
      simp only [okR, hk, dite_true, Option.all_eq_true]
      intro p hp; exact decide_eq_true (this p hp)
    · have hk : m + 1 < n := by omega
      have := (h m hk hm hmj).1
      simp only [okL, hk, dite_true, Option.all_eq_true]
      intro p hp; exact decide_eq_true (this p hp)
  · rintro ⟨hL, hR⟩ k hk hik hkj
    have h1 := hR k hik hkj
    have h2 := hL k hik hkj
    simp only [okL, okR, hk, dite_true, Option.all_eq_true, decide_eq_true_eq] at h1 h2
    exact ⟨h1, h2⟩

end Graph

end ModularDecomposition
