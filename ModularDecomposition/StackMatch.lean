import ModularDecomposition.Basic

/-!
# Parenthesis matching with a stack (used by Algo 6 of `dm.c`)

Tokens are natural numbers: `2x` opens at position `x`, `2y+1` closes at `y`
(so after sorting, at each position the opening tokens come before the closing
ones). `run` is the stack matching of `dm.c` (Algo 6): an opening token is
pushed; a closing token pops the last opening token and outputs the pair.

Main theorem (`run_sorted_perm`): if `P` is a *laminar* list of intervals (any two
are nested or disjoint; repetitions allowed), the stack matching of the sorted
tokens of `P` returns `P` (up to order).

Proof: an interval `I = [s, e]` of minimal length has no token of another interval
strictly between `2s` and `2e+1`, so in the sorted list `2s` is immediately
followed by `2e+1`; matching them first and removing them does not change the
rest of the run.
-/

namespace ModularDecomposition

namespace StackMatch

/-- Stack matching (Algo 6). -/
def run : List Nat → List Nat → List (Nat × Nat)
  | [], _ => []
  | a :: l, st =>
    if a % 2 = 0 then run l (a / 2 :: st)
    else match st with
      | [] => run l []
      | s :: st' => (s, a / 2) :: run l st'

/-- Tokens of a list of intervals. -/
def toks (P : List (Nat × Nat)) : List Nat := P.flatMap fun p => [2 * p.1, 2 * p.2 + 1]

/-- Any two intervals are disjoint or nested. -/
def Laminar (P : List (Nat × Nat)) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, (p.2 < q.1 ∨ q.2 < p.1) ∨ (q.1 ≤ p.1 ∧ p.2 ≤ q.2) ∨ (p.1 ≤ q.1 ∧ q.2 ≤ p.2)

/-- Intervals are nonempty. -/
def WF (P : List (Nat × Nat)) : Prop := ∀ p ∈ P, p.1 ≤ p.2

/-- Matching an adjacent open/close pair first does not change the rest. -/
theorem run_cancel (s e : Nat) (B : List Nat) :
    ∀ (A st : List Nat), (run (A ++ (2 * s) :: (2 * e + 1) :: B) st).Perm
      ((s, e) :: run (A ++ B) st) := by
  intro A
  induction A with
  | nil =>
    intro st
    have h1 : (2 * s) % 2 = 0 := by omega
    have h2 : ¬ (2 * e + 1) % 2 = 0 := by omega
    simp only [List.nil_append, run, h1, ite_true, h2, ite_false]
    rw [show 2 * s / 2 = s by omega, show (2 * e + 1) / 2 = e by omega]
  | cons a A ih =>
    intro st
    simp only [List.cons_append, run]
    split
    · exact ih _
    · cases st with
      | nil => exact ih []
      | cons t st' =>
        simp only
        exact ((ih st').cons _).trans (List.Perm.swap _ _ _)

theorem sorted_perm_eq : ∀ {l₁ l₂ : List Nat}, l₁.Pairwise (· ≤ ·) → l₂.Pairwise (· ≤ ·) →
    l₁.Perm l₂ → l₁ = l₂
  | [], l₂, _, _, h => (List.Perm.nil_eq h)
  | a :: l₁, [], _, _, h => absurd h.symm (List.Perm.nil_eq · |> fun e => by simp at e)
  | a :: l₁, b :: l₂, h₁, h₂, h => by
    rw [List.pairwise_cons] at h₁ h₂
    have hab : a = b := by
      have ha : a ∈ b :: l₂ := h.subset (by simp)
      have hb : b ∈ a :: l₁ := h.symm.subset (by simp)
      rcases List.mem_cons.1 ha with e | ha
      · exact e
      · rcases List.mem_cons.1 hb with e | hb
        · exact e.symm
        · have := h₁.1 b hb; have := h₂.1 a ha; omega
    subst hab
    rw [sorted_perm_eq h₁.2 h₂.2 (h.cons_inv)]

/-- In a sorted list without values strictly between `x < y`, some `x` is
immediately followed by `y`. -/
theorem split_adjacent {x y : Nat} (hxy : x < y) :
    ∀ {l : List Nat}, l.Pairwise (· ≤ ·) → x ∈ l → y ∈ l → (∀ v ∈ l, ¬ (x < v ∧ v < y)) →
      ∃ A B, l = A ++ x :: y :: B
  | [], _, hx, _, _ => by simp at hx
  | a :: l, hs, hx, hy, hv => by
    rw [List.pairwise_cons] at hs
    by_cases hax : a = x
    · subst hax
      by_cases hxl : a ∈ l
      · have hyl : y ∈ l := by
          rcases List.mem_cons.1 hy with e | h
          · omega
          · exact h
        obtain ⟨A, B, e⟩ := split_adjacent hxy hs.2 hxl hyl
          (fun v hv' => hv v (by simp [hv']))
        exact ⟨a :: A, B, by simp [e]⟩
      · have hyl : y ∈ l := by
          rcases List.mem_cons.1 hy with e | h
          · omega
          · exact h
        cases l with
        | nil => simp at hyl
        | cons b l =>
          have hab := hs.1 b (by simp)
          have hba : b ≠ a := fun e => hxl (by simp [e])
          have hby : b ≤ y := by
            rcases List.mem_cons.1 hyl with e | h
            · omega
            · rw [List.pairwise_cons] at hs; exact hs.2.1 y h
          have : b = y := by
            have := hv b (by simp)
            omega
          subst this
          exact ⟨[], l, rfl⟩
    · have hxl : x ∈ l := by
        rcases List.mem_cons.1 hx with e | h
        · exact absurd e.symm hax
        · exact h
      have hay : a ≠ y := by
        intro e; have := hs.1 x hxl; omega
      have hyl : y ∈ l := by
        rcases List.mem_cons.1 hy with e | h
        · exact absurd e.symm hay
        · exact h
      obtain ⟨A, B, e⟩ := split_adjacent hxy hs.2 hxl hyl (fun v hv' => hv v (by simp [hv']))
      exact ⟨a :: A, B, by simp [e]⟩

theorem exists_min_len : ∀ {P : List (Nat × Nat)}, P ≠ [] →
    ∃ I ∈ P, ∀ J ∈ P, I.2 - I.1 ≤ J.2 - J.1
  | [], h => absurd rfl h
  | [p], _ => ⟨p, by simp, fun J hJ => by simp at hJ; subst hJ; exact Nat.le_refl _⟩
  | p :: q :: P, _ => by
    obtain ⟨I, hI, hmin⟩ := exists_min_len (P := q :: P) (by simp)
    by_cases h : p.2 - p.1 ≤ I.2 - I.1
    · refine ⟨p, by simp, fun J hJ => ?_⟩
      rcases List.mem_cons.1 hJ with rfl | hJ
      · exact Nat.le_refl _
      · have := hmin J hJ; omega
    · refine ⟨I, List.mem_cons_of_mem _ hI, fun J hJ => ?_⟩
      rcases List.mem_cons.1 hJ with rfl | hJ
      · omega
      · exact hmin J hJ

theorem toks_perm_erase {P : List (Nat × Nat)} {I : Nat × Nat} (hI : I ∈ P) :
    (toks P).Perm ((2 * I.1) :: (2 * I.2 + 1) :: toks (P.erase I)) := by
  have := (List.perm_cons_erase hI)
  unfold toks
  have h2 := this.flatMap_right (fun p => [2 * p.1, 2 * p.2 + 1])
  simpa using h2

theorem mem_toks {P : List (Nat × Nat)} {v : Nat} (h : v ∈ toks P) :
    ∃ p ∈ P, v = 2 * p.1 ∨ v = 2 * p.2 + 1 := by
  unfold toks at h
  obtain ⟨p, hp, hv⟩ := List.mem_flatMap.1 h
  simp at hv
  exact ⟨p, hp, hv⟩

/-- **Stack matching recovers a laminar family.** -/
theorem run_sorted_perm : ∀ (k : Nat) (P : List (Nat × Nat)), P.length ≤ k → WF P → Laminar P →
    ∀ l, l.Pairwise (· ≤ ·) → l.Perm (toks P) → (run l []).Perm P := by
  intro k
  induction k with
  | zero =>
    intro P hP _ _ l _ hl
    have : P = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    have : l = [] := List.Perm.nil_eq (by simpa [toks] using hl.symm) |>.symm
    subst this; simp [run]
  | succ k ih =>
    intro P hP hwf hlam l hs hl
    by_cases hP0 : P = []
    · subst hP0
      have : l = [] := List.Perm.nil_eq (by simpa [toks] using hl.symm) |>.symm
      subst this; simp [run]
    obtain ⟨I, hI, hmin⟩ := exists_min_len hP0
    have hIwf := hwf I hI
    -- no token strictly between `2s` and `2e+1`
    have hgap : ∀ v ∈ l, ¬ (2 * I.1 < v ∧ v < 2 * I.2 + 1) := by
      intro v hv ⟨h1, h2⟩
      obtain ⟨J, hJ, hvJ⟩ := mem_toks (hl.subset hv)
      have hJwf := hwf J hJ
      have hmJ := hmin J hJ
      rcases hlam I hI J hJ with hd | hsub | hsub <;> rcases hvJ with e | e <;> omega
    have hxl : 2 * I.1 ∈ l := hl.symm.subset ((toks_perm_erase hI).symm.subset (by simp))
    have hyl : 2 * I.2 + 1 ∈ l := hl.symm.subset ((toks_perm_erase hI).symm.subset (by simp))
    obtain ⟨A, B, e⟩ := split_adjacent (by omega) hs hxl hyl hgap
    subst e
    have hAB : (A ++ B).Perm (toks (P.erase I)) := by
      have h1 := hl.trans (toks_perm_erase hI)
      have h2 : (A ++ (2 * I.1) :: (2 * I.2 + 1) :: B).Perm
          ((2 * I.1) :: (2 * I.2 + 1) :: (A ++ B)) :=
        List.perm_middle.trans (List.perm_middle.cons _)
      exact ((h2.symm.trans h1).cons_inv).cons_inv
    have hsAB : (A ++ B).Pairwise (· ≤ ·) := by
      refine hs.sublist ?_
      exact List.Sublist.append (List.Sublist.refl A) ((List.sublist_cons_self _ _).trans
        (List.sublist_cons_self _ _))
    have hlen : (P.erase I).length ≤ k := by
      rw [List.length_erase_of_mem hI]; omega
    have hrec := ih (P.erase I) hlen (fun p hp => hwf p (List.erase_subset hp))
      (fun p hp q hq => hlam p (List.erase_subset hp) q (List.erase_subset hq)) (A ++ B) hsAB hAB
    exact (run_cancel I.1 I.2 B A []).trans ((hrec.cons _).trans (List.perm_cons_erase hI).symm)

/-- Algo 6 as stated: sort the tokens, then match. -/
def matchSorted (T : List Nat) : List (Nat × Nat) := run (T.mergeSort (fun a b => decide (a ≤ b))) []

theorem matchSorted_perm {P : List (Nat × Nat)} (hwf : WF P) (hlam : Laminar P) {T : List Nat}
    (hT : T.Perm (toks P)) : (matchSorted T).Perm P := by
  refine run_sorted_perm _ P (Nat.le_refl _) hwf hlam _ ?_ ((List.mergeSort_perm _ _).trans hT)
  have := List.pairwise_mergeSort (le := fun a b => decide (a ≤ b))
    (fun a b c h1 h2 => by simp at *; omega) (fun a b => by simp; omega) T
  simpa using this

end StackMatch

end ModularDecomposition
