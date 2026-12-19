import ModularDecomposition.Strong

/-!
# Ordered partitions

`dm.c` (`algo1`) maintains an *ordered partition* of the vertices: a list of
classes (`sclasse`, linked by `suiv`/`prec`).  Here an ordered partition is a
`List (List V)`; `pos P x` is the index of the class of `x`, and
`Before P x y` means that the class of `x` is strictly to the left of the class
of `y`.

Main technical lemma: `before_of_split` — splitting one class `X` into two
classes `X₁ X₂` only creates new comparisons from `X₁` to `X₂`.
-/

namespace ModularDecomposition

universe u

/-- An ordered partition: classes listed from left to right. -/
abbrev OPart (V : Type u) := List (List V)

namespace OPart

variable {V : Type u} [DecidableEq V]

/-- Index of the (first) class containing `x`. -/
def pos : OPart V → V → Nat
  | [], _ => 0
  | X :: P, x => if x ∈ X then 0 else pos P x + 1

theorem pos_cons_of_mem {X : List V} {P : OPart V} {x : V} (h : x ∈ X) :
    pos (X :: P) x = 0 := by
  simp [pos, h]

theorem pos_cons_of_not_mem {X : List V} {P : OPart V} {x : V} (h : x ∉ X) :
    pos (X :: P) x = pos P x + 1 := by
  simp [pos, h]

theorem pos_lt_length : ∀ {A : OPart V} {x : V}, x ∈ A.flatten → pos A x < A.length
  | [], _, h => by simp at h
  | X :: A, x, h => by
    by_cases hx : x ∈ X
    · simp [pos_cons_of_mem hx]
    · rw [List.flatten_cons, List.mem_append] at h
      have := pos_lt_length (h.resolve_left hx)
      simp [pos_cons_of_not_mem hx]; omega

theorem pos_append_of_mem : ∀ {A : OPart V} (B : OPart V) {x : V}, x ∈ A.flatten →
    pos (A ++ B) x = pos A x
  | [], _, _, h => by simp at h
  | X :: A, B, x, h => by
    by_cases hx : x ∈ X
    · simp [List.cons_append, pos_cons_of_mem hx]
    · rw [List.flatten_cons, List.mem_append] at h
      rw [List.cons_append, pos_cons_of_not_mem hx, pos_cons_of_not_mem hx,
        pos_append_of_mem B (h.resolve_left hx)]

theorem pos_append_of_not_mem : ∀ (A : OPart V) {B : OPart V} {x : V}, x ∉ A.flatten →
    pos (A ++ B) x = A.length + pos B x
  | [], _, _, _ => by simp
  | X :: A, B, x, h => by
    rw [List.flatten_cons, List.mem_append, not_or] at h
    rw [List.cons_append, pos_cons_of_not_mem h.1, pos_append_of_not_mem A h.2]
    simp; omega

/-- `x` lies in a class strictly to the left of the class of `y`. -/
def Before (P : OPart V) (x y : V) : Prop :=
  x ∈ P.flatten ∧ y ∈ P.flatten ∧ pos P x < pos P y

omit [DecidableEq V] in
theorem mem_flatten_split {A B : OPart V} {X : List V} {x : V} :
    x ∈ (A ++ X :: B).flatten ↔ x ∈ A.flatten ∨ x ∈ X ∨ x ∈ B.flatten := by
  simp [List.flatten_append, List.flatten_cons, List.mem_append]

/-- Positions in `A ++ X :: B` (for a partition without repeated vertices):
`A` is left of `X`, `X` sits at index `A.length`, `B` is right of `X`. -/
theorem pos_regions {A B : OPart V} {X : List V} (hnd : (A ++ X :: B).flatten.Nodup) :
    (∀ x, x ∈ A.flatten → pos (A ++ X :: B) x < A.length) ∧
    (∀ x, x ∈ X → pos (A ++ X :: B) x = A.length) ∧
    (∀ x, x ∈ B.flatten → A.length < pos (A ++ X :: B) x) := by
  rw [List.flatten_append, List.flatten_cons, List.nodup_append, List.nodup_append] at hnd
  obtain ⟨_, ⟨_, _, hXB⟩, hA⟩ := hnd
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [pos_append_of_mem _ hx]; exact pos_lt_length hx
  · have hxA : x ∉ A.flatten := fun h => hA x h x (List.mem_append_left _ hx) rfl
    rw [pos_append_of_not_mem _ hxA, pos_cons_of_mem hx]; simp
  · have hxA : x ∉ A.flatten := fun h => hA x h x (List.mem_append_right _ hx) rfl
    have hxX : x ∉ X := fun h => hXB x h x hx rfl
    rw [pos_append_of_not_mem _ hxA, pos_cons_of_not_mem hxX]; omega

/-- **Splitting a class creates only comparisons from the first half to the
second half.** -/
theorem before_of_split {A B : OPart V} {X X₁ X₂ : List V}
    (hX : ∀ x, x ∈ X ↔ x ∈ X₁ ∨ x ∈ X₂) {x y : V}
    (h : Before (A ++ X₁ :: X₂ :: B) x y) :
    Before (A ++ X :: B) x y ∨ (x ∈ X₁ ∧ y ∈ X₂) := by
  obtain ⟨hx, hy, hlt⟩ := h
  have mem' : ∀ z, z ∈ (A ++ X₁ :: X₂ :: B).flatten → z ∈ (A ++ X :: B).flatten := by
    intro z hz
    simp only [List.flatten_append, List.flatten_cons, List.mem_append] at hz ⊢
    rcases hz with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ((hX z).2 (Or.inl h)))
    · exact Or.inr (Or.inl ((hX z).2 (Or.inr h)))
    · exact Or.inr (Or.inr h)
  -- positions in the new and old partitions, for `z ∉ A`
  have posNew : ∀ z, z ∉ A.flatten → pos (A ++ X₁ :: X₂ :: B) z =
      A.length + (if z ∈ X₁ then 0 else if z ∈ X₂ then 1 else pos B z + 2) := by
    intro z hz
    rw [pos_append_of_not_mem _ hz]
    by_cases h1 : z ∈ X₁
    · simp [pos_cons_of_mem h1, h1]
    · by_cases h2 : z ∈ X₂
      · simp [pos_cons_of_not_mem h1, pos_cons_of_mem h2, h1, h2]
      · simp [pos_cons_of_not_mem h1, pos_cons_of_not_mem h2, h1, h2]
  have posOld : ∀ z, z ∉ A.flatten → pos (A ++ X :: B) z =
      A.length + (if z ∈ X then 0 else pos B z + 1) := by
    intro z hz
    rw [pos_append_of_not_mem _ hz]
    by_cases h : z ∈ X
    · simp [pos_cons_of_mem h, h]
    · simp [pos_cons_of_not_mem h, h]
  by_cases hxA : x ∈ A.flatten
  · left
    refine ⟨mem' x hx, mem' y hy, ?_⟩
    rw [pos_append_of_mem _ hxA] at hlt ⊢
    by_cases hyA : y ∈ A.flatten
    · rw [pos_append_of_mem _ hyA] at hlt ⊢ <;> assumption
    · have := pos_lt_length hxA
      rw [posOld y hyA]; omega
  · by_cases hyA : y ∈ A.flatten
    · have := pos_lt_length hyA
      rw [pos_append_of_mem _ hyA, posNew x hxA] at hlt; omega
    · rw [posNew x hxA, posNew y hyA] at hlt
      by_cases hx1 : x ∈ X₁ <;> by_cases hx2 : x ∈ X₂ <;>
        by_cases hy1 : y ∈ X₁ <;> by_cases hy2 : y ∈ X₂ <;>
        simp only [hx1, hx2, hy1, hy2, ite_true, ite_false] at hlt <;>
        first
        | omega
        | exact Or.inr ⟨hx1, hy2⟩
        | (left
           refine ⟨mem' x hx, mem' y hy, ?_⟩
           rw [posOld x hxA, posOld y hyA]
           have hxX := (hX x).2; have hyX := (hX y).2
           by_cases hxX' : x ∈ X <;> by_cases hyX' : y ∈ X <;>
             simp only [hxX', hyX', ite_true, ite_false] <;> simp_all <;> omega)

end OPart

end ModularDecomposition
