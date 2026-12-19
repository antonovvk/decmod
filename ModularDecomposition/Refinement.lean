import ModularDecomposition.OrderedPartition

/-!
# Partition refinement (`algo1` / `Raffiner` in `dm.c`)

The first phase of `dm.c` computes a factorizing permutation by refining an
ordered partition (Habib–Paul–Viennot; Habib–de Montgolfier–Paul, SWAT 2004,
Lemma 1).  The state around a *centre* `c` is

    L ++ [c] :: R        (classes of `L` ⊆ non-neighbours of `c`,
                          classes of `R` ⊆ neighbours of `c`).

*Centre rule* (`centreInit`): `[N̄(c)], [c], [N(c)]`.

*Pivot rule* (`PivotStep`), exactly as in `Raffiner`: a pivot `p` splits a class
`X ∌ p` into `N(p) ∩ X` and `N̄(p) ∩ X`; the neighbours are put on the **left**
iff `X` lies strictly between `c` and `p`, otherwise on the right.

## Invariant

The paper states that the pivot rule preserves the MFPO property ("two disjoint
strong modules do not cross").  That alone is **not** inductive: a brute-force
search (`tools/mfpo_check.py`) finds MFPO partitions that the pivot rule turns
into non-MFPO ones (e.g. the path `0-1-3` plus isolated `2`, centre `2`,
partition `[0,1] [3] [2]`, pivot `3`).  We therefore use the strengthened
invariant `CentredInv`:

* MFPO, and
* no strong module avoiding `c` overlaps a class (`NoOverlap`),

and prove it is established by the centre rule (`centredInv_init`) and
preserved by every pivot step (`CentredInv.step`).
-/

namespace ModularDecomposition

universe u

open VSet OPart

variable {V : Type u} [DecidableEq V]

namespace OPart

/-- Two vertex sets cross in `P`: some `a ∈ A` is before some `b ∈ B` and some
`b' ∈ B` is before some `a' ∈ A`. -/
def Crosses (P : OPart V) (A B : VSet V) : Prop :=
  (∃ a b, A a ∧ B b ∧ Before P a b) ∧ (∃ a b, A a ∧ B b ∧ Before P b a)

theorem Crosses.symm {P : OPart V} {A B : VSet V} (h : Crosses P A B) : Crosses P B A :=
  let ⟨⟨a, b, ha, hb, h1⟩, ⟨a', b', ha', hb', h2⟩⟩ := h
  ⟨⟨b', a', hb', ha', h2⟩, ⟨b, a, hb, ha, h1⟩⟩

end OPart

/-- Reflexive–transitive closure (core Lean has none). -/
inductive Star {α : Type u} (r : α → α → Prop) : α → α → Prop
  | refl (a : α) : Star r a a
  | tail {a b c : α} : Star r a b → r b c → Star r a c

namespace Graph

variable (G : Graph V)

/-- Module-factorizing ordered partition: disjoint strong modules do not cross. -/
def IsMFPO (P : OPart V) : Prop :=
  ∀ A B, G.IsStrong A → G.IsStrong B → VSet.Disjoint A B → ¬ Crosses P A B

/-- No strong module avoiding `c` overlaps a class of `P`. -/
def NoOverlap (c : V) (P : OPart V) : Prop :=
  ∀ M, G.IsStrong M → ¬ M c → ∀ X ∈ P, ¬ VSet.Overlap M (fun v => v ∈ X)

/-- Invariant of the refinement around the centre `c`. -/
structure CentredInv (c : V) (L R : OPart V) : Prop where
  nodup : (L ++ [c] :: R).flatten.Nodup
  left : ∀ X ∈ L, ∀ x ∈ X, ¬ G.adj c x
  right : ∀ X ∈ R, ∀ x ∈ X, G.adj c x
  noOverlap : G.NoOverlap c (L ++ [c] :: R)
  mfpo : G.IsMFPO (L ++ [c] :: R)

variable [DecidableRel G.adj]

/-- The vertices of `X` whose adjacency to `p` is `t`. -/
def half (p : V) (t : Bool) (X : List V) : List V :=
  X.filter (fun x => decide (G.adj p x) == t)

/-- One application of the pivot rule of `Raffiner` to one class. -/
inductive PivotStep (c : V) : OPart V × OPart V → OPart V × OPart V → Prop
  /-- split a class `X` left of the centre; neighbours go left iff `p` is left of `X` -/
  | left (L₁ L₂ R : OPart V) (X : List V) (p : V) :
      p ∉ X → p ∈ (L₁ ++ X :: (L₂ ++ [c] :: R)).flatten →
      PivotStep c (L₁ ++ X :: L₂, R)
        (L₁ ++ G.half p (decide (p ∈ L₁.flatten)) X ::
          G.half p (!decide (p ∈ L₁.flatten)) X :: L₂, R)
  /-- split a class `X` right of the centre; neighbours go left iff `p` is right of `X` -/
  | right (L R₁ R₂ : OPart V) (X : List V) (p : V) :
      p ∉ X → p ∈ ((L ++ [c] :: R₁) ++ X :: R₂).flatten →
      PivotStep c (L, R₁ ++ X :: R₂)
        (L, R₁ ++ G.half p (decide (p ∈ R₂.flatten)) X ::
          G.half p (!decide (p ∈ R₂.flatten)) X :: R₂)

/-- The centre rule: `N̄(c) , {c} , N(c)` (vertices taken in the order of `σ`). -/
def centreInit (σ : List V) (c : V) : OPart V × OPart V :=
  ([σ.filter (fun x => x ≠ c ∧ ¬ G.adj c x)], [σ.filter (fun x => G.adj c x)])

/-! ### Basic facts about `half` -/

variable {G}

omit [DecidableEq V] in
theorem mem_half {p : V} {t : Bool} {X : List V} {x : V} :
    x ∈ G.half p t X ↔ x ∈ X ∧ (G.adj p x ↔ t = true) := by
  unfold half
  rw [List.mem_filter]
  cases t <;> by_cases h : G.adj p x <;> simp [h]

omit [DecidableEq V] in
theorem half_subset {p : V} {t : Bool} {X : List V} {x : V} (h : x ∈ G.half p t X) :
    x ∈ X := (mem_half.1 h).1

omit [DecidableEq V] in
theorem mem_iff_half {p : V} {t : Bool} {X : List V} (x : V) :
    x ∈ X ↔ x ∈ G.half p t X ∨ x ∈ G.half p (!t) X := by
  simp only [mem_half]
  cases t <;> by_cases h : G.adj p x <;> simp [h]

omit [DecidableEq V] in
theorem half_perm (p : V) (t : Bool) (X : List V) :
    (G.half p t X ++ G.half p (!t) X).Perm X := by
  have : G.half p (!t) X = X.filter (fun x => !(decide (G.adj p x) == t)) := by
    unfold half
    apply List.filter_congr
    intro x _
    cases t <;> by_cases h : G.adj p x <;> simp [h]
  rw [this]; exact List.filter_append_perm _ _

/-! ### Generic splitting lemmas -/

section Split

variable {Pre Post : OPart V} {X : List V} {p c : V} {t : Bool}

omit [DecidableEq V] in
theorem nodup_split (h : (Pre ++ X :: Post).flatten.Nodup) :
    (Pre ++ G.half p t X :: G.half p (!t) X :: Post).flatten.Nodup := by
  refine (List.Perm.nodup_iff ?_).2 h
  simp only [List.flatten_append, List.flatten_cons]
  apply List.Perm.append_left
  rw [← List.append_assoc]
  exact List.Perm.append_right _ (half_perm p t X)

omit [DecidableEq V] in
/-- A class `X` not overlapping a module `M ∌ p`, split by `p`, does not overlap `M`. -/
theorem not_overlap_half {M : VSet V} (hM : G.IsModule M) (hpX : p ∉ X)
    (hMX : ¬ VSet.Overlap M (fun v => v ∈ X)) (s : Bool) :
    ¬ VSet.Overlap M (fun v => v ∈ G.half p s X) := by
  rintro ⟨⟨x, hxM, hxY⟩, ⟨y, hyM, hyY⟩, ⟨z, hzY, hzM⟩⟩
  rcases VSet.not_overlap_iff.1 hMX with hs | hs | hs
  · have hyX : y ∈ X := hs y hyM
    have hpM : ¬ M p := fun h => hpX (hs p h)
    have hxy := hM hxM hyM hpM
    have hx := (mem_half.1 hxY).2
    have hy : ¬ (G.adj p y ↔ s = true) := fun h => hyY (mem_half.2 ⟨hyX, h⟩)
    apply hy
    rw [← hx]
    exact ⟨fun h => G.symm (hxy.2 (G.symm h)), fun h => G.symm (hxy.1 (G.symm h))⟩
  · exact hzM (hs z (half_subset hzY))
  · exact hs x hxM (half_subset hxY)

omit [DecidableEq V] in
theorem noOverlap_split (hpX : p ∉ X) (h : G.NoOverlap c (Pre ++ X :: Post)) :
    G.NoOverlap c (Pre ++ G.half p t X :: G.half p (!t) X :: Post) := by
  intro M hM hc Y hY
  simp only [List.mem_append, List.mem_cons] at hY
  rcases hY with hY | rfl | rfl | hY
  · exact h M hM hc Y (by simp [hY])
  · exact not_overlap_half hM.1 hpX (h M hM hc X (by simp)) _
  · exact not_overlap_half hM.1 hpX (h M hM hc X (by simp)) _
  · exact h M hM hc Y (by simp [hY])

omit [DecidableEq V] [DecidableRel G.adj] in
/-- A strong module avoiding `c` that meets `X` but does not contain it lies in `X`. -/
theorem subset_of_noOverlap (h : G.NoOverlap c (Pre ++ X :: Post)) {M : VSet V}
    (hM : G.IsStrong M) (hc : ¬ M c) (h1 : ∃ x, M x ∧ x ∈ X) (h2 : ∃ y, ¬ M y ∧ y ∈ X) :
    ∀ m, M m → m ∈ X := by
  rcases VSet.not_overlap_iff.1 (h M hM hc X (by simp)) with hs | hs | hs
  · exact hs
  · obtain ⟨y, hy, hyX⟩ := h2; exact (hy (hs y hyX)).elim
  · obtain ⟨x, hx, hxX⟩ := h1; exact (hs x hx hxX).elim

/-- Generic MFPO preservation: it suffices to treat a strong module `A ∋ c`
against a strong module `B` contained in the split class. -/
theorem mfpo_split (hnd : (Pre ++ X :: Post).flatten.Nodup) (hpX : p ∉ X)
    (hJ : G.NoOverlap c (Pre ++ X :: Post)) (hM : G.IsMFPO (Pre ++ X :: Post))
    (hcase : ∀ A B, G.IsStrong A → G.IsStrong B → VSet.Disjoint A B → A c →
      (∀ b, B b → b ∈ X) → ¬ Crosses (Pre ++ G.half p t X :: G.half p (!t) X :: Post) A B) :
    G.IsMFPO (Pre ++ G.half p t X :: G.half p (!t) X :: Post) := by
  intro A B hA hB hAB hcr
  have hsplit := fun {x y : V} (h : Before (Pre ++ G.half p t X :: G.half p (!t) X :: Post) x y) =>
    before_of_split (A := Pre) (B := Post) (mem_iff_half (G := G) (p := p) (t := t)) h
  -- if one of the sets avoids `X`, every comparison is old
  have allOld : (¬ ∃ a, A a ∧ a ∈ X) ∨ (¬ ∃ b, B b ∧ b ∈ X) → False := by
    intro hno
    obtain ⟨⟨a1, b1, ha1, hb1, h1⟩, ⟨a2, b2, ha2, hb2, h2⟩⟩ := hcr
    apply hM A B hA hB hAB
    refine ⟨⟨a1, b1, ha1, hb1, ?_⟩, ⟨a2, b2, ha2, hb2, ?_⟩⟩
    · rcases hsplit h1 with h | ⟨hx, hy⟩
      · exact h
      · rcases hno with hno | hno
        · exact (hno ⟨a1, ha1, half_subset hx⟩).elim
        · exact (hno ⟨b1, hb1, half_subset hy⟩).elim
    · rcases hsplit h2 with h | ⟨hx, hy⟩
      · exact h
      · rcases hno with hno | hno
        · exact (hno ⟨a2, ha2, half_subset hy⟩).elim
        · exact (hno ⟨b2, hb2, half_subset hx⟩).elim
  by_cases hAX : ∃ a, A a ∧ a ∈ X
  · by_cases hBX : ∃ b, B b ∧ b ∈ X
    · obtain ⟨a0, ha0, ha0X⟩ := hAX
      obtain ⟨b0, hb0, hb0X⟩ := hBX
      by_cases hcA : A c
      · refine hcase A B hA hB hAB hcA ?_ hcr
        exact subset_of_noOverlap hJ hB (fun h => hAB c hcA h) ⟨b0, hb0, hb0X⟩
          ⟨a0, fun h => hAB a0 ha0 h, ha0X⟩
      · by_cases hcB : B c
        · refine hcase B A hB hA (fun x hb ha => hAB x ha hb) hcB ?_ hcr.symm
          exact subset_of_noOverlap hJ hA hcA ⟨a0, ha0, ha0X⟩
            ⟨b0, fun h => hAB b0 h hb0, hb0X⟩
        · -- both modules lie inside `X`
          have hAs := subset_of_noOverlap hJ hA hcA ⟨a0, ha0, ha0X⟩
            ⟨b0, fun h => hAB b0 h hb0, hb0X⟩
          have hBs := subset_of_noOverlap hJ hB hcB ⟨b0, hb0, hb0X⟩
            ⟨a0, fun h => hAB a0 ha0 h, ha0X⟩
          have noOld : ∀ x y, x ∈ X → y ∈ X → ¬ Before (Pre ++ X :: Post) x y := by
            intro x y hx hy ⟨_, _, hlt⟩
            rw [(pos_regions hnd).2.1 x hx, (pos_regions hnd).2.1 y hy] at hlt
            exact Nat.lt_irrefl _ hlt
          obtain ⟨⟨a1, b1, ha1, hb1, h1⟩, ⟨a2, b2, ha2, hb2, h2⟩⟩ := hcr
          rcases hsplit h1 with h1 | ⟨ha1', _⟩
          · exact noOld _ _ (hAs _ ha1) (hBs _ hb1) h1
          rcases hsplit h2 with h2 | ⟨_, ha2'⟩
          · exact noOld _ _ (hBs _ hb2) (hAs _ ha2) h2
          have hpA : ¬ A p := fun h => hpX (hAs p h)
          have hm := hA.1 ha1 ha2 hpA
          have e1 := (mem_half.1 ha1').2
          have e2 := (mem_half.1 ha2').2
          have hsym : G.adj p a1 ↔ G.adj p a2 :=
            ⟨fun h => G.symm (hm.1 (G.symm h)), fun h => G.symm (hm.2 (G.symm h))⟩
          cases t <;> simp only [Bool.not_false, Bool.not_true] at e1 e2 <;>
            simp_all
    · exact allOld (Or.inr hBX)
  · exact allOld (Or.inl hAX)

end Split

/-! ### The two cases of the pivot rule -/

omit [DecidableEq V] in
theorem single_disjoint {A : VSet V} {p : V} (h : ¬ A p) : VSet.Disjoint A (VSet.single p) :=
  fun x hx hxp => h (by have e : x = p := hxp; subst e; exact hx)

/-- Pivot step on a class left of the centre. -/
theorem hcase_left {L₁ L₂ R : OPart V} {X : List V} {p c : V}
    (hnd : (L₁ ++ X :: (L₂ ++ [c] :: R)).flatten.Nodup)
    (hleft : ∀ Y ∈ L₁ ++ X :: L₂, ∀ y ∈ Y, ¬ G.adj c y)
    (hright : ∀ Y ∈ R, ∀ y ∈ Y, G.adj c y)
    (hM : G.IsMFPO (L₁ ++ X :: (L₂ ++ [c] :: R)))
    (hp : p ∈ (L₁ ++ X :: (L₂ ++ [c] :: R)).flatten) (hpX : p ∉ X) :
    ∀ A B, G.IsStrong A → G.IsStrong B → VSet.Disjoint A B → A c → (∀ b, B b → b ∈ X) →
      ¬ Crosses (L₁ ++ G.half p (decide (p ∈ L₁.flatten)) X ::
        G.half p (!decide (p ∈ L₁.flatten)) X :: (L₂ ++ [c] :: R)) A B := by
  intro A B hA hB hAB hcA hBX hcr
  have hreg := pos_regions hnd
  have hP2 : L₁ ++ X :: (L₂ ++ [c] :: R) = (L₁ ++ X :: L₂) ++ [c] :: R := by simp
  have hnd2 := hnd; rw [hP2] at hnd2
  have hreg2 := pos_regions hnd2
  have hcPost : c ∈ (L₂ ++ [c] :: R).flatten := by simp
  have hcP : c ∈ (L₁ ++ X :: (L₂ ++ [c] :: R)).flatten := mem_flatten_split.2 (Or.inr (Or.inr hcPost))
  have memX : ∀ x, x ∈ X → x ∈ (L₁ ++ X :: (L₂ ++ [c] :: R)).flatten :=
    fun x hx => mem_flatten_split.2 (Or.inr (Or.inl hx))
  obtain ⟨⟨a1, b1, ha1, hb1, h1⟩, ⟨a2, b2, ha2, hb2, _⟩⟩ := hcr
  -- old order: B (inside X) is before c ∈ A, hence no old A-before-B
  have hb2c : Before (L₁ ++ X :: (L₂ ++ [c] :: R)) b2 c :=
    ⟨memX b2 (hBX b2 hb2), hcP, by
      rw [hreg.2.1 b2 (hBX b2 hb2)]; exact hreg.2.2 c hcPost⟩
  have noOldAB : ∀ a b, A a → B b → ¬ Before (L₁ ++ X :: (L₂ ++ [c] :: R)) a b :=
    fun a b ha hb h => hM A B hA hB hAB ⟨⟨a, b, ha, hb, h⟩, ⟨c, b2, hcA, hb2, hb2c⟩⟩
  rcases before_of_split (mem_iff_half (G := G) (p := p) (t := decide (p ∈ L₁.flatten))) h1
    with h1 | ⟨ha1', hb1'⟩
  · exact noOldAB a1 b1 ha1 hb1 h1
  have ha1X := half_subset ha1'
  have hb1X := hBX b1 hb1
  have e1 := (mem_half.1 ha1').2
  have e2 := (mem_half.1 hb1').2
  have hcb1 : ¬ G.adj c b1 := hleft X (by simp) b1 hb1X
  by_cases hpA : A p
  · -- `b1 ∉ A` sees `p` and `c` alike
    have hb1A : ¬ A b1 := fun h => hAB b1 h hb1
    have hm := hA.1 hpA hcA hb1A
    have hpb1 : ¬ G.adj p b1 := fun h => hcb1 (hm.1 h)
    have hpL : p ∈ L₁.flatten := by
      by_cases hpL : p ∈ L₁.flatten
      · exact hpL
      · simp only [hpL, decide_false, Bool.not_false] at e2
        exact (hpb1 (e2.2 trivial)).elim
    exact noOldAB p b1 hpA hb1 ⟨hp, memX b1 hb1X, by
      rw [hreg.2.1 b1 hb1X]; exact hreg.1 p hpL⟩
  · have hm := hA.1 ha1 hcA hpA
    by_cases hpL : p ∈ L₁.flatten
    · simp only [hpL, decide_true] at e1
      have hpa1 : G.adj p a1 := e1.2 trivial
      have hcp : G.adj c p := hm.1 (G.symm hpa1)
      rcases List.mem_flatten.1 hpL with ⟨Y, hY, hpY⟩
      exact hleft Y (by simp [hY]) p hpY hcp
    · simp only [hpL, decide_false, Bool.not_false] at e1 e2
      have hpa1 : ¬ G.adj p a1 := fun h => by simpa using e1.1 h
      have hcp : ¬ G.adj c p := fun h => hpa1 (G.symm (hm.2 h))
      -- locate `p`
      rcases mem_flatten_split.1 hp with h | h | h
      · exact hpL h
      · exact hpX h
      · rcases mem_flatten_split.1 (show p ∈ ([] ++ L₂ ++ [c] :: R).flatten by simpa using h)
          with h' | h' | h'
        · -- `p ∈ L₂`: then `a1 < p < c` and `A`, `{p}` cross
          have hpL₂ : p ∈ L₂.flatten := by simpa using h'
          apply hM A (VSet.single p) hA (G.isStrong_single p) (single_disjoint hpA)
          refine ⟨⟨a1, p, ha1, rfl, memX a1 ha1X, hp, ?_⟩, ⟨c, p, hcA, rfl, hp, hcP, ?_⟩⟩
          · rw [hreg.2.1 a1 ha1X]
            exact hreg.2.2 p (by simp [hpL₂])
          · rw [hP2, hreg2.2.1 c (by simp)]
            exact hreg2.1 p (by simp [hpL₂])
        · have : p = c := by simpa using h'
          exact hpA (this ▸ hcA)
        · rcases List.mem_flatten.1 h' with ⟨Y, hY, hpY⟩
          exact hcp (hright Y hY p hpY)

/-- Pivot step on a class right of the centre. -/
theorem hcase_right {L R₁ R₂ : OPart V} {X : List V} {p c : V}
    (hnd : ((L ++ [c] :: R₁) ++ X :: R₂).flatten.Nodup)
    (hleft : ∀ Y ∈ L, ∀ y ∈ Y, ¬ G.adj c y)
    (hright : ∀ Y ∈ R₁ ++ X :: R₂, ∀ y ∈ Y, G.adj c y)
    (hM : G.IsMFPO ((L ++ [c] :: R₁) ++ X :: R₂))
    (hp : p ∈ ((L ++ [c] :: R₁) ++ X :: R₂).flatten) (hpX : p ∉ X) :
    ∀ A B, G.IsStrong A → G.IsStrong B → VSet.Disjoint A B → A c → (∀ b, B b → b ∈ X) →
      ¬ Crosses ((L ++ [c] :: R₁) ++ G.half p (decide (p ∈ R₂.flatten)) X ::
        G.half p (!decide (p ∈ R₂.flatten)) X :: R₂) A B := by
  intro A B hA hB hAB hcA hBX hcr
  have hreg := pos_regions hnd
  have hP2 : (L ++ [c] :: R₁) ++ X :: R₂ = L ++ [c] :: (R₁ ++ X :: R₂) := by simp
  have hnd2 := hnd; rw [hP2] at hnd2
  have hreg2 := pos_regions hnd2
  have hcPre : c ∈ (L ++ [c] :: R₁).flatten := by simp
  have hcP : c ∈ ((L ++ [c] :: R₁) ++ X :: R₂).flatten :=
    mem_flatten_split.2 (Or.inl hcPre)
  have memX : ∀ x, x ∈ X → x ∈ ((L ++ [c] :: R₁) ++ X :: R₂).flatten :=
    fun x hx => mem_flatten_split.2 (Or.inr (Or.inl hx))
  obtain ⟨⟨a1, b1, ha1, hb1, _⟩, ⟨a2, b2, ha2, hb2, h2⟩⟩ := hcr
  -- old order: c ∈ A is before B (inside X), hence no old B-before-A
  have hcb1 : Before ((L ++ [c] :: R₁) ++ X :: R₂) c b1 :=
    ⟨hcP, memX b1 (hBX b1 hb1), by
      rw [hreg.2.1 b1 (hBX b1 hb1)]; exact hreg.1 c hcPre⟩
  have noOldBA : ∀ a b, A a → B b → ¬ Before ((L ++ [c] :: R₁) ++ X :: R₂) b a :=
    fun a b ha hb h => hM A B hA hB hAB ⟨⟨c, b1, hcA, hb1, hcb1⟩, ⟨a, b, ha, hb, h⟩⟩
  rcases before_of_split (mem_iff_half (G := G) (p := p) (t := decide (p ∈ R₂.flatten))) h2
    with h2 | ⟨hb2', ha2'⟩
  · exact noOldBA a2 b2 ha2 hb2 h2
  have ha2X := half_subset ha2'
  have hb2X := hBX b2 hb2
  have e1 := (mem_half.1 hb2').2
  have e2 := (mem_half.1 ha2').2
  have hcb2 : G.adj c b2 := hright X (by simp) b2 hb2X
  by_cases hpA : A p
  · have hb2A : ¬ A b2 := fun h => hAB b2 h hb2
    have hm := hA.1 hpA hcA hb2A
    have hpb2 : G.adj p b2 := hm.2 hcb2
    have hpR : p ∈ R₂.flatten := by
      by_cases hpR : p ∈ R₂.flatten
      · exact hpR
      · simp only [hpR, decide_false] at e1
        exact absurd (e1.1 hpb2) (by simp)
    exact noOldBA p b2 hpA hb2 ⟨memX b2 hb2X, hp, by
      rw [hreg.2.1 b2 hb2X]; exact hreg.2.2 p hpR⟩
  · have hm := hA.1 ha2 hcA hpA
    by_cases hpR : p ∈ R₂.flatten
    · simp only [hpR, decide_true, Bool.not_true] at e2
      have hpa2 : ¬ G.adj p a2 := fun h => by simpa using e2.1 h
      rcases List.mem_flatten.1 hpR with ⟨Y, hY, hpY⟩
      have hcp : G.adj c p := hright Y (by simp [hY]) p hpY
      exact hpa2 (G.symm (hm.2 hcp))
    · simp only [hpR, decide_false, Bool.not_false] at e2
      have hpa2 : G.adj p a2 := e2.2 trivial
      have hcp : G.adj c p := hm.1 (G.symm hpa2)
      rcases mem_flatten_split.1 hp with h | h | h
      · rcases mem_flatten_split.1 h with h' | h' | h'
        · rcases List.mem_flatten.1 h' with ⟨Y, hY, hpY⟩
          exact hleft Y hY p hpY hcp
        · have : p = c := by simpa using h'
          exact hpA (this ▸ hcA)
        · -- `p ∈ R₁`: then `c < p < a2` and `A`, `{p}` cross
          apply hM A (VSet.single p) hA (G.isStrong_single p) (single_disjoint hpA)
          refine ⟨⟨c, p, hcA, rfl, hcP, hp, ?_⟩, ⟨a2, p, ha2, rfl, hp, memX a2 ha2X, ?_⟩⟩
          · rw [hP2, hreg2.2.1 c (by simp)]
            exact hreg2.2.2 p (by simp [h'])
          · rw [hreg.2.1 a2 ha2X]
            exact hreg.1 p h
      · exact hpX h
      · exact hpR h


/-! ### The centre rule establishes the invariant -/

omit [DecidableEq V] [DecidableRel G.adj] in
/-- A module avoiding `c` is seen uniformly by `c`. -/
theorem IsModule.adj_iff_of_not_mem {M : VSet V} (hM : G.IsModule M) {c x y : V}
    (hc : ¬ M c) (hx : M x) (hy : M y) : G.adj c x ↔ G.adj c y := by
  have h := hM hx hy hc
  exact ⟨fun h' => G.symm (h.1 (G.symm h')), fun h' => G.symm (h.2 (G.symm h'))⟩

theorem pos_centreInit {σ : List V} {c x : V} (hx : x ∈ σ) :
    pos ((G.centreInit σ c).1 ++ [c] :: (G.centreInit σ c).2) x =
      if x = c then 1 else if G.adj c x then 2 else 0 := by
  by_cases hxc : x = c
  · subst hxc; simp [centreInit, pos]
  · by_cases ha : G.adj c x <;> simp [centreInit, pos, List.mem_filter, hx, hxc, ha]

/-- **The centre rule produces a partition satisfying the invariant.** -/
theorem centredInv_init {σ : List V} (hσ : IsPerm σ) (c : V) :
    G.CentredInv c (G.centreInit σ c).1 (G.centreInit σ c).2 := by
  have hmem : ∀ x, x ∈ (G.centreInit σ c).1 ++ [c] :: (G.centreInit σ c).2 →
      x = σ.filter (fun x => x ≠ c ∧ ¬ G.adj c x) ∨ x = [c] ∨
        x = σ.filter (fun x => G.adj c x) := by
    intro x hx
    simp only [centreInit, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    exact hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- no repeated vertex
    simp only [centreInit, List.cons_append, List.nil_append,
      List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [List.nodup_append, List.nodup_cons]
    refine ⟨hσ.1.filter _, ⟨?_, hσ.1.filter _⟩, ?_⟩
    · intro h; simp [List.mem_filter, G.loopless] at h
    · intro a ha b hb
      simp only [List.mem_filter, decide_eq_true_eq, List.mem_cons] at ha hb
      rcases hb with rfl | ⟨_, hb⟩
      · exact ha.2.1
      · rintro rfl; exact ha.2.2 hb
  · intro X hX x hx
    simp only [centreInit, List.mem_singleton] at hX
    subst hX
    simp only [List.mem_filter, decide_eq_true_eq] at hx
    exact hx.2.2
  · intro X hX x hx
    simp only [centreInit, List.mem_singleton] at hX
    subst hX
    exact (List.mem_filter.1 hx).2 |> of_decide_eq_true
  · intro M hM hc X hX ⟨⟨x, hxM, hxX⟩, ⟨y, hyM, hyX⟩, _⟩
    have hyc : y ≠ c := fun e => hc (e ▸ hyM)
    have huni := hM.1.adj_iff_of_not_mem hc hxM hyM
    rcases hmem X hX with rfl | rfl | rfl
    · simp only [List.mem_filter, decide_eq_true_eq] at hxX hyX
      exact hyX ⟨hσ.2 y, hyc, fun h => hxX.2.2 (huni.2 h)⟩
    · simp only [List.mem_singleton] at hxX; exact hc (hxX ▸ hxM)
    · simp only [List.mem_filter, decide_eq_true_eq] at hxX hyX
      exact hyX ⟨hσ.2 y, huni.1 hxX.2⟩
  · -- MFPO
    intro A B hA hB hAB ⟨⟨a1, b1, ha1, hb1, _, _, h1⟩, ⟨a2, b2, ha2, hb2, _, _, h2⟩⟩
    rw [pos_centreInit (hσ.2 _), pos_centreInit (hσ.2 _)] at h1 h2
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

/-! ### Main theorems -/

/-- **The pivot rule preserves the refinement invariant.** -/
theorem CentredInv.step {c : V} {L R L' R' : OPart V} (h : G.CentredInv c L R)
    (hs : G.PivotStep c (L, R) (L', R')) : G.CentredInv c L' R' := by
  cases hs with
  | left L₁ L₂ R X p hpX hp =>
    have e : L₁ ++ X :: L₂ ++ [c] :: R = L₁ ++ X :: (L₂ ++ [c] :: R) := by simp
    have e' : ∀ X₁ X₂ : List V, L₁ ++ X₁ :: X₂ :: L₂ ++ [c] :: R =
        L₁ ++ X₁ :: X₂ :: (L₂ ++ [c] :: R) := by simp
    obtain ⟨hnd, hl, hr, hJ, hM⟩ := h
    rw [e] at hnd hJ hM
    refine ⟨?_, ?_, hr, ?_, ?_⟩
    · rw [e']; exact nodup_split hnd
    · intro Y hY y hy
      simp only [List.mem_append, List.mem_cons] at hY
      rcases hY with hY | rfl | rfl | hY
      · exact hl Y (by simp [hY]) y hy
      · exact hl X (by simp) y (half_subset hy)
      · exact hl X (by simp) y (half_subset hy)
      · exact hl Y (by simp [hY]) y hy
    · rw [e']; exact noOverlap_split hpX hJ
    · rw [e']
      exact mfpo_split hnd hpX hJ hM
        (hcase_left hnd (fun Y hY => hl Y hY) hr hM hp hpX)
  | right L R₁ R₂ X p hpX hp =>
    have e : L ++ [c] :: (R₁ ++ X :: R₂) = (L ++ [c] :: R₁) ++ X :: R₂ := by simp
    have e' : ∀ X₁ X₂ : List V, L ++ [c] :: (R₁ ++ X₁ :: X₂ :: R₂) =
        (L ++ [c] :: R₁) ++ X₁ :: X₂ :: R₂ := by simp
    obtain ⟨hnd, hl, hr, hJ, hM⟩ := h
    rw [e] at hnd hJ hM
    refine ⟨?_, hl, ?_, ?_, ?_⟩
    · rw [e']; exact nodup_split hnd
    · intro Y hY y hy
      simp only [List.mem_append, List.mem_cons] at hY
      rcases hY with hY | rfl | rfl | hY
      · exact hr Y (by simp [hY]) y hy
      · exact hr X (by simp) y (half_subset hy)
      · exact hr X (by simp) y (half_subset hy)
      · exact hr Y (by simp [hY]) y hy
    · rw [e']; exact noOverlap_split hpX hJ
    · rw [e']
      exact mfpo_split hnd hpX hJ hM
        (hcase_right hnd hl (fun Y hY => hr Y hY) hM hp hpX)

/-- Any number of pivot steps preserve the invariant. -/
theorem CentredInv.steps {c : V} {s s' : OPart V × OPart V}
    (h : G.CentredInv c s.1 s.2) (hs : Star (G.PivotStep c) s s') :
    G.CentredInv c s'.1 s'.2 := by
  induction hs with
  | refl => exact h
  | tail _ hstep ih => exact ih.step hstep

/-! ### A totally refined MFPO partition is a factorizing permutation -/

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
/-- A set that is *convex* in a list (no member after a non-member that follows
a member) and contained in it is an interval of it. -/
theorem isInterval_of_convex (σ : List V) (M : VSet V) (hsub : ∀ v, M v → v ∈ σ)
    (hconv : ∀ l₁ l₂ l₃ x y z, σ = l₁ ++ x :: (l₂ ++ y :: l₃) → M x → ¬ M y → z ∈ l₃ → ¬ M z) :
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
        -- then `r` starts with `h0 ∉ M`, impossible for a `dropWhile (¬ M)`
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

omit [DecidableEq V] in
theorem flatten_map_singleton : ∀ l : List V, (l.map fun v => [v]).flatten = l
  | [] => rfl
  | a :: l => by simp [flatten_map_singleton l]

omit [DecidableEq V] in
theorem eq_map_singleton : ∀ {P : OPart V}, (∀ X ∈ P, ∃ x, X = [x]) →
    P = P.flatten.map fun v => [v]
  | [], _ => rfl
  | X :: P, h => by
    obtain ⟨x, rfl⟩ := h X (by simp)
    have := eq_map_singleton (P := P) (fun Y hY => h Y (by simp [hY]))
    simp only [List.flatten_cons, List.singleton_append, List.map_cons]
    exact congrArg _ this

omit [DecidableRel G.adj] in
/-- **An MFPO ordered partition into singletons is a factorizing permutation.**
(Proposition 1 of SWAT 2004, the direction used by the algorithm.) -/
theorem IsMFPO.isFactorizing {P : OPart V} (hM : G.IsMFPO P)
    (hsing : ∀ X ∈ P, ∃ x, X = [x]) (hperm : IsPerm P.flatten) :
    G.IsFactorizing P.flatten := by
  refine ⟨hperm, fun M hMs => isInterval_of_convex _ M (fun v _ => hperm.2 v) ?_⟩
  intro l₁ l₂ l₃ x y z hσ hx hy hz hzM
  have hP := eq_map_singleton hsing
  rw [hσ] at hP
  simp only [List.map_append, List.map_cons] at hP
  have hP1 : P = l₁.map (fun v => [v]) ++ [x] :: (l₂.map (fun v => [v]) ++ [y] ::
      l₃.map (fun v => [v])) := hP
  have hP2 : P = (l₁.map (fun v => [v]) ++ [x] :: l₂.map (fun v => [v])) ++ [y] ::
      l₃.map (fun v => [v]) := by rw [hP]; simp
  have hnd1 := hperm.1; rw [hP1] at hnd1
  have hnd2 := hperm.1; rw [hP2] at hnd2
  have r1 := pos_regions hnd1
  have r2 := pos_regions hnd2
  have hyF : y ∈ P.flatten := hperm.2 y
  apply hM M (VSet.single y) hMs (G.isStrong_single y) (single_disjoint hy)
  refine ⟨⟨x, y, hx, rfl, hperm.2 x, hyF, ?_⟩, ⟨z, y, hzM, rfl, hyF, hperm.2 z, ?_⟩⟩
  · rw [hP1, r1.2.1 x (by simp)]
    exact r1.2.2 y (by simp [flatten_map_singleton])
  · rw [hP2, r2.2.1 y (by simp)]
    exact r2.2.2 z (by simp [flatten_map_singleton, hz])

end Final

end Graph

end ModularDecomposition
