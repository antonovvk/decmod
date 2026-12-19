import ModularDecomposition.Strong

/-!
# Connectivity inside a vertex set

`G.Reach S x y`: there is a path from `x` to `y` using only vertices of `S`.

Main results

* `comp_isStrong`: a connected component of a strong module is a strong module;
* `not_connected_of_overlap`: if two overlapping modules cover `S`, then `G[S]` or
  its complement is disconnected;
* `card_lt`, `exists_minimal_strong`: finiteness tools (counting along a list of all
  vertices), used to pick minimal strong modules.
-/

namespace ModularDecomposition

universe u

open VSet

namespace Graph

variable {V : Type u} (G : Graph V)

/-- A path from `x` to `y` inside `S`. -/
inductive Reach (S : VSet V) : V → V → Prop
  | refl {x : V} : S x → Reach S x x
  | step {x y z : V} : Reach S x y → S z → G.adj y z → Reach S x z

/-- `G[S]` is connected. -/
def Connected (S : VSet V) : Prop := ∀ x y, S x → S y → G.Reach S x y

/-- The connected component of `x` in `G[S]`. -/
def comp (S : VSet V) (x : V) : VSet V := fun y => G.Reach S x y

variable {G}

theorem Reach.mem_left {S : VSet V} {x y : V} (h : G.Reach S x y) : S x := by
  induction h with
  | refl hx => exact hx
  | step _ _ _ ih => exact ih

theorem Reach.mem_right {S : VSet V} {x y : V} (h : G.Reach S x y) : S y := by
  cases h with
  | refl hx => exact hx
  | step _ hz _ => exact hz

theorem Reach.trans {S : VSet V} {x y z : V} (h₁ : G.Reach S x y) (h₂ : G.Reach S y z) :
    G.Reach S x z := by
  induction h₂ with
  | refl _ => exact h₁
  | step _ hz hyz ih => exact Reach.step ih hz hyz

theorem Reach.single {S : VSet V} {x y : V} (hx : S x) (hy : S y) (h : G.adj x y) :
    G.Reach S x y :=
  Reach.step (Reach.refl hx) hy h

theorem Reach.symm {S : VSet V} {x y : V} (h : G.Reach S x y) : G.Reach S y x := by
  induction h with
  | refl hx => exact Reach.refl hx
  | step hxy hz hyz ih =>
    exact (Reach.single hz hxy.mem_right (G.symm hyz)).trans ih

/-- Leaving a set `W` along a path: there is an edge from `W` to its outside. -/
theorem Reach.exists_boundary {S W : VSet V} {x z : V} (h : G.Reach S x z) (hx : W x)
    (hz : ¬ W z) : ∃ u v, G.Reach S x u ∧ G.Reach S x v ∧ W u ∧ ¬ W v ∧ G.adj u v := by
  induction h with
  | refl _ => exact (hz hx).elim
  | @step y z' hxy hz' hyz ih =>
    by_cases hy : W y
    · exact ⟨y, z', hxy, Reach.step hxy hz' hyz, hy, hz, hyz⟩
    · exact ih hy

/-- If no edge joins `X` and `Y`, which cover `S`, a path starting in `X` stays in `X`. -/
theorem Reach.stays {S X Y : VSet V} (hcov : ∀ v, S v → X v ∨ Y v)
    (hno : ∀ a b, X a → Y b → ¬ G.adj a b) {x y : V}
    (h : G.Reach S x y) (hx : X x) : X y := by
  induction h with
  | refl _ => exact hx
  | @step y z _ hz hyz ih =>
    rcases hcov z hz with h | h
    · exact h
    · exact (hno y z ih h hyz).elim

/-! ### Components -/

theorem mem_comp_self {S : VSet V} {x : V} (hx : S x) : G.comp S x x := Reach.refl hx

theorem comp_subset {S : VSet V} {x : V} : VSet.Subset (G.comp S x) S :=
  fun _ h => Reach.mem_right h

/-- No edge leaves a component inside `S`. -/
theorem comp_no_edge {S : VSet V} {x a z : V} (ha : G.comp S x a) (hz : S z)
    (hzc : ¬ G.comp S x z) : ¬ G.adj a z :=
  fun h => hzc (Reach.step ha hz h)

/-- A component of a module is a module. -/
theorem comp_isModule {S : VSet V} (hS : G.IsModule S) (x : V) :
    G.IsModule (G.comp S x) := by
  intro a b z ha hb hz
  by_cases hzS : S z
  · exact ⟨fun h => (comp_no_edge ha hzS hz h).elim,
           fun h => (comp_no_edge hb hzS hz h).elim⟩
  · exact hS (comp_subset a ha) (comp_subset b hb) hzS

/-- **A connected component of a strong module is a strong module.** -/
theorem comp_isStrong {S : VSet V} (hS : G.IsStrong S) (x : V) :
    G.IsStrong (G.comp S x) := by
  refine ⟨comp_isModule hS.1 x, fun W hW ⟨⟨a, ha, haW⟩, ⟨b, hb, hbW⟩, ⟨y, hyW, hyC⟩⟩ => ?_⟩
  rcases VSet.not_overlap_iff.1 (hS.2 W hW) with hs | hs | hs
  · exact hbW (hs b (comp_subset b hb))
  · -- `W ⊆ S`: leave `W` along a path from `a` to `b`
    have hab : G.Reach S a b := ha.symm.trans hb
    obtain ⟨u, v, hau, hav, huW, hvW, huv⟩ := hab.exists_boundary haW hbW
    have hyv : G.adj y v := (hW huW hyW hvW).1 huv
    exact hyC ((ha.trans hav).step (hs y hyW) (G.symm hyv))
  · exact hs a (comp_subset a ha) haW

/-- Components of different vertices are equal or disjoint. -/
theorem comp_eq_of_mem {S : VSet V} {x y : V} (h : G.comp S x y) :
    VSet.Eqv (G.comp S y) (G.comp S x) :=
  fun _ => ⟨fun hv => h.trans hv, fun hv => h.symm.trans hv⟩

/-! ### Overlapping modules covering `S` -/

/-- If no edge joins the disjoint nonempty parts `X` and `Y` of `S`, `G[S]` is not
connected. -/
theorem not_connected_of_no_edges {S X Y : VSet V} (hcov : ∀ v, S v → X v ∨ Y v)
    (hno : ∀ a b, X a → Y b → ¬ G.adj a b) (hXY : ∀ a, X a → ¬ Y a) {x y : V}
    (hxS : S x) (hx : X x) (hyS : S y) (hy : Y y) : ¬ G.Connected S :=
  fun hc => hXY y ((hc x y hxS hyS).stays hcov hno hx) hy

/-- **Two overlapping modules covering `S` make `G[S]` or its complement
disconnected.** -/
theorem not_connected_of_overlap {S A B : VSet V} (hA : G.IsModule A) (hB : G.IsModule B)
    (hov : VSet.Overlap A B) (hS : ∀ v, S v ↔ A v ∨ B v) :
    ¬ G.Connected S ∨ ¬ G.compl.Connected S := by
  obtain ⟨⟨w, hwA, hwB⟩, ⟨x, hxA, hxB⟩, ⟨y, hyB, hyA⟩⟩ := hov
  -- adjacency between `A \ B` and `B` is constant, equal to `adj x y`
  have key : ∀ a b, A a → ¬ B a → B b → (G.adj a b ↔ G.adj x y) := by
    intro a b haA haB hb
    have h1 : G.adj b a ↔ G.adj w a := hB hb hwB haB
    have h2 : G.adj w a ↔ G.adj y a := hB hwB hyB haB
    have h3 : G.adj a y ↔ G.adj x y := hA haA hxA hyA
    constructor
    · intro h; exact h3.1 (G.symm (h2.1 (h1.1 (G.symm h))))
    · intro h; exact G.symm (h1.2 (h2.2 (G.symm (h3.2 h))))
  have hcov : ∀ v, S v → (fun a => A a ∧ ¬ B a) v ∨ B v := by
    intro v hv
    rcases (hS v).1 hv with h | h
    · by_cases hb : B v
      · exact Or.inr hb
      · exact Or.inl ⟨h, hb⟩
    · exact Or.inr h
  have hXY : ∀ a, (fun a => A a ∧ ¬ B a) a → ¬ B a := fun _ h => h.2
  have hxS : S x := (hS x).2 (Or.inl hxA)
  have hwS : S w := (hS w).2 (Or.inl hwA)
  by_cases hxy : G.adj x y
  · right
    refine not_connected_of_no_edges (G := G.compl) hcov ?_ hXY hxS ⟨hxA, hxB⟩ hwS hwB
    intro a b ha hb h
    exact h.1 ((key a b ha.1 ha.2 hb).2 hxy)
  · left
    refine not_connected_of_no_edges hcov ?_ hXY hxS ⟨hxA, hxB⟩ hwS hwB
    intro a b ha hb h
    exact hxy ((key a b ha.1 ha.2 hb).1 h)

/-! ### Counting along a list of all vertices -/

section Count

open Classical

/-- Number of entries of `l` lying in `S`. -/
noncomputable def card (l : List V) (S : VSet V) : Nat := l.countP (fun v => decide (S v))

theorem card_le {l : List V} {S T : VSet V} (h : VSet.Subset T S) : card l T ≤ card l S := by
  induction l with
  | nil => simp [card]
  | cons a l ih =>
    simp only [card, List.countP_cons] at ih ⊢
    by_cases hT : T a
    · simp [hT, h a hT]; omega
    · by_cases hS : S a <;> simp [hT, hS] <;> omega

theorem card_lt {l : List V} (hl : ∀ v, v ∈ l) {S T : VSet V} (h : VSet.Subset T S)
    (hv : ∃ v, S v ∧ ¬ T v) : card l T < card l S := by
  obtain ⟨v, hvS, hvT⟩ := hv
  have hv := hl v
  clear hl
  induction l with
  | nil => simp at hv
  | cons a l ih =>
    simp only [card, List.countP_cons] at ih ⊢
    rcases List.mem_cons.1 hv with rfl | hv'
    · have := card_le (l := l) h
      simp only [card] at this
      simp [hvS, hvT]; omega
    · have := ih hv'
      by_cases hT : T a
      · simp [hT, h a hT]; omega
      · by_cases hS : S a <;> simp [hT, hS] <;> omega

end Count

/-- **Minimal strong module above `M`.** -/
theorem exists_minimal_strong {l : List V} (hl : ∀ v, v ∈ l) (M : VSet V) :
    ∃ S, G.IsStrong S ∧ VSet.Subset M S ∧
      ∀ T, G.IsStrong T → VSet.Subset M T → VSet.Subset T S → VSet.Subset S T := by
  -- strong induction on the size of a strong module above `M`
  have : ∀ k, ∀ S, G.IsStrong S → VSet.Subset M S → card l S ≤ k →
      ∃ S, G.IsStrong S ∧ VSet.Subset M S ∧
        ∀ T, G.IsStrong T → VSet.Subset M T → VSet.Subset T S → VSet.Subset S T := by
    intro k
    induction k with
    | zero =>
      intro S hS hMS _
      refine ⟨S, hS, hMS, fun T _ _ hTS => ?_⟩
      intro v hv
      refine Classical.byContradiction fun hT => ?_
      have := card_lt hl hTS ⟨v, hv, hT⟩
      omega
    | succ k ih =>
      intro S hS hMS hk
      by_cases hmin : ∀ T, G.IsStrong T → VSet.Subset M T → VSet.Subset T S → VSet.Subset S T
      · exact ⟨S, hS, hMS, hmin⟩
      · have : ∃ T, G.IsStrong T ∧ VSet.Subset M T ∧ VSet.Subset T S ∧
            ¬ VSet.Subset S T :=
          Classical.byContradiction fun hno => hmin fun T hT hMT hTS =>
            Classical.byContradiction fun hST => hno ⟨T, hT, hMT, hTS, hST⟩
        obtain ⟨T, hT, hMT, hTS, hST⟩ := this
        have hv : ∃ v, S v ∧ ¬ T v := Classical.byContradiction fun hno =>
          hST fun v hv => Classical.byContradiction fun hT => hno ⟨v, hv, hT⟩
        have := card_lt hl hTS hv
        exact ih T hT hMT (by omega)
  exact this _ VSet.univ G.isStrong_univ (fun _ _ => trivial) (Nat.le_refl _)

/-- **Prime case.** If `G[S]` and its complement are connected, every proper
nonempty submodule of the strong module `S` lies in a proper strong submodule. -/
theorem exists_strong_between {l : List V} (hl : ∀ v, v ∈ l) {S : VSet V}
    (hS : G.IsStrong S) (hc : G.Connected S) (hc' : G.compl.Connected S) :
    ∀ A, G.IsModule A → VSet.Subset A S → (∃ v, S v ∧ ¬ A v) → (∃ v, A v) →
      ∃ T, G.IsStrong T ∧ VSet.Subset A T ∧ VSet.Subset T S ∧ ∃ v, S v ∧ ¬ T v := by
  have : ∀ k, ∀ A, G.IsModule A → VSet.Subset A S → (∃ v, S v ∧ ¬ A v) → (∃ v, A v) →
      card l (VSet.diff S A) ≤ k →
      ∃ T, G.IsStrong T ∧ VSet.Subset A T ∧ VSet.Subset T S ∧ ∃ v, S v ∧ ¬ T v := by
    intro k
    induction k with
    | zero =>
      intro A _ _ ⟨v, hvS, hvA⟩ _ hk
      have := card_lt hl (S := VSet.diff S A) (T := VSet.empty) (fun _ h => h.elim)
        ⟨v, ⟨hvS, hvA⟩, id⟩
      omega
    | succ k ih =>
      intro A hA hAS hprop ⟨w, hw⟩ hk
      by_cases hAs : G.IsStrong A
      · exact ⟨A, hAs, fun _ h => h, hAS, hprop⟩
      · -- some module `K` overlaps `A`
        have : ∃ K, G.IsModule K ∧ VSet.Overlap A K :=
          Classical.byContradiction fun hno => hAs ⟨hA, fun K hK hov => hno ⟨K, hK, hov⟩⟩
        obtain ⟨K, hK, hov⟩ := this
        obtain ⟨⟨x, hxA, hxK⟩, ⟨y, hyA, hyK⟩, ⟨z, hzK, hzA⟩⟩ := hov
        -- `K ⊆ S` because `S` is strong
        have hKS : VSet.Subset K S := by
          rcases VSet.not_overlap_iff.1 (hS.2 K hK) with hs | hs | hs
          · exact (hyK (hs y (hAS y hyA))).elim
          · exact hs
          · exact (hs x (hAS x hxA) hxK).elim
        have hU : G.IsModule (VSet.union A K) := hA.union_of_meet hK hxA hxK
        -- `A ∪ K ≠ S`, otherwise `S` would be disconnected
        have hprop' : ∃ v, S v ∧ ¬ VSet.union A K v := by
          refine Classical.byContradiction fun hno => ?_
          have hSU : ∀ v, S v ↔ A v ∨ K v := fun v =>
            ⟨fun hv => Classical.byContradiction fun h => hno ⟨v, hv, h⟩,
             fun h => h.elim (hAS v) (hKS v)⟩
          rcases not_connected_of_overlap hA hK ⟨⟨x, hxA, hxK⟩, ⟨y, hyA, hyK⟩, ⟨z, hzK, hzA⟩⟩
            hSU with h | h
          · exact h hc
          · exact h hc'
        have hlt : card l (VSet.diff S (VSet.union A K)) < card l (VSet.diff S A) :=
          card_lt hl (fun v hv => ⟨hv.1, fun h => hv.2 (Or.inl h)⟩)
            ⟨z, ⟨hKS z hzK, hzA⟩, fun h => h.2 (Or.inr hzK)⟩
        obtain ⟨T, hT, hUT, hTS, hTp⟩ := ih (VSet.union A K) hU
          (fun v hv => hv.elim (hAS v) (hKS v)) hprop' ⟨w, Or.inl hw⟩ (by omega)
        exact ⟨T, hT, fun v hv => hUT v (Or.inl hv), hTS, hTp⟩
  intro A hA hAS hprop hne
  exact this _ A hA hAS hprop hne (Nat.le_refl _)

/-! ### Children of a strong module -/

/-- The union of two components of a module is a module. -/
theorem comp_union_isModule {S : VSet V} (hS : G.IsModule S) (x y : V) :
    G.IsModule (fun v => G.comp S x v ∨ G.comp S y v) := by
  intro a' b' z ha hb hz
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
    exact hS sa sb hzS

variable (G) in
/-- `C` is a child of `S` in the modular decomposition tree: a maximal strong
proper submodule. -/
structure IsChild (S C : VSet V) : Prop where
  strong : G.IsStrong C
  sub : VSet.Subset C S
  ne : ∃ v, C v
  proper : ∃ s, S s ∧ ¬ C s
  max : ∀ T, G.IsStrong T → VSet.Subset C T → VSet.Subset T S → (∃ s, S s ∧ ¬ T s) →
    VSet.Subset T C

theorem isChild_compl_iff {S C : VSet V} : G.compl.IsChild S C ↔ G.IsChild S C := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨(G.isStrong_compl_iff C).1 h1, h2, h3, h4,
      fun T hT => h5 T ((G.isStrong_compl_iff T).2 hT)⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨(G.isStrong_compl_iff C).2 h1, h2, h3, h4,
      fun T hT => h5 T ((G.isStrong_compl_iff T).1 hT)⟩

/-- **Disconnected case: children are the components.** -/
theorem IsChild.eqv_comp {S C : VSet V} (hS : G.IsStrong S) (hdis : ¬ G.Connected S)
    (hC : G.IsChild S C) {v : V} (hv : C v) : VSet.Eqv C (G.comp S v) := by
  have hvS : S v := hC.sub v hv
  have hK := comp_isStrong hS v
  -- the component of `v` is proper
  have hKprop : ∃ s, S s ∧ ¬ G.comp S v s := Classical.byContradiction fun hno => hdis
    fun x y hx hy =>
      have hx' : G.comp S v x := Classical.byContradiction fun h => hno ⟨x, hx, h⟩
      have hy' : G.comp S v y := Classical.byContradiction fun h => hno ⟨y, hy, h⟩
      hx'.symm.trans hy'
  -- `C ⊆ K`
  have hCK : VSet.Subset C (G.comp S v) := by
    intro c hc
    refine Classical.byContradiction fun hcK => ?_
    rcases VSet.not_overlap_iff.1 (hC.strong.2 _ hK.1) with hs | hs | hs
    · exact hcK (hs c hc)
    · -- `K ⊊ C`: a component outside `C` gives a module overlapping `C`
      obtain ⟨s, hsS, hsC⟩ := hC.proper
      have hE := comp_isStrong hS s
      have hEC : ∀ m, G.comp S s m → ¬ C m := by
        intro m hm hmC
        rcases VSet.not_overlap_iff.1 (hC.strong.2 _ hE.1) with h | h | h
        · -- `C ⊆ E`: then `E` is the component of `v`
          have hvE : G.comp S s v := h v hv
          exact hcK ((comp_eq_of_mem hvE c).2 (h c hc))
        · exact hsC (h s (mem_comp_self hsS))
        · exact h m hmC hm
      apply hC.strong.2 _ (comp_union_isModule hS.1 v s)
      exact ⟨⟨v, hv, Or.inl (mem_comp_self hvS)⟩,
        ⟨c, hc, fun h => h.elim hcK (fun h' => hEC c h' hc)⟩,
        ⟨s, Or.inr (mem_comp_self hsS), hsC⟩⟩
    · exact hs v hv (mem_comp_self hvS)
  intro x
  exact ⟨fun h => hCK x h, fun h => hC.max _ hK hCK comp_subset hKprop x h⟩

/-- In the disconnected case, no edge joins two disjoint children. -/
theorem IsChild.no_edge {S C D : VSet V} (hS : G.IsStrong S) (hdis : ¬ G.Connected S)
    (hC : G.IsChild S C) (hD : G.IsChild S D) (hCD : VSet.Disjoint C D) {x y : V}
    (hx : C x) (hy : D y) : ¬ G.adj x y := by
  intro h
  have hy' : G.comp S x y := Reach.single (hC.sub x hx) (hD.sub y hy) h
  exact hCD y ((hC.eqv_comp hS hdis hx y).2 hy') hy

/-- In the disconnected case, two children form a module together. -/
theorem IsChild.union_isModule {S C D : VSet V} (hS : G.IsStrong S) (hdis : ¬ G.Connected S)
    (hC : G.IsChild S C) (hD : G.IsChild S D) :
    G.IsModule (VSet.union C D) := by
  obtain ⟨x, hx⟩ := hC.ne
  obtain ⟨y, hy⟩ := hD.ne
  refine (comp_union_isModule hS.1 x y).congr fun v => ?_
  constructor
  · rintro (h | h)
    · exact Or.inl ((hC.eqv_comp hS hdis hx v).2 h)
    · exact Or.inr ((hD.eqv_comp hS hdis hy v).2 h)
  · rintro (h | h)
    · exact Or.inl ((hC.eqv_comp hS hdis hx v).1 h)
    · exact Or.inr ((hD.eqv_comp hS hdis hy v).1 h)

/-- Two disjoint nonempty modules covering `S` make `G[S]` or its complement
disconnected. -/
theorem not_connected_of_disjoint_cover {S C D : VSet V} (hC : G.IsModule C)
    (hD : G.IsModule D) (hCD : VSet.Disjoint C D) (hS : ∀ v, S v ↔ C v ∨ D v)
    {c0 d0 : V} (hc0 : C c0) (hd0 : D d0) :
    ¬ G.Connected S ∨ ¬ G.compl.Connected S := by
  have key : ∀ x y, C x → D y → (G.adj x y ↔ G.adj c0 d0) := by
    intro x y hx hy
    have h1 : G.adj x y ↔ G.adj c0 y := hC hx hc0 (fun h => hCD y h hy)
    have h2 : G.adj y c0 ↔ G.adj d0 c0 := hD hy hd0 (fun h => hCD c0 hc0 h)
    exact h1.trans ⟨fun h => G.symm (h2.1 (G.symm h)), fun h => G.symm (h2.2 (G.symm h))⟩
  have hcov : ∀ v, S v → C v ∨ D v := fun v hv => (hS v).1 hv
  have hXY : ∀ a, C a → ¬ D a := fun a ha hd => hCD a ha hd
  have hc0S : S c0 := (hS c0).2 (Or.inl hc0)
  have hd0S : S d0 := (hS d0).2 (Or.inr hd0)
  by_cases h : G.adj c0 d0
  · right
    exact not_connected_of_no_edges (G := G.compl) hcov
      (fun a b ha hb hab => hab.1 ((key a b ha hb).2 h)) hXY hc0S hc0 hd0S hd0
  · left
    exact not_connected_of_no_edges hcov
      (fun a b ha hb hab => h ((key a b ha hb).1 hab)) hXY hc0S hc0 hd0S hd0

/-- **Prime case: two disjoint children never form a module.** -/
theorem IsChild.union_not_module {l : List V} (hl : ∀ v, v ∈ l) {S C D : VSet V}
    (hS : G.IsStrong S) (hc : G.Connected S) (hc' : G.compl.Connected S)
    (hC : G.IsChild S C) (hD : G.IsChild S D) (hCD : VSet.Disjoint C D) :
    ¬ G.IsModule (VSet.union C D) := by
  intro hU
  obtain ⟨c0, hc0⟩ := hC.ne
  obtain ⟨d0, hd0⟩ := hD.ne
  by_cases hall : ∃ s, S s ∧ ¬ VSet.union C D s
  · obtain ⟨T, hT, hUT, hTS, hTp⟩ := exists_strong_between hl hS hc hc' _ hU
      (fun v hv => hv.elim (hC.sub v) (hD.sub v)) hall ⟨c0, Or.inl hc0⟩
    have := hC.max T hT (fun v hv => hUT v (Or.inl hv)) hTS hTp d0 (hUT d0 (Or.inr hd0))
    exact hCD d0 this hd0
  · have hcov : ∀ v, S v ↔ C v ∨ D v := fun v =>
      ⟨fun hv => Classical.byContradiction fun h => hall ⟨v, hv, h⟩,
       fun h => h.elim (hC.sub v) (hD.sub v)⟩
    rcases not_connected_of_disjoint_cover hC.strong.1 hD.strong.1 hCD hcov hc0 hd0 with h | h
    · exact h hc
    · exact h hc'

end Graph

end ModularDecomposition
