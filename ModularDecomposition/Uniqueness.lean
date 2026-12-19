import ModularDecomposition.Progress

/-!
# Uniqueness of the modular decomposition tree

`IsMDTree.unique`: two modular decomposition trees of the same graph are equal
**up to the order of children** (`Node.Equiv`): same leaves, same internal
nodes with the same labels, children matched by a permutation, recursively.

Proof outline.
* In an MD tree the node sets form a laminar family that mirrors the tree
  (`Node.laminar`); every node has a nonempty vertex set.
* The children of a node are exactly its maximal strong proper submodules
  (`IsMDTree.isChild`, `IsMDTree.child_of_isChild`), so they depend only on the
  node's vertex set.
* The label is determined by the children (series: every two children are fully
  adjacent; parallel: never adjacent; prime: both happen), so it depends only on
  the vertex set as well.
* Induction on the first tree matches equal vertex sets.
-/

namespace ModularDecomposition

open VSet

universe u

namespace Node

variable {V : Type u}

/-- Induction principle for trees with lists of children. -/
theorem induction' {P : Node V → Prop} (hl : ∀ v, P (leaf v))
    (hn : ∀ k cs, (∀ c ∈ cs, P c) → P (node k cs)) : ∀ t, P t
  | leaf v => hl v
  | node k cs => hn k cs (fun c _ => induction' hl hn c)
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem ‹c ∈ cs›
  simp only [node.sizeOf_spec]; omega

/-- Equality of trees up to the order of children. -/
inductive Equiv : Node V → Node V → Prop
  | leaf (v : V) : Equiv (leaf v) (leaf v)
  | node (k : Kind) {cs cs' : List (Node V)} (ds : List (Node V)) :
      ds.Perm cs' → (h : cs.length = ds.length) →
      (∀ i (hi : i < cs.length), Equiv cs[i] (ds[i]'(h ▸ hi))) →
      Equiv (node k cs) (node k cs')

theorem IsSubtree.inv_node {k : Kind} {cs : List (Node V)} {s : Node V}
    (h : (node k cs).IsSubtree s) : s = node k cs ∨ ∃ c ∈ cs, c.IsSubtree s := by
  cases h with
  | refl => exact Or.inl rfl
  | child hc h => exact Or.inr ⟨_, hc, h⟩

theorem IsSubtree.inv_leaf {v : V} {s : Node V} (h : (leaf v).IsSubtree s) : s = leaf v := by
  cases h with
  | refl => rfl

theorem IsSubtree.of_child {k : Kind} {cs : List (Node V)} {c : Node V} (hc : c ∈ cs) :
    (node k cs).IsSubtree c := IsSubtree.child hc (IsSubtree.refl c)

theorem leaves_subset_of_mem {k : Kind} {cs : List (Node V)} {c : Node V} (hc : c ∈ cs) {v : V}
    (hv : v ∈ c.leaves) : v ∈ (node k cs).leaves := by
  rw [leaves_node]; exact (leaves_infix_leavesList hc).subset hv

theorem IsSubtree.leaves_subset {t s : Node V} (h : t.IsSubtree s) {v : V} (hv : v ∈ s.leaves) :
    v ∈ t.leaves := h.leaves_infix.subset hv

theorem IsSubtree.nodup {t s : Node V} (h : t.IsSubtree s) (hnd : t.leaves.Nodup) :
    s.leaves.Nodup := hnd.sublist h.leaves_infix.sublist

/-- Children at different positions have disjoint leaves. -/
theorem disjoint_of_nodup : ∀ {cs : List (Node V)}, (leavesList cs).Nodup →
    ∀ (i j : Nat) (hi : i < cs.length) (hj : j < cs.length), i < j →
      ∀ v, v ∈ cs[i].leaves → v ∉ cs[j].leaves
  | [], _, _, _, hi, _, _, _, _, _ => absurd hi (by simp)
  | c :: cs, h, i, j, hi, hj, hij, v, hvi, hvj => by
    rw [leavesList_cons, List.nodup_append] at h
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hvi hvj
        have := (leaves_infix_leavesList (List.getElem_mem (l := cs) (by simp at hj; omega))).subset hvj
        exact h.2.2 v hvi v this rfl
      | succ i =>
        simp only [List.getElem_cons_succ] at hvi hvj
        exact disjoint_of_nodup h.2.1 i j (by simp at hi; omega) (by simp at hj; omega)
          (by omega) v hvi hvj

/-- Distinct children have disjoint leaves. -/
theorem disjoint_of_ne {cs : List (Node V)} (hnd : (leavesList cs).Nodup) {c d : Node V}
    (hc : c ∈ cs) (hd : d ∈ cs) (hne : c ≠ d) : ∀ v, v ∈ c.leaves → v ∉ d.leaves := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hd
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact disjoint_of_nodup hnd i j hi hj h
  · subst h; exact absurd rfl hne
  · intro v hv hv'; exact disjoint_of_nodup hnd j i hj hi h v hv' hv

/-- **Laminarity**: two subtrees whose leaves meet are nested. -/
theorem laminar : ∀ t : Node V, t.leaves.Nodup → ∀ r s, t.IsSubtree r → t.IsSubtree s →
    (∃ v, v ∈ r.leaves ∧ v ∈ s.leaves) → s.IsSubtree r ∨ r.IsSubtree s := by
  refine induction' ?_ ?_
  · intro v _ r s hr hs _
    rw [Node.IsSubtree.inv_leaf hr, Node.IsSubtree.inv_leaf hs]
    exact Or.inl (IsSubtree.refl _)
  · intro k cs ih hnd r s hr hs hv
    rcases Node.IsSubtree.inv_node hr with rfl | ⟨c, hc, hcr⟩
    · exact Or.inr hs
    rcases Node.IsSubtree.inv_node hs with rfl | ⟨d, hd, hds⟩
    · exact Or.inl hr
    by_cases hcd : c = d
    · subst hcd
      exact ih c hc ((IsSubtree.of_child (k := k) hc).nodup hnd) r s hcr hds hv
    · obtain ⟨v, hvr, hvs⟩ := hv
      rw [leaves_node] at hnd
      exact absurd (hds.leaves_subset hvs)
        (disjoint_of_ne hnd hc hd hcd v (hcr.leaves_subset hvr))

end Node

open Node

namespace Graph

variable {V : Type u} {G : Graph V}

/-! ### Structure of an MD tree -/

theorem IsMDTree.nonempty {t : Node V} (h : G.IsMDTree t) :
    ∀ s, t.IsSubtree s → ∃ v, v ∈ s.leaves := by
  refine Node.induction' ?_ ?_
  · intro v _; exact ⟨v, by simp⟩
  · intro k cs ih hs
    have h2 := h.arity k cs hs
    have hc : cs[0] ∈ cs := List.getElem_mem (by omega)
    obtain ⟨v, hv⟩ := ih _ hc (hs.trans (IsSubtree.of_child hc))
    exact ⟨v, leaves_subset_of_mem hc hv⟩

theorem IsMDTree.nodup_children {t : Node V} (h : G.IsMDTree t) {k : Kind}
    {cs : List (Node V)} (hs : t.IsSubtree (node k cs)) : (leavesList cs).Nodup := by
  have := hs.nodup h.perm.1
  rwa [leaves_node] at this

/-- In an MD tree, two children sharing a vertex are equal. -/
theorem IsMDTree.child_eq {t : Node V} (h : G.IsMDTree t) {k : Kind} {cs : List (Node V)}
    (hs : t.IsSubtree (node k cs)) {c d : Node V} (hc : c ∈ cs) (hd : d ∈ cs) {v : V}
    (hvc : v ∈ c.leaves) (hvd : v ∈ d.leaves) : c = d :=
  Classical.byContradiction fun hne => disjoint_of_ne (h.nodup_children hs) hc hd hne v hvc hvd

/-- Children of a node are pairwise distinct. -/
theorem IsMDTree.children_nodup {t : Node V} (h : G.IsMDTree t) {k : Kind}
    {cs : List (Node V)} (hs : t.IsSubtree (node k cs)) : cs.Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij e
  obtain ⟨v, hv⟩ := h.nonempty _ (hs.trans (IsSubtree.of_child (List.getElem_mem hi)))
  exact disjoint_of_nodup (h.nodup_children hs) i j hi hj hij v hv (e ▸ hv)

/-- **The children of a node are maximal strong proper submodules.** -/
theorem IsMDTree.isChild {t : Node V} (h : G.IsMDTree t) {k : Kind} {cs : List (Node V)}
    (hs : t.IsSubtree (node k cs)) {c : Node V} (hc : c ∈ cs) :
    G.IsChild (node k cs).vset c.vset := by
  have hct : t.IsSubtree c := hs.trans (IsSubtree.of_child hc)
  obtain ⟨v, hv⟩ := h.nonempty c hct
  refine ⟨h.strong c hct, fun x hx => leaves_subset_of_mem hc hx, ⟨v, hv⟩, ?_, ?_⟩
  · -- another child
    have h2 := h.arity k cs hs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
    let j := if i = 0 then 1 else 0
    have hj : j < cs.length := by simp only [j]; split <;> omega
    have hij : i ≠ j := by simp only [j]; split <;> omega
    obtain ⟨w, hw⟩ := h.nonempty _ (hs.trans (IsSubtree.of_child (List.getElem_mem hj)))
    refine ⟨w, leaves_subset_of_mem (List.getElem_mem hj) hw, fun hw' => ?_⟩
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · exact disjoint_of_nodup (h.nodup_children hs) i j hi hj hlt w hw' hw
    · exact disjoint_of_nodup (h.nodup_children hs) j i hj hi hlt w hw hw'
  · -- maximality
    intro T hT hcT hTS ⟨s0, hs0, hs0T⟩
    obtain ⟨r, hr, hTr⟩ := h.complete T hT ⟨v, hcT v hv⟩
    rcases laminar t h.perm.1 r (node k cs) hr hs ⟨v, (hTr v).1 (hcT v hv), leaves_subset_of_mem hc hv⟩
      with hsr | hrs
    · rcases Node.IsSubtree.inv_node hsr with rfl | ⟨d, hd, hdr⟩
      · exact (hs0T ((hTr s0).2 hs0)).elim
      · have hvd : v ∈ d.leaves := hdr.leaves_subset ((hTr v).1 (hcT v hv))
        have := h.child_eq hs hc hd hv hvd
        subst this
        intro x hx
        exact hdr.leaves_subset ((hTr x).1 hx)
    · exact (hs0T ((hTr s0).2 (hrs.leaves_subset hs0))).elim

/-- **Every maximal strong proper submodule of a node is one of its children.** -/
theorem IsMDTree.child_of_isChild {t : Node V} (h : G.IsMDTree t) {k : Kind}
    {cs : List (Node V)} (hs : t.IsSubtree (node k cs)) {C : VSet V}
    (hC : G.IsChild (node k cs).vset C) : ∃ c ∈ cs, VSet.Eqv C c.vset := by
  obtain ⟨v, hv⟩ := hC.ne
  obtain ⟨r, hr, hCr⟩ := h.complete C hC.strong ⟨v, hv⟩
  obtain ⟨s0, hs0, hs0C⟩ := hC.proper
  rcases laminar t h.perm.1 r (node k cs) hr hs ⟨v, (hCr v).1 hv, hC.sub v hv⟩ with hsr | hrs
  · rcases Node.IsSubtree.inv_node hsr with rfl | ⟨d, hd, hdr⟩
    · exact (hs0C ((hCr s0).2 hs0)).elim
    · refine ⟨d, hd, fun x => ⟨fun hx => hdr.leaves_subset ((hCr x).1 hx), fun hx => ?_⟩⟩
      have hdC := h.isChild hs hd
      exact hC.max _ hdC.strong (fun y hy => hdr.leaves_subset ((hCr y).1 hy)) hdC.sub
        hdC.proper x hx
  · exact (hs0C ((hCr s0).2 (hrs.leaves_subset hs0))).elim

/-! ### Labels are determined by the children -/

/-- `P` holds across every two distinct children. -/
def AllCross (P : V → V → Prop) (cs : List (Node V)) : Prop :=
  ∀ c ∈ cs, ∀ d ∈ cs, c ≠ d → ∀ x y, c.vset x → d.vset y → P x y

/-- `P` holds across some two distinct children. -/
def ExCross (P : V → V → Prop) (cs : List (Node V)) : Prop :=
  ∃ c ∈ cs, ∃ d ∈ cs, c ≠ d ∧ ∃ x y, c.vset x ∧ d.vset y ∧ P x y

theorem allCross_of_idx {P : V → V → Prop} {cs : List (Node V)}
    (h : ∀ (i j : Nat) (hi : i < cs.length) (hj : j < cs.length), i ≠ j →
      ∀ x y, cs[i].vset x → cs[j].vset y → P x y) : AllCross P cs := by
  intro c hc d hd hne x y hx hy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hd
  exact h i j hi hj (fun e => hne (by subst e; rfl)) x y hx hy

theorem exCross_of_idx {P : V → V → Prop} {cs : List (Node V)} (hnd : cs.Nodup)
    (h : ∃ (i j : Nat) (hi : i < cs.length) (hj : j < cs.length), i ≠ j ∧
      ∃ x y, cs[i].vset x ∧ cs[j].vset y ∧ P x y) : ExCross P cs := by
  obtain ⟨i, j, hi, hj, hij, x, y, hx, hy, hp⟩ := h
  exact ⟨cs[i], List.getElem_mem hi, cs[j], List.getElem_mem hj,
    fun e => hij ((List.Nodup.getElem_inj hnd).1 e), x, y, hx, hy, hp⟩

theorem labelOK_cases {k : Kind} {cs : List (Node V)} (hnd : cs.Nodup) (h : G.LabelOK k cs) :
    (k = .series ∧ AllCross G.adj cs) ∨ (k = .parallel ∧ AllCross (fun x y => ¬ G.adj x y) cs) ∨
    (k = .prime ∧ ExCross G.adj cs ∧ ExCross (fun x y => ¬ G.adj x y) cs) := by
  cases k with
  | series => exact Or.inl ⟨rfl, allCross_of_idx h⟩
  | parallel => exact Or.inr (Or.inl ⟨rfl, allCross_of_idx h⟩)
  | prime => exact Or.inr (Or.inr ⟨rfl, exCross_of_idx hnd h.1, exCross_of_idx hnd h.2⟩)

/-- Matching of the children of two nodes by vertex sets. -/
def Matches (cs cs' : List (Node V)) : Prop :=
  ∀ c ∈ cs, ∃ c' ∈ cs', VSet.Eqv c.vset c'.vset

section Transfer

variable {cs cs' : List (Node V)}
  (hne : ∀ c ∈ cs, ∃ v, c.vset v)
  (hdisj : ∀ c ∈ cs, ∀ d ∈ cs, c ≠ d → ∀ v, c.vset v → ¬ d.vset v)
  (hM : Matches cs cs')
include hne hdisj hM

omit hM in
/-- Distinct children are matched to distinct children. -/
theorem match_ne {c d c' d' : Node V} (hc : c ∈ cs) (hd : d ∈ cs) (hcd : c ≠ d)
    (hc' : VSet.Eqv c.vset c'.vset) (hd' : VSet.Eqv d.vset d'.vset) : c' ≠ d' := by
  rintro rfl
  obtain ⟨v, hv⟩ := hne c hc
  exact hdisj c hc d hd hcd v hv ((hd' v).2 ((hc' v).1 hv))

theorem allCross_transfer {P : V → V → Prop} (h : AllCross P cs') : AllCross P cs := by
  intro c hc d hd hcd x y hx hy
  obtain ⟨c', hc', ec⟩ := hM c hc
  obtain ⟨d', hd', ed⟩ := hM d hd
  exact h c' hc' d' hd' (match_ne hne hdisj hc hd hcd ec ed) x y ((ec x).1 hx) ((ed y).1 hy)

theorem exCross_transfer {P : V → V → Prop} (h : ExCross P cs) : ExCross P cs' := by
  obtain ⟨c, hc, d, hd, hcd, x, y, hx, hy, hp⟩ := h
  obtain ⟨c', hc', ec⟩ := hM c hc
  obtain ⟨d', hd', ed⟩ := hM d hd
  exact ⟨c', hc', d', hd', match_ne hne hdisj hc hd hcd ec ed, x, y, (ec x).1 hx,
    (ed y).1 hy, hp⟩

end Transfer

theorem not_all_and_ex {P : V → V → Prop} {cs : List (Node V)} (h1 : AllCross P cs)
    (h2 : ExCross (fun x y => ¬ P x y) cs) : False := by
  obtain ⟨c, hc, d, hd, hcd, x, y, hx, hy, hp⟩ := h2
  exact hp (h1 c hc d hd hcd x y hx hy)

theorem not_all_and_all {P : V → V → Prop} {cs : List (Node V)}
    (h2 : ∃ c ∈ cs, ∃ d ∈ cs, c ≠ d ∧ (∃ x, c.vset x) ∧ ∃ y, d.vset y)
    (h1 : AllCross P cs) (h1' : AllCross (fun x y => ¬ P x y) cs) : False := by
  obtain ⟨c, hc, d, hd, hcd, ⟨x, hx⟩, ⟨y, hy⟩⟩ := h2
  exact h1' c hc d hd hcd x y hx hy (h1 c hc d hd hcd x y hx hy)

theorem IsChild.congr_left {S S' C : VSet V} (hS : VSet.Eqv S S') (h : G.IsChild S C) :
    G.IsChild S' C := by
  obtain ⟨h1, h2, h3, ⟨s, hs, hsC⟩, h5⟩ := h
  refine ⟨h1, fun v hv => (hS v).1 (h2 v hv), h3, ⟨s, (hS s).1 hs, hsC⟩, ?_⟩
  intro T hT hCT hTS ⟨s', hs', hs'T⟩
  exact h5 T hT hCT (fun v hv => (hS v).2 (hTS v hv)) ⟨s', (hS s').2 hs', hs'T⟩

/-! ### Uniqueness -/

theorem nodup_map_of_injOn {α β : Type u} {f : α → β} : ∀ {l : List α}, l.Nodup →
    (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hnd, hinj => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_of_injOn hnd.2 fun x hx y hy => hinj x (by simp [hx]) y (by simp [hy])⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.1 hm
    exact hnd.1 (hinj b (by simp [hb]) a (by simp) e ▸ hb)

theorem IsMDTree.equiv_aux {t t' : Node V} (h : G.IsMDTree t) (h' : G.IsMDTree t') :
    ∀ s, t.IsSubtree s → ∀ s', t'.IsSubtree s' → VSet.Eqv s.vset s'.vset → Node.Equiv s s' := by
  refine Node.induction' ?_ ?_
  · intro v hs s' hs' hE
    cases s' with
    | leaf w =>
      have : w = v := by
        have := (hE w).2 (by simp [vset])
        simpa [vset] using this
      subst this; exact Equiv.leaf w
    | node k cs' =>
      exfalso
      have h2 := h'.arity k cs' hs'
      have hc0 : cs'[0] ∈ cs' := List.getElem_mem (by omega)
      have hc1 : cs'[1] ∈ cs' := List.getElem_mem (by omega)
      obtain ⟨a, ha⟩ := h'.nonempty _ (hs'.trans (IsSubtree.of_child hc0))
      obtain ⟨b, hb⟩ := h'.nonempty _ (hs'.trans (IsSubtree.of_child hc1))
      have ea : a = v := by
        have := (hE a).2 (leaves_subset_of_mem hc0 ha); simpa [vset] using this
      have eb : b = v := by
        have := (hE b).2 (leaves_subset_of_mem hc1 hb); simpa [vset] using this
      subst ea; subst eb
      exact disjoint_of_nodup (h'.nodup_children hs') 0 1 (by omega) (by omega) (by omega) _ ha hb
  · intro k cs ih hs s' hs' hE
    cases s' with
    | leaf w =>
      exfalso
      have h2 := h.arity k cs hs
      have hc0 : cs[0] ∈ cs := List.getElem_mem (by omega)
      have hc1 : cs[1] ∈ cs := List.getElem_mem (by omega)
      obtain ⟨a, ha⟩ := h.nonempty _ (hs.trans (IsSubtree.of_child hc0))
      obtain ⟨b, hb⟩ := h.nonempty _ (hs.trans (IsSubtree.of_child hc1))
      have ea : a = w := by
        have := (hE a).1 (leaves_subset_of_mem hc0 ha); simpa [vset] using this
      have eb : b = w := by
        have := (hE b).1 (leaves_subset_of_mem hc1 hb); simpa [vset] using this
      subst ea; subst eb
      exact disjoint_of_nodup (h.nodup_children hs) 0 1 (by omega) (by omega) (by omega) _ ha hb
    | node k' cs' =>
      -- children correspond through their vertex sets
      have M1 : Matches cs cs' := fun c hc =>
        h'.child_of_isChild hs' ((h.isChild hs hc).congr_left hE)
      have M2 : Matches cs' cs := fun c' hc' =>
        h.child_of_isChild hs ((h'.isChild hs' hc').congr_left fun v => (hE v).symm)
      have ne1 : ∀ c ∈ cs, ∃ v, c.vset v := fun c hc =>
        h.nonempty c (hs.trans (IsSubtree.of_child hc))
      have ne2 : ∀ c ∈ cs', ∃ v, c.vset v := fun c hc =>
        h'.nonempty c (hs'.trans (IsSubtree.of_child hc))
      have dj1 : ∀ c ∈ cs, ∀ d ∈ cs, c ≠ d → ∀ v, c.vset v → ¬ d.vset v :=
        fun c hc d hd hcd => disjoint_of_ne (h.nodup_children hs) hc hd hcd
      have dj2 : ∀ c ∈ cs', ∀ d ∈ cs', c ≠ d → ∀ v, c.vset v → ¬ d.vset v :=
        fun c hc d hd hcd => disjoint_of_ne (h'.nodup_children hs') hc hd hcd
      -- same label
      have hk : k = k' := by
        have L1 := labelOK_cases (h.children_nodup hs) (h.label k cs hs)
        have L2 := labelOK_cases (h'.children_nodup hs') (h'.label k' cs' hs')
        have two : ∃ c ∈ cs, ∃ d ∈ cs, c ≠ d ∧ (∃ x, c.vset x) ∧ ∃ y, d.vset y := by
          have h2 := h.arity k cs hs
          refine ⟨cs[0], List.getElem_mem (by omega), cs[1], List.getElem_mem (by omega),
            fun e => ?_, ne1 _ (List.getElem_mem _), ne1 _ (List.getElem_mem _)⟩
          exact absurd ((List.Nodup.getElem_inj (h.children_nodup hs)).1 e) (by omega)
        rcases L1 with ⟨rfl, A1⟩ | ⟨rfl, A1⟩ | ⟨rfl, E1, F1⟩ <;>
        rcases L2 with ⟨rfl, A2⟩ | ⟨rfl, A2⟩ | ⟨rfl, E2, F2⟩
        · rfl
        · exact (not_all_and_all two A1 (allCross_transfer ne1 dj1 M1 A2)).elim
        · exact (not_all_and_ex A1 (exCross_transfer ne2 dj2 M2 F2)).elim
        · exact (not_all_and_all two (allCross_transfer ne1 dj1 M1 A2) A1).elim
        · rfl
        · exact (not_all_and_ex (P := fun x y => ¬ G.adj x y) A1
            (by
              obtain ⟨c, hc, d, hd, hcd, x, y, hx, hy, hp⟩ := exCross_transfer ne2 dj2 M2 E2
              exact ⟨c, hc, d, hd, hcd, x, y, hx, hy, fun hn => hn hp⟩)).elim
        · exact (not_all_and_ex (allCross_transfer ne1 dj1 M1 A2) F1).elim
        · exact (not_all_and_ex (P := fun x y => ¬ G.adj x y) (allCross_transfer ne1 dj1 M1 A2)
            (by
              obtain ⟨c, hc, d, hd, hcd, x, y, hx, hy, hp⟩ := E1
              exact ⟨c, hc, d, hd, hcd, x, y, hx, hy, fun hn => hn hp⟩)).elim
        · rfl
      subst hk
      -- the matching as a function
      classical
      let pick : Node V → Node V := fun c =>
        if hc : ∃ c' ∈ cs', VSet.Eqv c.vset c'.vset then hc.choose else c
      have pick_spec : ∀ c ∈ cs, pick c ∈ cs' ∧ VSet.Eqv c.vset (pick c).vset := by
        intro c hc
        have hex := M1 c hc
        simp only [pick, hex, dite_true]
        exact hex.choose_spec
      refine Equiv.node k (cs.map pick) ?_ (by simp) ?_
      · -- `cs.map pick` is a permutation of `cs'`
        have hnd : (cs.map pick).Nodup := by
          refine nodup_map_of_injOn (h.children_nodup hs) fun a ha b hb e => ?_
          obtain ⟨v, hv⟩ := ne1 a ha
          refine h.child_eq hs ha hb hv ?_
          have h1 := (pick_spec a ha).2 v
          have h2 := (pick_spec b hb).2 v
          rw [e] at h1
          exact h2.2 (h1.1 hv)
        refine (List.perm_ext_iff_of_nodup hnd (h'.children_nodup hs')).2 fun d => ?_
        constructor
        · intro hd
          obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hd
          exact (pick_spec c hc).1
        · intro hd
          obtain ⟨c, hc, ec⟩ := M2 d hd
          obtain ⟨v, hv⟩ := ne2 d hd
          have hpc := pick_spec c hc
          have : pick c = d := h'.child_eq hs' hpc.1 hd ((hpc.2 v).1 ((ec v).1 hv)) hv
          exact this ▸ List.mem_map_of_mem hc
      · intro i hi
        have hci : cs[i] ∈ cs := List.getElem_mem hi
        simp only [List.getElem_map]
        exact ih _ hci (hs.trans (IsSubtree.of_child hci)) _
          (hs'.trans (IsSubtree.of_child (pick_spec _ hci).1)) (pick_spec _ hci).2

/-- **Uniqueness of the modular decomposition tree**, up to the order of
children. -/
theorem IsMDTree.unique {t t' : Node V} (h : G.IsMDTree t) (h' : G.IsMDTree t') :
    Node.Equiv t t' :=
  h.equiv_aux h' t (IsSubtree.refl t) t' (IsSubtree.refl t') fun v =>
    ⟨fun _ => h'.perm.2 v, fun _ => h.perm.2 v⟩

/-- **Existence and uniqueness of the modular decomposition tree** of a finite
nonempty graph (unique up to the order of children). -/
theorem exists_unique_isMDTree [DecidableEq V] (G : Graph V) {σ : List V} (hσ : IsPerm σ)
    (hne : σ ≠ []) : ∃ t, G.IsMDTree t ∧ ∀ t', G.IsMDTree t' → Node.Equiv t t' := by
  obtain ⟨t, ht⟩ := exists_isMDTree G hσ hne
  exact ⟨t, ht, fun _ ht' => ht.unique ht'⟩

end Graph

end ModularDecomposition
