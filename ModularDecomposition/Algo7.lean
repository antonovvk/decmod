import ModularDecomposition.Algo6

/-!
# Pass 2D, part 4: Algo 7 — the tree from the sorted strong intervals

`dm.c` sorts the strong intervals by left end ascending and right end descending
(two bucket sorts) and builds the tree in one pass: a pointer `F` walks down
while the next interval lies inside `F` (it becomes a child of `F`), and up
otherwise. Then `typenoeud` types every node with the generator test.

Here:
* `sortStrong`: sort with `mergeSort` by the same key, then remove adjacent
  duplicates;
* `parse`: the one-pass construction, written recursively; `algo7` adds the root;
* `kindTest`: `typenoeud` with the generator test `L2[q] ≤ p ∧ q ≤ R2[p]`.

Main theorem `algo7_eq`: on the sorted list of strong intervals, `algo7` builds
exactly `mdTree` (same children in the same order, same labels).
`algo2Tree_isMDTree`: the whole computed pipeline (algo 9, 3, 5, 6, sort, 7)
produces the modular decomposition tree of the positional graph.

Note: `dm.c` removes only *consecutive* duplicates from the output of Algo 6,
before sorting. Duplicates that are not consecutive would give repeated nodes.
They do not occur in our tests, but the proof here removes duplicates after
sorting, where all equal intervals are adjacent; the Go port should do the same.
-/

set_option linter.deprecated false

namespace ModularDecomposition

open VSet Node StackMatch

namespace Graph

variable {n : Nat} {G : Graph (Fin n)}

/-! ### Sorting key and adjacent deduplication -/

/-- Sorting key of `dm.c`: left end ascending, right end descending. -/
def keyLe (p q : Nat × Nat) : Bool := decide (p.1 < q.1 ∨ (p.1 = q.1 ∧ q.2 ≤ p.2))

/-- Strict version of the key order. -/
def KeyLt (p q : Nat × Nat) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ q.2 < p.2)

/-- Remove adjacent duplicates. -/
def dedupAdj : List (Nat × Nat) → List (Nat × Nat)
  | a :: b :: l => if a = b then dedupAdj (b :: l) else a :: dedupAdj (b :: l)
  | l => l

/-- Sorted list of the strong intervals from the output of Algo 6. -/
def sortStrong (out : List (Nat × Nat)) : List (Nat × Nat) := dedupAdj (out.mergeSort keyLe)

theorem mem_dedupAdj : ∀ {l : List (Nat × Nat)} {x : Nat × Nat}, x ∈ dedupAdj l ↔ x ∈ l
  | [], _ => by simp [dedupAdj]
  | [a], _ => by simp [dedupAdj]
  | a :: b :: l, x => by
    simp only [dedupAdj]
    split
    · rename_i h; subst h
      rw [mem_dedupAdj (l := a :: l)]; simp
    · simp only [List.mem_cons, mem_dedupAdj (l := b :: l)]

theorem dedupAdj_sorted : ∀ {l : List (Nat × Nat)},
    l.Pairwise (fun p q => keyLe p q = true) → (dedupAdj l).Pairwise KeyLt
  | [], _ => by simp [dedupAdj]
  | [a], _ => by simp [dedupAdj]
  | a :: b :: l, h => by
    simp only [dedupAdj]
    have h' := h
    rw [List.pairwise_cons] at h'
    split
    · exact dedupAdj_sorted h'.2
    · rename_i hab
      refine List.Pairwise.cons (fun x hx => ?_) (dedupAdj_sorted h'.2)
      rw [mem_dedupAdj] at hx
      have hax := h'.1 x hx
      have hab' := h'.1 b (by simp)
      simp only [keyLe, decide_eq_true_eq] at hax hab'
      unfold KeyLt
      rcases List.mem_cons.1 hx with rfl | hx
      · rcases hab' with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · refine Or.inr ⟨h1, Nat.lt_of_le_of_ne h2 fun e => hab ?_⟩
          exact Prod.ext h1 e.symm
      · have hbx : keyLe b x = true := by
          rw [List.pairwise_cons] at h'; exact h'.2.1 x hx
        simp only [keyLe, decide_eq_true_eq] at hbx
        rcases hab' with h1 | ⟨h1, h2⟩
        · omega
        · rcases hbx with h3 | ⟨h3, h4⟩
          · omega
          · by_cases e : x.2 = a.2
            · exact absurd (Prod.ext h1 (by omega)) hab
            · omega

theorem sortStrong_sorted (out : List (Nat × Nat)) : (sortStrong out).Pairwise KeyLt := by
  apply dedupAdj_sorted
  apply List.pairwise_mergeSort
  · intro a b c h1 h2; simp only [keyLe, decide_eq_true_eq] at *; omega
  · intro a b; simp only [keyLe, Bool.or_eq_true, decide_eq_true_eq]; omega

theorem mem_sortStrong {out : List (Nat × Nat)} {x : Nat × Nat} : x ∈ sortStrong out ↔ x ∈ out := by
  unfold sortStrong; rw [mem_dedupAdj]; exact (List.mergeSort_perm _ _).mem_iff

/-- Strictly sorted lists with the same elements are equal. -/
theorem eq_of_sorted : ∀ {l₁ l₂ : List (Nat × Nat)}, l₁.Pairwise KeyLt → l₂.Pairwise KeyLt →
    (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by have := (h b).2 (by simp); simp at this
  | a :: _, [], _, _, h => by have := (h a).1 (by simp); simp at this
  | a :: l₁, b :: l₂, h₁, h₂, h => by
    rw [List.pairwise_cons] at h₁ h₂
    have hab : a = b := by
      rcases List.mem_cons.1 ((h a).1 (by simp)) with e | ha
      · exact e
      · rcases List.mem_cons.1 ((h b).2 (by simp)) with e | hb
        · exact e.symm
        · have := h₁.1 b hb; have := h₂.1 a ha
          unfold KeyLt at *; omega
    subst hab
    refine congrArg _ (eq_of_sorted h₁.2 h₂.2 fun x => ?_)
    have hx := h x
    constructor
    · intro hx1
      rcases List.mem_cons.1 (hx.1 (by simp [hx1])) with e | h'
      · subst e; have := h₁.1 x hx1; unfold KeyLt at this; omega
      · exact h'
    · intro hx2
      rcases List.mem_cons.1 (hx.2 (by simp [hx2])) with e | h'
      · subst e; have := h₂.1 x hx2; unfold KeyLt at this; omega
      · exact h'

/-! ### The preorder of the tree of strong intervals -/

variable (G) in
/-- Strong intervals below `[i, j]` in preorder (fuel `f`). -/
noncomputable def pre : Nat → Nat → Nat → List (Nat × Nat)
  | 0, _, _ => []
  | f + 1, i, j =>
    if i = j then [(i, j)] else (i, j) :: (G.children i j).flatMap fun c => pre f c.1 c.2

/-- A strong subinterval lies in a child. -/
theorem sub_child (hF : FactId G) {i j : Nat} (hS : G.SI i j) (hlt : i < j) {a b : Nat}
    (hab : G.SI a b) (hia : i ≤ a) (hbj : b ≤ j) (heq : ¬ (a = i ∧ b = j)) :
    ∃ d ∈ G.children i j, d.1 ≤ a ∧ b ≤ d.2 := by
  obtain ⟨hch, hall⟩ := children_chain hF hlt hS.2.1 hS
  have hab1 := hab.1
  have hab2 := hab.2.1
  have hjn := hS.2.1
  obtain ⟨d, hd, hd1, hd2⟩ := Chain.mem hch a hia (by omega)
  have hdC := (hall d hd).2.2
  have hsub : VSet.Subset (rng (n := n) a b) (rng d.1 d.2) := by
    have haM : rng (n := n) a b ⟨a, by omega⟩ := ⟨Nat.le_refl _, hab.1⟩
    have hadM : rng (n := n) d.1 d.2 ⟨a, by omega⟩ := ⟨hd1, hd2⟩
    rcases VSet.not_overlap_iff.1 (hdC.strong.2 _ hab.2.2.1) with hs | hs | hs
    · apply hdC.max _ hab.2.2 hs
      · intro v hv; simp only [rng] at hv ⊢; omega
      · by_cases hai : a = i
        · have hbj' : b < j := Classical.byContradiction fun h => heq ⟨hai, by omega⟩
          exact ⟨⟨j, hS.2.1⟩, by simp [rng]; omega, by simp [rng]; omega⟩
        · exact ⟨⟨i, by omega⟩, by simp [rng]; omega, by simp [rng]; omega⟩
    · exact hs
    · exact (hs _ hadM haM).elim
  have hbd := hsub ⟨b, hab.2.1⟩ ⟨hab.1, Nat.le_refl _⟩
  simp only [rng] at hbd
  exact ⟨d, hd, hd1, hbd.2⟩

theorem mem_pre (hF : FactId G) : ∀ f i j, G.SI i j → j - i + 1 ≤ f → ∀ p : Nat × Nat,
    (p ∈ G.pre f i j ↔ G.SI p.1 p.2 ∧ i ≤ p.1 ∧ p.2 ≤ j) := by
  intro f
  induction f with
  | zero => intro i j _ hf; omega
  | succ f ih =>
    intro i j hS hf p
    by_cases hij : i = j
    · subst hij
      simp only [pre, ite_true, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨hS, Nat.le_refl _, Nat.le_refl _⟩
      · rintro ⟨hp, h1, h2⟩
        have := hp.1
        exact Prod.ext (by omega) (by omega)
    · have hlt : i < j := Nat.lt_of_le_of_ne hS.1 hij
      obtain ⟨hch, hall⟩ := children_chain hF hlt hS.2.1 hS
      simp only [pre, hij, ite_false, List.mem_cons, List.mem_flatMap]
      constructor
      · rintro (rfl | ⟨c, hc, hp⟩)
        · exact ⟨hS, Nat.le_refl _, Nat.le_refl _⟩
        · have hsz := child_size hch hc (hall c hc).2.1
          obtain ⟨h1, h2, h3⟩ := (ih c.1 c.2 (hall c hc).1 (by omega) p).1 hp
          have := Chain.bounds hch c hc
          exact ⟨h1, by omega, by omega⟩
      · rintro ⟨hp, h1, h2⟩
        by_cases heq : p.1 = i ∧ p.2 = j
        · left; exact Prod.ext heq.1 heq.2
        · right
          obtain ⟨d, hd, hd1, hd2⟩ := sub_child hF hS hlt hp h1 h2 heq
          have hsz := child_size hch hd (hall d hd).2.1
          exact ⟨d, hd, (ih d.1 d.2 (hall d hd).1 (by omega) p).2 ⟨hp, hd1, hd2⟩⟩

theorem pre_sorted (hF : FactId G) : ∀ f i j, G.SI i j → j - i + 1 ≤ f →
    (G.pre f i j).Pairwise KeyLt := by
  intro f
  induction f with
  | zero => intro i j _ hf; omega
  | succ f ih =>
    intro i j hS hf
    by_cases hij : i = j
    · subst hij; simp [pre]
    · have hlt : i < j := Nat.lt_of_le_of_ne hS.1 hij
      obtain ⟨hch, hall⟩ := children_chain hF hlt hS.2.1 hS
      obtain ⟨p1, q1, p2, q2, rest, hcs, hp1, hp2⟩ := children_length hF hlt hS.2.1 hS
      have hq1 : q1 < j := by
        have h1 := Chain.bounds hch (p2, q2) (by rw [hcs]; simp)
        have h2 := (hall (p2, q2) (by rw [hcs]; simp)).1.1
        simp only at h1 h2; omega
      have inner : ∀ c ∈ G.children i j, ∀ x ∈ G.pre f c.1 c.2,
          c.1 ≤ x.1 ∧ x.2 ≤ c.2 ∧ x.1 ≤ x.2 := by
        intro c hc x hx
        have hsz := child_size hch hc (hall c hc).2.1
        obtain ⟨h0, h1, h2⟩ := (mem_pre hF f c.1 c.2 (hall c hc).1 (by omega) x).1 hx
        exact ⟨h1, h2, h0.1⟩
      simp only [pre, hij, ite_false]
      refine List.Pairwise.cons (fun x hx => ?_) ?_
      · obtain ⟨c, hc, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨h1, h2, h3⟩ := inner c hc x hx
        have hcb := Chain.bounds hch c hc
        have hp1q1 := (hall (p1, q1) (by rw [hcs]; simp)).1.1
        simp only at hp1q1
        unfold KeyLt
        by_cases hx1 : x.1 = i
        · -- `c` is the first child
          have hcf : c = (p1, q1) := child_eq_of_common hch hc (by rw [hcs]; simp) (v := i)
            ⟨by omega, by omega⟩ ⟨by simp only; omega, by simp only; omega⟩
          rw [hcf] at h2
          simp only at h2
          right; exact ⟨hx1.symm, by simp only; omega⟩
        · left; simp only; omega
      · rw [List.pairwise_flatMap]
        refine ⟨fun c hc => ih c.1 c.2 (hall c hc).1
          (by have := child_size hch hc (hall c hc).2.1; omega), ?_⟩
        have hpw : (G.children i j).Pairwise (fun c d => c.2 < d.1) := by
          rw [List.pairwise_iff_getElem]
          intro a b ha hb hab
          exact Chain.lt_of_lt hch a b ha hb hab
        refine hpw.imp_of_mem fun {c d} hc hd hcd x hx y hy => ?_
        have := inner c hc x hx
        have := inner d hd y hy
        unfold KeyLt; omega

/-! ### Fuel independence of `build` -/

theorem build_fuel (hn : 0 < n) (hF : FactId G) : ∀ f f' i j, G.SI i j → j - i + 1 ≤ f →
    j - i + 1 ≤ f' → G.build hn f i j = G.build hn f' i j := by
  intro f
  induction f with
  | zero => intro f' i j _ hf; omega
  | succ f ih =>
    intro f' i j hS hf hf'
    cases f' with
    | zero => omega
    | succ f' =>
      by_cases hij : i = j
      · simp [build, hij]
      · have hlt : i < j := Nat.lt_of_le_of_ne hS.1 hij
        obtain ⟨hch, hall⟩ := children_chain hF hlt hS.2.1 hS
        simp only [build, hij, ite_false]
        congr 1
        apply List.map_congr_left
        intro c hc
        have := child_size hch hc (hall c hc).2.1
        exact ih f' c.1 c.2 (hall c hc).1 (by omega) (by omega)

theorem pre_fuel (hF : FactId G) : ∀ f f' i j, G.SI i j → j - i + 1 ≤ f →
    j - i + 1 ≤ f' → G.pre f i j = G.pre f' i j := by
  intro f
  induction f with
  | zero => intro f' i j _ hf; omega
  | succ f ih =>
    intro f' i j hS hf hf'
    cases f' with
    | zero => omega
    | succ f' =>
      by_cases hij : i = j
      · simp [pre, hij]
      · have hlt : i < j := Nat.lt_of_le_of_ne hS.1 hij
        obtain ⟨hch, hall⟩ := children_chain hF hlt hS.2.1 hS
        simp only [pre, hij, ite_false]
        congr 1
        apply flatMap_congr_mem
        intro c hc
        have := child_size hch hc (hall c hc).2.1
        exact ih f' c.1 c.2 (hall c hc).1 (by omega) (by omega)

theorem pre_succ (f i j : Nat) : G.pre (f + 1) i j =
    if i = j then [(i, j)] else (i, j) :: (G.children i j).flatMap fun c => G.pre f c.1 c.2 := rfl

/-! ### The one-pass tree construction -/

section Parse

variable (G) [DecidableRel G.adj] (hn : 0 < n)

/-- `typenoeud` with the generator test. -/
def kindTest (p q : Nat) : Kind :=
  if G.L2 q ≤ p ∧ q ≤ G.R2 p then
    (if h : p < n ∧ q < n then (if G.adj ⟨p, h.1⟩ ⟨q, h.2⟩ then .series else .parallel)
     else .parallel)
  else .prime

/-- A node of the computed tree, from its interval and its children. -/
def mkNode (s e : Nat) (kids : List ((Nat × Nat) × Node (Fin n))) : Node (Fin n) :=
  if s = e then .leaf ⟨s % n, Nat.mod_lt _ hn⟩ else
  match kids with
  | (c1, _) :: (c2, _) :: _ => .node (G.kindTest c1.1 c2.2) (kids.map Prod.snd)
  | _ => .node .prime (kids.map Prod.snd)

/-- Algo 7: read the children of `[a, b]` from the sorted list (fuel `f`). -/
def parse : Nat → Nat → Nat → List (Nat × Nat) →
    List ((Nat × Nat) × Node (Fin n)) × List (Nat × Nat)
  | 0, _, _, l => ([], l)
  | _ + 1, _, _, [] => ([], [])
  | f + 1, a, b, p :: l =>
    if a ≤ p.1 ∧ p.2 ≤ b then
      ((p, G.mkNode hn p.1 p.2 (parse f p.1 p.2 l).1) :: (parse f a b (parse f p.1 p.2 l).2).1,
        (parse f a b (parse f p.1 p.2 l).2).2)
    else ([], p :: l)

/-- Algo 7 on a sorted list of intervals whose first one is the root. -/
def algo7 (SL : List (Nat × Nat)) : Node (Fin n) :=
  G.mkNode hn 0 (n - 1) (G.parse hn (SL.length + 1) 0 (n - 1) SL.tail).1

/-- **The tree computed by phase 2**: generator, Algos 3, 5, 6, sorting, Algo 7. -/
def algo2Tree : Node (Fin n) :=
  G.algo7 hn (sortStrong (algo6 (G.canonL G.supL) (G.canonR G.supR) n))

end Parse

section ParseProof

variable [DecidableRel G.adj] (hn : 0 < n)

theorem kindTest_eq (hF : FactId G) {i j p1 q1 p2 q2 : Nat} {rest : List (Nat × Nat)}
    (hlt : i < j) (hS : G.SI i j) (hcs : G.children i j = (p1, q1) :: (p2, q2) :: rest) :
    G.kindTest p1 q2 = G.kind i j := by
  obtain ⟨hch, hall⟩ := children_chain hF hlt hS.2.1 hS
  have hq1 := (hall (p1, q1) (by rw [hcs]; simp)).1
  have hq2 := (hall (p2, q2) (by rw [hcs]; simp)).1
  have hb1 := Chain.bounds hch (p1, q1) (by rw [hcs]; simp)
  have hb2 := Chain.bounds hch (p2, q2) (by rw [hcs]; simp)
  simp only at hq1 hq2 hb1 hb2
  have h01 := Chain.lt_of_lt hch 0 1 (by rw [hcs]; simp) (by rw [hcs]; simp) (by omega)
  simp only [hcs, List.getElem_cons_zero, List.getElem_cons_succ] at h01
  have hpq : p1 ≤ q2 := by have := hq1.1; have := hq2.1; omega
  have hqn : q2 < n := hq2.2.1
  have hgen := isModule_rng_iff_gen (G := G) hpq hqn
  have hn' : p1 < n ∧ q2 < n := ⟨by omega, hqn⟩
  unfold kindTest kind
  rw [hcs]
  simp only
  by_cases hm : G.IsModule (rng (n := n) p1 q2)
  · have hm' := hgen.1 hm
    rw [if_pos hm', dif_pos hn', if_pos hm]
    by_cases ha : G.adj ⟨p1, hn'.1⟩ ⟨q2, hn'.2⟩
    · rw [if_pos ha, if_pos ⟨hn'.1, hn'.2, ha⟩]
    · rw [if_neg ha, if_neg (fun ⟨_, _, h⟩ => ha h)]
  · have hm' : ¬ (G.L2 q2 ≤ p1 ∧ q2 ≤ G.R2 p1) := fun h => hm (hgen.2 h)
    rw [if_neg hm', if_neg hm]

/-- Children of a node (none for a leaf). -/
noncomputable def kidsOf (G : Graph (Fin n)) (i j : Nat) : List (Nat × Nat) :=
  if i = j then [] else G.children i j

theorem mkNode_eq (hF : FactId G) {i j : Nat} (hS : G.SI i j) :
    G.mkNode hn i j ((kidsOf G i j).map fun c => (c, G.build hn (c.2 - c.1 + 1) c.1 c.2)) =
      G.build hn (j - i + 1) i j := by
  by_cases hij : i = j
  · subst hij; simp [mkNode, build]
  · have hlt : i < j := Nat.lt_of_le_of_ne hS.1 hij
    obtain ⟨hch, hall⟩ := children_chain hF hlt hS.2.1 hS
    obtain ⟨p1, q1, p2, q2, rest, hcs, _, _⟩ := children_length hF hlt hS.2.1 hS
    have key : ∀ c ∈ G.children i j,
        G.build hn (c.2 - c.1 + 1) c.1 c.2 = G.build hn (j - i) c.1 c.2 := by
      intro c hc
      have := child_size hch hc (hall c hc).2.1
      exact build_fuel hn hF _ _ c.1 c.2 (hall c hc).1 (by omega) (by omega)
    have hb : G.build hn ((j - i) + 1) i j =
        .node (G.kind i j) ((G.children i j).map fun c => G.build hn (j - i) c.1 c.2) := by
      simp only [build, hij, ite_false]
    rw [show j - i + 1 = (j - i) + 1 by omega, hb]
    simp only [mkNode, kidsOf, hij, ite_false]
    rw [hcs]
    simp only [List.map_cons, List.map_map]
    rw [kindTest_eq hF hlt hS hcs]
    congr 1
    simp only [List.cons.injEq]
    refine ⟨key (p1, q1) (by rw [hcs]; simp), key (p2, q2) (by rw [hcs]; simp),
      List.map_congr_left fun c hc => ?_⟩
    simp only [Function.comp_apply]
    exact key c (by rw [hcs]; simp [hc])

/-- `rest` does not start with an interval inside `[i, j]`. -/
def HeadOut (i j : Nat) (rest : List (Nat × Nat)) : Prop :=
  ∀ p r, rest = p :: r → ¬ (i ≤ p.1 ∧ p.2 ≤ j)

theorem parse_nil {i j f : Nat} {rest : List (Nat × Nat)} (hf : 1 ≤ f) (h : HeadOut i j rest) :
    G.parse hn f i j rest = ([], rest) := by
  obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  cases rest with
  | nil => rfl
  | cons p r =>
    simp only [parse]
    rw [if_neg (h p r rfl)]

/-- **Algo 7 reads the tree back from the preorder.** -/
theorem parse_pre (hF : FactId G) : ∀ d i j, j - i ≤ d → G.SI i j →
    ∀ f rest, ((kidsOf G i j).flatMap (fun c => G.pre (c.2 - c.1 + 1) c.1 c.2) ++ rest).length + 1 ≤ f →
      HeadOut i j rest →
      G.parse hn f i j ((kidsOf G i j).flatMap (fun c => G.pre (c.2 - c.1 + 1) c.1 c.2) ++ rest) =
        ((kidsOf G i j).map fun c => (c, G.build hn (c.2 - c.1 + 1) c.1 c.2), rest) := by
  intro d
  induction d with
  | zero =>
    intro i j hd hS f rest hf hrest
    have hij : i = j := by have := hS.1; omega
    simp only [kidsOf, hij, ite_true, List.flatMap_nil, List.nil_append, List.map_nil]
    exact parse_nil hn (by omega) (by subst hij; exact hrest)
  | succ d ih =>
    intro i j hd hS f rest hf hrest
    by_cases hij : i = j
    · simp only [kidsOf, hij, ite_true, List.flatMap_nil, List.nil_append, List.map_nil]
      exact parse_nil hn (by simp [kidsOf, hij] at hf; omega) (by subst hij; exact hrest)
    · have hlt : i < j := Nat.lt_of_le_of_ne hS.1 hij
      obtain ⟨hch, hall⟩ := children_chain hF hlt hS.2.1 hS
      simp only [kidsOf, hij, ite_false] at hf ⊢
      -- siblings, by induction on a suffix of the children
      have hpw : (G.children i j).Pairwise (fun c d => c.2 < d.1) := by
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        exact Chain.lt_of_lt hch a b ha hb hab
      suffices H : ∀ cs : List (Nat × Nat), (∀ c ∈ cs, c ∈ G.children i j) →
          cs.Pairwise (fun c d => c.2 < d.1) → ∀ f,
          (cs.flatMap (fun c => G.pre (c.2 - c.1 + 1) c.1 c.2) ++ rest).length + 1 ≤ f →
          G.parse hn f i j (cs.flatMap (fun c => G.pre (c.2 - c.1 + 1) c.1 c.2) ++ rest) =
            (cs.map fun c => (c, G.build hn (c.2 - c.1 + 1) c.1 c.2), rest) from
        H _ (fun c hc => hc) hpw f hf
      intro cs
      induction cs with
      | nil =>
        intro _ _ f hf
        simp only [List.flatMap_nil, List.nil_append, List.map_nil]
        exact parse_nil hn (by omega) hrest
      | cons c cs ihc =>
        intro hsub hpwc f hf
        have hc := hsub c (by simp)
        have hcS := (hall c hc).1
        have hcb := Chain.bounds hch c hc
        have hsz := child_size hch hc (hall c hc).2.1
        rw [List.pairwise_cons] at hpwc
        obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        -- the preorder of `c`
        have hprec : G.pre (c.2 - c.1 + 1) c.1 c.2 =
            c :: (kidsOf G c.1 c.2).flatMap (fun e => G.pre (e.2 - e.1 + 1) e.1 e.2) := by
          by_cases hcc : c.1 = c.2
          · rw [pre_succ, if_pos hcc]
            simp only [kidsOf, hcc, ite_true, List.flatMap_nil]
            exact congrArg (· :: []) (Prod.ext hcc.symm rfl)
          · have hclt : c.1 < c.2 := Nat.lt_of_le_of_ne hcS.1 hcc
            obtain ⟨hch', hall'⟩ := children_chain hF hclt hcS.2.1 hcS
            rw [show c.2 - c.1 + 1 = (c.2 - c.1) + 1 by omega, pre_succ, if_neg hcc]
            simp only [kidsOf, hcc, ite_false]
            congr 1
            apply flatMap_congr_mem
            intro e he
            have := child_size hch' he (hall' e he).2.1
            exact pre_fuel hF _ _ e.1 e.2 (hall' e he).1 (by omega) (by omega)
        have hlist : (c :: cs).flatMap (fun c => G.pre (c.2 - c.1 + 1) c.1 c.2) ++ rest =
            c :: ((kidsOf G c.1 c.2).flatMap (fun e => G.pre (e.2 - e.1 + 1) e.1 e.2) ++
              (cs.flatMap (fun c => G.pre (c.2 - c.1 + 1) c.1 c.2) ++ rest)) := by
          rw [List.flatMap_cons, hprec]; simp
        rw [hlist] at hf ⊢
        simp only [parse]
        rw [if_pos ⟨hcb.1, hcb.2.2⟩]
        -- the children of `c`
        have hrest' : HeadOut c.1 c.2 (cs.flatMap (fun c => G.pre (c.2 - c.1 + 1) c.1 c.2) ++ rest) := by
          intro p r hpr hin
          cases cs with
          | nil =>
            simp only [List.flatMap_nil, List.nil_append] at hpr
            exact hrest p r hpr ⟨by omega, by omega⟩
          | cons c' cs' =>
            have hc' := hsub c' (by simp)
            have hc'S := (hall c' hc').1
            have hprec' : (G.pre (c'.2 - c'.1 + 1) c'.1 c'.2).head? = some c' := by
              rw [show c'.2 - c'.1 + 1 = (c'.2 - c'.1) + 1 by omega]
              simp only [pre]; split <;> rfl
            have : p = c' := by
              rw [List.flatMap_cons, List.append_assoc] at hpr
              cases hq : G.pre (c'.2 - c'.1 + 1) c'.1 c'.2 with
              | nil => rw [hq] at hprec'; simp at hprec'
              | cons q qs =>
                rw [hq] at hpr hprec'
                simp at hpr hprec'
                rw [← hprec', hpr.1]
            subst this
            have := hpwc.1 p (by simp)
            have := hc'S.1
            omega
        have hk := ih c.1 c.2 (by omega) hcS f
          (cs.flatMap (fun c => G.pre (c.2 - c.1 + 1) c.1 c.2) ++ rest)
          (by simp only [List.length_cons] at hf; omega) hrest'
        rw [hk]
        simp only
        rw [mkNode_eq hn hF hcS]
        have hs := ihc (fun c' hc' => hsub c' (by simp [hc'])) hpwc.2 f (by
          simp only [List.length_cons, List.length_append] at hf ⊢; omega)
        rw [hs]
        rw [show c.2 - c.1 + 1 = c.2 - c.1 + 1 from rfl]
        simp [List.map_cons]

/-- **Algo 7 builds `mdTree`** from the sorted list of strong intervals. -/
theorem algo7_eq (hF : FactId G) {SL : List (Nat × Nat)} (hSL : SL = G.pre n 0 (n - 1)) :
    G.algo7 hn SL = G.mdTree hn := by
  have hroot : G.SI 0 (n - 1) :=
    ⟨Nat.zero_le _, by omega, G.isStrong_univ.congr fun v => by
      simp only [VSet.univ, rng, true_iff]; omega⟩
  have hpre : G.pre n 0 (n - 1) =
      (0, n - 1) :: (kidsOf G 0 (n - 1)).flatMap (fun e => G.pre (e.2 - e.1 + 1) e.1 e.2) := by
    have hfu : G.pre n 0 (n - 1) = G.pre ((n - 1) + 1) 0 (n - 1) :=
      congrArg (fun f => G.pre f 0 (n - 1)) (by omega)
    rw [hfu, pre_succ]
    by_cases h0 : 0 = n - 1
    · rw [if_pos h0]; simp [kidsOf, h0]
    · have hlt : 0 < n - 1 := by omega
      obtain ⟨hch, hall⟩ := children_chain hF hlt hroot.2.1 hroot
      rw [if_neg h0]
      simp only [kidsOf, h0, ite_false]
      congr 1
      apply flatMap_congr_mem
      intro e he
      have := child_size hch he (hall e he).2.1
      exact pre_fuel hF _ _ e.1 e.2 (hall e he).1 (by omega) (by omega)
  unfold algo7
  rw [hSL, hpre]
  simp only [List.tail_cons]
  have hp := parse_pre hn hF (n - 1) 0 (n - 1) (by omega) hroot
    (((0, n - 1) :: (kidsOf G 0 (n - 1)).flatMap (fun e => G.pre (e.2 - e.1 + 1) e.1 e.2)).length + 1)
    [] (by simp) (fun p r h => by simp at h)
  simp only [List.append_nil] at hp
  rw [hp, mkNode_eq hn hF hroot]
  unfold mdTree
  exact build_fuel hn hF _ _ 0 (n - 1) hroot (by omega) (by omega)

/-- **The computed phase-2 tree is the modular decomposition tree** (of the
positional graph of a factorizing permutation). -/
theorem algo2Tree_eq (hF : FactId G) : G.algo2Tree hn = G.mdTree hn := by
  have hroot : G.SI 0 (n - 1) :=
    ⟨Nat.zero_le _, by omega, G.isStrong_univ.congr fun v => by
      simp only [VSet.univ, rng, true_iff]; omega⟩
  apply algo7_eq hn hF
  apply eq_of_sorted (sortStrong_sorted _) (pre_sorted hF n 0 (n - 1) hroot (by omega))
  intro x
  rw [mem_sortStrong, mem_pre hF n 0 (n - 1) hroot (by omega)]
  have := algo6_canonical (G := G) hF hn x.1 x.2
  rw [show ((x.1, x.2) : Nat × Nat) = x from rfl] at this
  rw [this]
  constructor
  · intro h; exact ⟨h, Nat.zero_le _, by have := h.2.1; omega⟩
  · exact fun h => h.1

theorem algo2Tree_isMDTree (hF : FactId G) : G.IsMDTree (G.algo2Tree hn) := by
  rw [algo2Tree_eq hn hF]; exact mdTree_isMDTree hn hF

end ParseProof

end Graph

end ModularDecomposition
