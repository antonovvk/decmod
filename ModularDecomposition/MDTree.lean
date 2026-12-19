import ModularDecomposition.StrongIntervals
import ModularDecomposition.Tree

/-!
# Phase 2, tree: the inclusion tree of strong intervals is the MD tree

Given a factorizing order (`FactId G`, vertices numbered by position), `algo2`
builds the tree of strong intervals and types its nodes (`typenoeud`).  Here:

* `kids i j`: the children of the strong interval `[i, j]`, scanned from left to
  right: from position `p`, take the longest strong proper interval `[p, q]`
  (`maxEnd`), then continue from `q + 1`;
* `kind i j`: the test of `typenoeud`: if the first two children together form a
  module, the node is degenerate: series if the first vertex of the first child is
  adjacent to the last vertex of the second child, parallel otherwise; else prime;
* `build`: the tree; `mdTree G := build … 0 (n-1)`.

Main theorem `mdTree_isMDTree`: `FactId G → IsMDTree G (mdTree G)`.

Here the strong intervals are taken as given (classical choice); pass 2D will
show that the linear-time procedures of `dm.c` compute the same ones.
-/

namespace ModularDecomposition

open VSet Node

namespace Graph

variable {n : Nat} (G : Graph (Fin n))

open Classical

/-- `[p, q]` is a (nonempty) strong interval. -/
def SI (p q : Nat) : Prop := p ≤ q ∧ q < n ∧ G.IsStrong (rng (n := n) p q)

/-- The longest strong interval `[p, q]` with `q ≤ j`, other than `[i, j]` itself. -/
noncomputable def maxEnd (i j p : Nat) : Nat := go j (j - p)
where
  go (q : Nat) : Nat → Nat
    | 0 => q
    | f + 1 => if G.SI p q ∧ ¬ (p = i ∧ q = j) then q else go (q - 1) f

/-- Left-to-right scan of the children of `[i, j]`, starting at `p`. -/
noncomputable def kids (i j : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | f + 1, p => if j < p then [] else (p, G.maxEnd i j p) :: kids i j f (G.maxEnd i j p + 1)

/-- The children of `[i, j]`. -/
noncomputable def children (i j : Nat) : List (Nat × Nat) := G.kids i j (j - i + 1) i

/-- `typenoeud`: type of the node `[i, j]` from its first two children. -/
noncomputable def kind (i j : Nat) : Kind :=
  match G.children i j with
  | (p1, _) :: (_, q2) :: _ =>
    if G.IsModule (rng (n := n) p1 q2) then
      (if ∃ (h1 : p1 < n) (h2 : q2 < n), G.adj ⟨p1, h1⟩ ⟨q2, h2⟩ then .series else .parallel)
    else .prime
  | _ => .prime

/-- The tree of strong intervals below `[i, j]` (`f` is fuel). -/
noncomputable def build (hn : 0 < n) : Nat → Nat → Nat → Node (Fin n)
  | 0, i, _ => .leaf ⟨i % n, Nat.mod_lt _ hn⟩
  | f + 1, i, j =>
    if i = j then .leaf ⟨i % n, Nat.mod_lt _ hn⟩
    else .node (G.kind i j) ((G.children i j).map fun c => build hn f c.1 c.2)

/-- **The modular decomposition tree computed by phase 2.** -/
noncomputable def mdTree (hn : 0 < n) : Node (Fin n) := G.build hn n 0 (n - 1)

variable {G}

/-! ### Strong sets are intervals with bounds in `Fin n` -/

theorem FactId.interval (hF : FactId G) {T : VSet (Fin n)} (hT : G.IsStrong T)
    (hne : ∃ v, T v) : ∃ a b, a ≤ b ∧ b < n ∧ VSet.Eqv T (rng a b) := by
  obtain ⟨a, b', hab⟩ := hF T hT hne
  obtain ⟨v, hv⟩ := hne
  have hv' := (hab v).1 hv
  simp only [rng] at hv'
  refine ⟨a, min b' (n - 1), by omega, by omega, fun x => ?_⟩
  rw [hab x]; simp only [rng]; omega

theorem si_single {p : Nat} (hp : p < n) : G.SI p p := by
  refine ⟨Nat.le_refl _, hp, (G.isStrong_single ⟨p, hp⟩).congr fun v => ?_⟩
  simp only [VSet.single, rng, Fin.ext_iff]; omega

theorem si_of_strong {T : VSet (Fin n)} (hT : G.IsStrong T) {a b : Nat} (hab : a ≤ b)
    (hbn : b < n) (h : VSet.Eqv T (rng a b)) : G.SI a b :=
  ⟨hab, hbn, hT.congr h⟩

/-! ### `maxEnd` -/

theorem maxEnd_go_spec {i j p : Nat} (hP : G.SI p p ∧ ¬ (p = i ∧ p = j)) :
    ∀ f q, p ≤ q → q - p ≤ f →
      p ≤ maxEnd.go G i j p q f ∧ maxEnd.go G i j p q f ≤ q ∧
      (G.SI p (maxEnd.go G i j p q f) ∧ ¬ (p = i ∧ maxEnd.go G i j p q f = j)) ∧
      ∀ q', maxEnd.go G i j p q f < q' → q' ≤ q → ¬ (G.SI p q' ∧ ¬ (p = i ∧ q' = j)) := by
  intro f
  induction f with
  | zero =>
    intro q hpq hf
    have : q = p := by omega
    subst this
    simp only [maxEnd.go]
    exact ⟨Nat.le_refl _, Nat.le_refl _, hP, fun q' h1 h2 => absurd h2 (by omega)⟩
  | succ f ih =>
    intro q hpq hf
    simp only [maxEnd.go]
    by_cases hq : G.SI p q ∧ ¬ (p = i ∧ q = j)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hq)]
      exact ⟨hpq, Nat.le_refl _, hq, fun q' h1 h2 => absurd h2 (by omega)⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hq)]
      have hpq' : p < q := by
        refine Nat.lt_of_le_of_ne hpq fun e => ?_
        subst e; exact hq hP
      obtain ⟨h1, h2, h3, h4⟩ := ih (q - 1) (by omega) (by omega)
      refine ⟨h1, by omega, h3, fun q' hq1 hq2 => ?_⟩
      by_cases e : q' = q
      · subst e; exact hq
      · exact h4 q' hq1 (by omega)

theorem maxEnd_spec {i j p : Nat} (hpj : p ≤ j) (hP : G.SI p p ∧ ¬ (p = i ∧ p = j)) :
    p ≤ G.maxEnd i j p ∧ G.maxEnd i j p ≤ j ∧
      (G.SI p (G.maxEnd i j p) ∧ ¬ (p = i ∧ G.maxEnd i j p = j)) ∧
      ∀ q', G.maxEnd i j p < q' → q' ≤ j → ¬ (G.SI p q' ∧ ¬ (p = i ∧ q' = j)) :=
  maxEnd_go_spec hP (j - p) j hpj (Nat.le_refl _)

/-! ### Chains of consecutive intervals -/

/-- `cs` cuts `[p, j]` into consecutive nonempty intervals. -/
def Chain : Nat → Nat → List (Nat × Nat) → Prop
  | p, j, [] => p = j + 1
  | p, j, c :: cs => c.1 = p ∧ c.1 ≤ c.2 ∧ Chain (c.2 + 1) j cs

theorem Chain.le : ∀ {p j : Nat} {cs : List (Nat × Nat)}, Chain p j cs → p ≤ j + 1
  | _, _, [], h => by simp only [Chain] at h; omega
  | _, _, _ :: _, ⟨h1, h2, h3⟩ => by have := Chain.le h3; omega

theorem Chain.bounds : ∀ {p j : Nat} {cs : List (Nat × Nat)}, Chain p j cs →
    ∀ c ∈ cs, p ≤ c.1 ∧ c.1 ≤ c.2 ∧ c.2 ≤ j
  | _, _, [], _, _, hc => by simp at hc
  | _, _, d :: cs, ⟨h1, h2, h3⟩, c, hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · have := Chain.le h3; omega
    · have := Chain.bounds h3 c hc; omega

theorem Chain.range : ∀ {p j : Nat} {cs : List (Nat × Nat)}, Chain p j cs →
    List.range' p (j + 1 - p) = (cs.map fun c => List.range' c.1 (c.2 + 1 - c.1)).flatten
  | _, _, [], h => by simp only [Chain] at h; subst h; simp
  | p, j, c :: cs, ⟨h1, h2, h3⟩ => by
    have hle := Chain.le h3
    rw [List.map_cons, List.flatten_cons, ← Chain.range h3, h1]
    have := @List.range'_append_1 p (c.2 + 1 - p) (j + 1 - (c.2 + 1))
    rw [show p + (c.2 + 1 - p) = c.2 + 1 by omega,
      show c.2 + 1 - p + (j + 1 - (c.2 + 1)) = j + 1 - p by omega] at this
    exact this.symm

theorem Chain.mem : ∀ {p j : Nat} {cs : List (Nat × Nat)}, Chain p j cs →
    ∀ v, p ≤ v → v ≤ j → ∃ c ∈ cs, c.1 ≤ v ∧ v ≤ c.2
  | _, _, [], h, v, h1, h2 => by simp only [Chain] at h; omega
  | _, _, c :: cs, ⟨e1, e2, e3⟩, v, h1, h2 => by
    by_cases hv : v ≤ c.2
    · exact ⟨c, by simp, by omega, hv⟩
    · obtain ⟨d, hd, hd1, hd2⟩ := Chain.mem e3 v (by omega) h2
      exact ⟨d, List.mem_cons_of_mem _ hd, hd1, hd2⟩

theorem Chain.lt_of_lt : ∀ {p j : Nat} {cs : List (Nat × Nat)}, Chain p j cs →
    ∀ (a b : Nat) (ha : a < cs.length) (hb : b < cs.length), a < b → cs[a].2 < cs[b].1
  | _, _, [], _, _, _, ha, _, _ => by simp at ha
  | _, _, c :: cs, ⟨e1, e2, e3⟩, a, b, ha, hb, hab => by
    cases b with
    | zero => omega
    | succ b =>
      cases a with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        have := Chain.bounds e3 (cs[b]'(by simp at hb; omega)) (List.getElem_mem _)
        omega
      | succ a =>
        simp only [List.getElem_cons_succ]
        exact Chain.lt_of_lt e3 a b (by simp at ha; omega) (by simp at hb; omega) (by omega)

/-! ### The children scan -/

section Kids

variable {i j : Nat}

/-- No proper strong subinterval of `[i, j]` straddles position `p`. -/
def Boundary (G : Graph (Fin n)) (i j p : Nat) : Prop :=
  ∀ a b, G.SI a b → i ≤ a → b ≤ j → ¬ (a = i ∧ b = j) → a < p → b < p

theorem children_spec (hF : FactId G) (hij : i < j) (hjn : j < n) (hS : G.SI i j) :
    ∀ f p, i ≤ p → p ≤ j + 1 → j + 1 - p ≤ f → Boundary G i j p →
      Chain p j (G.kids i j f p) ∧
      ∀ c ∈ G.kids i j f p, G.SI c.1 c.2 ∧ ¬ (c.1 = i ∧ c.2 = j) ∧
        G.IsChild (rng (n := n) i j) (rng (n := n) c.1 c.2) := by
  intro f
  induction f with
  | zero =>
    intro p _ hp hf _
    have : p = j + 1 := by omega
    subst this
    simp [kids, Chain]
  | succ f ih =>
    intro p hip hp hf hB
    by_cases hjp : j < p
    · have : p = j + 1 := by omega
      subst this
      simp [kids, hjp, Chain]
    · simp only [kids, hjp, ↓reduceIte]
      have hP : G.SI p p ∧ ¬ (p = i ∧ p = j) := ⟨si_single (by omega), by omega⟩
      obtain ⟨hr1, hr2, ⟨hrS, hrne⟩, hrmax⟩ := maxEnd_spec (G := G) (i := i) (by omega) hP
      -- the next boundary
      have hB' : Boundary G i j (G.maxEnd i j p + 1) := by
        intro a b hab hia hbj hne hap
        refine Classical.byContradiction fun hb => ?_
        by_cases hap' : a < p
        · have := hB a b hab hia hbj hne hap'; omega
        · by_cases hpa : a = p
          · subst hpa
            exact hrmax b (by omega) hbj ⟨hab, hne⟩
          · -- `[p, r]` and `[a, b]` would overlap
            apply hrS.2.2.2 _ hab.2.2.1
            refine ⟨⟨⟨a, by omega⟩, ⟨by simp; omega, by simp; omega⟩,
              ⟨by simp, by simp; omega⟩⟩,
              ⟨⟨p, by omega⟩, ⟨by simp, by simp; omega⟩, by simp [rng]; omega⟩,
              ⟨⟨b, hab.2.1⟩, ⟨by simp; omega, by simp⟩, by simp [rng]; omega⟩⟩
      obtain ⟨hch, hall⟩ := ih (G.maxEnd i j p + 1) (by omega) (by omega) (by omega) hB'
      refine ⟨⟨rfl, hr1, hch⟩, ?_⟩
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · refine ⟨hrS, hrne, ⟨hrS.2.2, ?_, ?_, ?_, ?_⟩⟩
        · intro v hv; simp only [rng] at hv ⊢; omega
        · exact ⟨⟨p, by omega⟩, by simp [rng]; omega⟩
        · by_cases hpi : p = i
          · exact ⟨⟨j, hjn⟩, by simp [rng]; omega, by simp [rng]; omega⟩
          · exact ⟨⟨i, by omega⟩, by simp [rng]; omega, by simp [rng]; omega⟩
        · -- maximality
          intro T hT hrT hTS hTp
          obtain ⟨a, b, hab, hbn, hTab⟩ := hF.interval hT ⟨⟨p, by omega⟩, hrT _ (by simp [rng]; omega)⟩
          have hpT := (hTab ⟨p, by omega⟩).1 (hrT _ (by simp [rng]; omega))
          have hrT' := (hTab ⟨G.maxEnd i j p, by omega⟩).1 (hrT _ (by simp [rng]; omega))
          have haS := hTS ⟨a, by omega⟩ ((hTab _).2 (by simp [rng]; omega))
          have hbS := hTS ⟨b, hbn⟩ ((hTab _).2 (by simp [rng]; omega))
          simp only [rng] at hpT hrT' haS hbS
          have hne : ¬ (a = i ∧ b = j) := by
            rintro ⟨rfl, rfl⟩
            obtain ⟨s, hs, hsT⟩ := hTp
            exact hsT ((hTab s).2 hs)
          have hSI := si_of_strong hT hab hbn hTab
          have hap : a = p := by
            refine Classical.byContradiction fun h => ?_
            have := hB a b hSI (by omega) (by omega) hne (by omega)
            omega
          subst hap
          have hbr : b ≤ G.maxEnd i j a := Classical.byContradiction fun h =>
            hrmax b (by omega) (by omega) ⟨hSI, hne⟩
          intro v hv
          have := (hTab v).1 hv
          simp only [rng] at this ⊢; omega
      · exact hall c hc

theorem children_chain (hF : FactId G) (hij : i < j) (hjn : j < n) (hS : G.SI i j) :
    Chain i j (G.children i j) ∧
      ∀ c ∈ G.children i j, G.SI c.1 c.2 ∧ ¬ (c.1 = i ∧ c.2 = j) ∧
        G.IsChild (rng (n := n) i j) (rng (n := n) c.1 c.2) :=
  children_spec hF hij hjn hS _ i (Nat.le_refl _) (by omega) (by omega)
    (fun _ _ _ hia _ _ hai => absurd hai (by omega))

theorem children_length (hF : FactId G) (hij : i < j) (hjn : j < n) (hS : G.SI i j) :
    ∃ p1 q1 p2 q2 rest, G.children i j = (p1, q1) :: (p2, q2) :: rest ∧ p1 = i ∧ p2 = q1 + 1 := by
  obtain ⟨hch, hall⟩ := children_chain hF hij hjn hS
  match hc : G.children i j, hch, hall with
  | [], h, _ => simp only [Chain] at h; omega
  | [(p1, q1)], ⟨e1, e2, e3⟩, hall' =>
    simp only [Chain] at e3
    have := (hall' (p1, q1) (by simp)).2.1
    simp only at e1 e3 this
    omega
  | (p1, q1) :: (p2, q2) :: rest, ⟨e1, e2, e3, _⟩, _ =>
    exact ⟨p1, q1, p2, q2, rest, rfl, e1, e3⟩

end Kids

/-! ### Leaves and vertex sets of `build` -/

section Build

variable (hn : 0 < n)

theorem leavesList_map_val {α : Type} (g : α → Node (Fin n)) : ∀ cs : List α,
    (leavesList (cs.map g)).map Fin.val = (cs.map fun c => (g c).leaves.map Fin.val).flatten
  | [] => by simp
  | c :: cs => by simp [leavesList_map_val g cs]

theorem child_size {i j : Nat} {c : Nat × Nat} (hch : Chain i j (G.children i j))
    (hc : c ∈ G.children i j) (hne : ¬ (c.1 = i ∧ c.2 = j)) : c.2 - c.1 + 1 ≤ j - i := by
  have := Chain.bounds hch c hc
  omega

theorem build_leaves (hF : FactId G) : ∀ f i j, G.SI i j → j - i + 1 ≤ f →
    (G.build hn f i j).leaves.map Fin.val = List.range' i (j + 1 - i) := by
  intro f
  induction f with
  | zero => intro i j _ hf; omega
  | succ f ih =>
    intro i j hS hf
    by_cases hij : i = j
    · subst hij
      simp only [build, ↓reduceIte, leaves_leaf, List.map_cons, List.map_nil]
      rw [Nat.mod_eq_of_lt hS.2.1, show i + 1 - i = 1 by omega]
      rfl
    · have hlt : i < j := Nat.lt_of_le_of_ne hS.1 hij
      obtain ⟨hch, hall⟩ := children_chain hF hlt hS.2.1 hS
      simp only [build, hij, ↓reduceIte, leaves_node]
      rw [leavesList_map_val, Chain.range hch]
      congr 1
      apply List.map_congr_left
      intro c hc
      have hsz := child_size hch hc (hall c hc).2.1
      exact ih c.1 c.2 (hall c hc).1 (by omega)

theorem mem_iff_val {l : List (Fin n)} {v : Fin n} : v ∈ l ↔ v.val ∈ l.map Fin.val := by
  constructor
  · exact fun h => List.mem_map_of_mem h
  · intro h
    obtain ⟨w, hw, e⟩ := List.mem_map.1 h
    exact (Fin.ext e) ▸ hw

theorem build_vset (hF : FactId G) {f i j : Nat} (hS : G.SI i j) (hf : j - i + 1 ≤ f) :
    VSet.Eqv (G.build hn f i j).vset (rng i j) := by
  intro v
  simp only [vset]
  rw [mem_iff_val, build_leaves hn hF f i j hS hf, List.mem_range'_1]
  simp only [rng]; omega

theorem IsSubtree.inv_node {k : Kind} {cs : List (Node (Fin n))} {s : Node (Fin n)}
    (h : (Node.node k cs).IsSubtree s) : s = .node k cs ∨ ∃ c ∈ cs, c.IsSubtree s := by
  cases h with
  | refl => exact Or.inl rfl
  | child hc h => exact Or.inr ⟨_, hc, h⟩

theorem IsSubtree.inv_leaf {v : Fin n} {s : Node (Fin n)} (h : (Node.leaf v).IsSubtree s) :
    s = .leaf v := by
  cases h with
  | refl => rfl

/-! ### Labels -/

theorem kind_labelOK (hF : FactId G) {i j : Nat} (hij : i < j) (hjn : j < n) (hS : G.SI i j)
    (g : Nat × Nat → Node (Fin n))
    (hg : ∀ c ∈ G.children i j, VSet.Eqv (g c).vset (rng c.1 c.2)) :
    G.LabelOK (G.kind i j) ((G.children i j).map g) := by
  obtain ⟨hch, hall⟩ := children_chain hF hij hjn hS
  have hSs : G.IsStrong (rng (n := n) i j) := hS.2.2
  -- facts by index
  have vsetIdx : ∀ (a : Nat) (ha : a < ((G.children i j).map g).length),
      VSet.Eqv (((G.children i j).map g)[a]).vset
        (rng ((G.children i j)[a]'(by simpa using ha)).1 ((G.children i j)[a]'(by simpa using ha)).2) := by
    intro a ha
    rw [List.getElem_map]
    exact hg _ (List.getElem_mem _)
  have childIdx : ∀ (a : Nat) (ha : a < (G.children i j).length),
      G.IsChild (rng (n := n) i j) (rng ((G.children i j)[a]).1 ((G.children i j)[a]).2) :=
    fun a ha => (hall _ (List.getElem_mem _)).2.2
  have disjIdx : ∀ (a b : Nat) (ha : a < (G.children i j).length)
      (hb : b < (G.children i j).length), a ≠ b →
      VSet.Disjoint (rng (n := n) ((G.children i j)[a]).1 ((G.children i j)[a]).2)
        (rng ((G.children i j)[b]).1 ((G.children i j)[b]).2) := by
    intro a b ha hb hab v hva hvb
    simp only [rng] at hva hvb
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · have := Chain.lt_of_lt hch a b ha hb h; omega
    · have := Chain.lt_of_lt hch b a hb ha h; omega
  have coverIdx : ∀ v : Fin n, rng (n := n) i j v → ∃ (a : Nat) (ha : a < (G.children i j).length),
      rng ((G.children i j)[a]).1 ((G.children i j)[a]).2 v := by
    intro v hv
    simp only [rng] at hv
    obtain ⟨c, hc, h1, h2⟩ := Chain.mem hch v.val hv.1 hv.2
    obtain ⟨a, ha, e⟩ := List.mem_iff_getElem.1 hc
    exact ⟨a, ha, by rw [e]; exact ⟨h1, h2⟩⟩
  obtain ⟨p1, q1, p2, q2, rest, hc, hp1, hp2⟩ := children_length hF hij hjn hS
  have hlen : 2 ≤ (G.children i j).length := by rw [hc]; simp
  have h0 := childIdx 0 (by omega)
  have h1 := childIdx 1 (by omega)
  have d01 := disjIdx 0 1 (by omega) (by omega) (by omega)
  simp only [hc, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 d01
  have hq1 : p1 ≤ q1 := (hall (p1, q1) (by rw [hc]; simp)).1.1
  have hq2 : p2 ≤ q2 := (hall (p2, q2) (by rw [hc]; simp)).1.1
  have hq2n : q2 < n := (hall (p2, q2) (by rw [hc]; simp)).1.2.1
  have hq2j : q2 ≤ j := (Chain.bounds hch (p2, q2) (by rw [hc]; simp)).2.2
  have hunion : VSet.Eqv (rng (n := n) p1 q2) (VSet.union (rng p1 q1) (rng p2 q2)) := by
    intro v; simp only [rng, VSet.union]; omega
  have hp1C : rng (n := n) p1 q1 ⟨p1, by omega⟩ := ⟨Nat.le_refl _, hq1⟩
  have hq2C : rng (n := n) p2 q2 ⟨q2, hq2n⟩ := ⟨hq2, Nat.le_refl _⟩
  have hkind : G.kind i j = if G.IsModule (rng (n := n) p1 q2) then
      (if ∃ (h1 : p1 < n) (h2 : q2 < n), G.adj ⟨p1, h1⟩ ⟨q2, h2⟩ then Kind.series
        else Kind.parallel) else Kind.prime := by
    simp only [kind, hc]
  by_cases hcon : G.Connected (rng (n := n) i j)
  · by_cases hcon' : G.compl.Connected (rng (n := n) i j)
    · -- prime
      have hnm : ¬ G.IsModule (rng (n := n) p1 q2) := fun hm =>
        IsChild.union_not_module mem_finRange' hSs hcon hcon' h0 h1 d01
          (hm.congr hunion)
      rw [hkind, ite_eq_right_of_eq_false _ _ (eq_false hnm)]
      have hp1S : rng (n := n) i j ⟨p1, by omega⟩ := by simp only [rng]; omega
      have hp2S : rng (n := n) i j ⟨p2, by omega⟩ := by simp only [rng]; omega
      have hp2C : ¬ rng (n := n) p1 q1 ⟨p2, by omega⟩ := by simp only [rng]; omega
      -- the vertices outside the first child are in another child
      have other : ∀ y : Fin n, rng (n := n) i j y → ¬ rng (n := n) p1 q1 y →
          ∃ (b : Nat) (hb : b < (G.children i j).length), b ≠ 0 ∧
            rng ((G.children i j)[b]).1 ((G.children i j)[b]).2 y := by
        intro y hy hyC
        obtain ⟨b, hb, hyb⟩ := coverIdx y hy
        refine ⟨b, hb, fun e => ?_, hyb⟩
        subst e
        simp only [hc, List.getElem_cons_zero] at hyb
        exact hyC hyb
      have hcov : ∀ v, rng (n := n) i j v →
          rng (n := n) p1 q1 v ∨ (fun v => rng (n := n) i j v ∧ ¬ rng (n := n) p1 q1 v) v := by
        intro v hv
        by_cases h : rng (n := n) p1 q1 v
        · exact Or.inl h
        · exact Or.inr ⟨hv, h⟩
      have hXY : ∀ a, rng (n := n) p1 q1 a →
          ¬ (fun v => rng (n := n) i j v ∧ ¬ rng (n := n) p1 q1 v) a := fun _ h h' => h'.2 h
      have c0 : rng ((G.children i j)[0]'(by omega)).1 ((G.children i j)[0]'(by omega)).2 =
          rng (n := n) p1 q1 := by simp only [hc, List.getElem_cons_zero]
      refine ⟨?_, ?_⟩
      · refine Classical.byContradiction fun hno => ?_
        refine not_connected_of_no_edges hcov ?_ hXY hp1S hp1C hp2S ⟨hp2S, hp2C⟩ hcon
        intro x y hx ⟨hy, hyC⟩ hxy
        obtain ⟨b, hb, hb0, hyb⟩ := other y hy hyC
        apply hno
        refine ⟨0, b, by simp; omega, by simpa using hb, Ne.symm hb0, x, y, ?_, ?_, hxy⟩
        · exact (vsetIdx 0 (by simp; omega) x).2 (by rw [c0]; exact hx)
        · exact (vsetIdx b (by simpa using hb) y).2 hyb
      · refine Classical.byContradiction fun hno => ?_
        refine not_connected_of_no_edges (G := G.compl) hcov ?_ hXY hp1S hp1C hp2S
          ⟨hp2S, hp2C⟩ hcon'
        intro x y hx ⟨hy, hyC⟩ hxy
        obtain ⟨b, hb, hb0, hyb⟩ := other y hy hyC
        apply hno
        refine ⟨0, b, by simp; omega, by simpa using hb, Ne.symm hb0, x, y, ?_, ?_, hxy.1⟩
        · exact (vsetIdx 0 (by simp; omega) x).2 (by rw [c0]; exact hx)
        · exact (vsetIdx b (by simpa using hb) y).2 hyb
    · -- series: the children are the co-components
      have hSc : G.compl.IsStrong (rng (n := n) i j) := (G.isStrong_compl_iff _).2 hSs
      have h0' := isChild_compl_iff.2 h0
      have h1' := isChild_compl_iff.2 h1
      have hm : G.IsModule (rng (n := n) p1 q2) :=
        ((G.isModule_compl_iff _).1 (IsChild.union_isModule hSc hcon' h0' h1')).congr
          (fun v => (hunion v).symm)
      have hadj : ∃ (h1 : p1 < n) (h2 : q2 < n), G.adj ⟨p1, h1⟩ ⟨q2, h2⟩ := by
        refine ⟨by omega, hq2n, Classical.byContradiction fun h => ?_⟩
        apply IsChild.no_edge hSc hcon' h0' h1' d01 hp1C hq2C
        refine ⟨h, fun e => ?_⟩
        have := congrArg Fin.val e; simp at this; omega
      rw [hkind, ite_eq_left_of_eq_true _ _ (eq_true hm),
        ite_eq_left_of_eq_true _ _ (eq_true hadj)]
      intro a b ha hb hab x y hx hy
      have ha' : a < (G.children i j).length := by simpa using ha
      have hb' : b < (G.children i j).length := by simpa using hb
      have hxa := (vsetIdx a ha x).1 hx
      have hyb := (vsetIdx b hb y).1 hy
      refine Classical.byContradiction fun h => ?_
      apply IsChild.no_edge hSc hcon' (isChild_compl_iff.2 (childIdx a ha'))
        (isChild_compl_iff.2 (childIdx b hb')) (disjIdx a b ha' hb' hab) hxa hyb
      exact ⟨h, fun e => disjIdx a b ha' hb' hab x hxa (e ▸ hyb)⟩
  · -- parallel: the children are the components
    have hm : G.IsModule (rng (n := n) p1 q2) :=
      (IsChild.union_isModule hSs hcon h0 h1).congr (fun v => (hunion v).symm)
    have hadj : ¬ ∃ (h1 : p1 < n) (h2 : q2 < n), G.adj ⟨p1, h1⟩ ⟨q2, h2⟩ := by
      rintro ⟨_, _, h⟩
      exact IsChild.no_edge hSs hcon h0 h1 d01 hp1C hq2C h
    rw [hkind, ite_eq_left_of_eq_true _ _ (eq_true hm),
      ite_eq_right_of_eq_false _ _ (eq_false hadj)]
    intro a b ha hb hab x y hx hy
    have ha' : a < (G.children i j).length := by simpa using ha
    have hb' : b < (G.children i j).length := by simpa using hb
    exact IsChild.no_edge hSs hcon (childIdx a ha') (childIdx b hb') (disjIdx a b ha' hb' hab)
      ((vsetIdx a ha x).1 hx) ((vsetIdx b hb y).1 hy)

/-! ### Every node is a strong module with a correct label -/

theorem build_good (hF : FactId G) : ∀ f i j, G.SI i j → j - i + 1 ≤ f →
    ∀ s, (G.build hn f i j).IsSubtree s →
      G.IsStrong s.vset ∧ ∀ k cs, s = .node k cs → 2 ≤ cs.length ∧ G.LabelOK k cs := by
  intro f
  induction f with
  | zero => intro i j _ hf; omega
  | succ f ih =>
    intro i j hS hf s hs
    by_cases hij : i = j
    · subst hij
      simp only [build, ↓reduceIte] at hs
      have := IsSubtree.inv_leaf hs
      subst this
      refine ⟨(G.isStrong_single ⟨i % n, Nat.mod_lt _ hn⟩).congr fun v => ?_,
        fun k cs h => by cases h⟩
      simp [VSet.single, vset]
    · have hlt : i < j := Nat.lt_of_le_of_ne hS.1 hij
      obtain ⟨hch, hall⟩ := children_chain hF hlt hS.2.1 hS
      simp only [build, hij, ↓reduceIte] at hs
      rcases IsSubtree.inv_node hs with rfl | ⟨c, hc, hcs⟩
      · refine ⟨hS.2.2.congr fun v => ?_, fun k cs h => ?_⟩
        · have := build_vset hn hF hS hf v
          simp only [build, hij, ↓reduceIte] at this
          exact this.symm
        · injection h with hk hcs
          subst hk; subst hcs
          obtain ⟨p1, q1, p2, q2, rest, hc', _, _⟩ := children_length hF hlt hS.2.1 hS
          refine ⟨by rw [List.length_map, hc']; simp, ?_⟩
          apply kind_labelOK hF hlt hS.2.1 hS
          intro d hd
          have hsz := child_size hch hd (hall d hd).2.1
          exact build_vset hn hF (hall d hd).1 (by omega)
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
        have hsz := child_size hch hd (hall d hd).2.1
        exact ih d.1 d.2 (hall d hd).1 (by omega) s hcs

/-! ### Every strong module is a node -/

theorem build_complete (hF : FactId G) : ∀ f i j, G.SI i j → j - i + 1 ≤ f →
    ∀ a b, G.SI a b → i ≤ a → b ≤ j →
      ∃ s, (G.build hn f i j).IsSubtree s ∧ VSet.Eqv (rng a b) s.vset := by
  intro f
  induction f with
  | zero => intro i j _ hf; omega
  | succ f ih =>
    intro i j hS hf a b hab hia hbj
    by_cases heq : a = i ∧ b = j
    · obtain ⟨rfl, rfl⟩ := heq
      exact ⟨_, IsSubtree.refl _, fun v => (build_vset hn hF hS hf v).symm⟩
    · have hlt : i < j := by
        refine Nat.lt_of_le_of_ne hS.1 fun e => heq ?_
        have := hab.1; omega
      obtain ⟨hch, hall⟩ := children_chain hF hlt hS.2.1 hS
      have hab1 := hab.1
      have hab2 := hab.2.1
      have hjn := hS.2.1
      obtain ⟨d, hd, hd1, hd2⟩ := Chain.mem hch a hia (by omega)
      have hdC := (hall d hd).2.2
      -- `[a, b]` lies in the child `d`
      have hsub : VSet.Subset (rng (n := n) a b) (rng d.1 d.2) := by
        have haM : rng (n := n) a b ⟨a, by have := hab.2.1; omega⟩ := ⟨Nat.le_refl _, hab.1⟩
        have hadM : rng (n := n) d.1 d.2 ⟨a, by have := hab.2.1; omega⟩ := ⟨hd1, hd2⟩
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
      have hsz := child_size hch hd (hall d hd).2.1
      obtain ⟨s, hs, hEq⟩ := ih d.1 d.2 (hall d hd).1 (by omega) a b hab hd1 hbd.2
      refine ⟨s, ?_, hEq⟩
      simp only [build, show i ≠ j from Nat.ne_of_lt hlt, ↓reduceIte]
      exact IsSubtree.child (List.mem_map_of_mem hd) hs

theorem nodup_of_map_val : ∀ {l : List (Fin n)}, (l.map Fin.val).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.nodup_cons]
    exact ⟨fun ha => h.1 (List.mem_map_of_mem ha), nodup_of_map_val h.2⟩

/-- **Phase 2 is correct**: for a factorizing order, the tree of strong
intervals, labelled by the `typenoeud` test, is the modular decomposition tree. -/
theorem mdTree_isMDTree (hF : FactId G) : G.IsMDTree (G.mdTree hn) := by
  have hroot : G.SI 0 (n - 1) :=
    ⟨Nat.zero_le _, by omega, G.isStrong_univ.congr fun v => by
      simp only [VSet.univ, rng, true_iff]; omega⟩
  have hf : n - 1 - 0 + 1 ≤ n := by omega
  have hleaves := build_leaves hn hF n 0 (n - 1) hroot hf
  have hgood := build_good hn hF n 0 (n - 1) hroot hf
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · apply nodup_of_map_val
    simp only [mdTree]; rw [hleaves]; exact List.nodup_range' _
  · intro v
    simp only [mdTree]
    rw [mem_iff_val, hleaves, List.mem_range'_1]
    omega
  · intro k cs h
    exact ((hgood _ h).2 k cs rfl).1
  · intro s h
    exact (hgood s h).1
  · intro M hM hne
    obtain ⟨a, b, hab, hbn, hMab⟩ := hF.interval hM hne
    obtain ⟨s, hs, hEq⟩ := build_complete hn hF n 0 (n - 1) hroot hf a b
      (si_of_strong hM hab hbn hMab) (Nat.zero_le _) (by omega)
    exact ⟨s, hs, fun v => (hMab v).trans (hEq v)⟩
  · intro k cs h
    exact ((hgood _ h).2 k cs rfl).2

end Build

end Graph

end ModularDecomposition
