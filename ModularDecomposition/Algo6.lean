import ModularDecomposition.MDTree
import ModularDecomposition.Canonical
import ModularDecomposition.StackMatch

/-!
# Pass 2D, part 3: Algo 6 — strong intervals by parenthesis matching

`dm.c` writes, for every position `x`, the four tokens
`2·L[x]` (open at `L[x]`), `2x+1` (close at `x`), `2x` (open at `x`),
`2·R[x]+1` (close at `R[x]`), sorts them and matches them with a stack.
`algo6_spec`: the matched pairs are exactly the strong intervals.

Proof. By `StackMatch.matchSorted_perm` it suffices to give a laminar list `P*`
of strong intervals, containing all of them, whose tokens are a permutation of
the tokens above. `P*` is the root twice, plus for every internal node `N` with
children `C₁ … C_m`:

* `N` prime: `C₁ … C_{m-1}` and `C₂ … C_m` (each child once or twice);
* `N` degenerate: `C₁ … C_m` and `m - 2` copies of `N`.

The tokens `[L[d], d]` (`d` the end of a child that is not the last) and
`[c, R[c]]` (`c` the start of a child that is not the first) of a node give
exactly the tokens of its part of `P*`, because `R[c]` is the end of the child
(prime) or of `N` (degenerate), and symmetrically for `L` (`R_child`,
`L_child`); every position is such an end/start of exactly one node, except
`n-1` and `0`, which give the two root copies.
-/

namespace ModularDecomposition

open VSet StackMatch

namespace Graph

variable {n : Nat} {G : Graph (Fin n)}

/-! ### Children: disjointness and cover -/

section Children

variable {i j : Nat}

theorem child_eq_of_common (hch : Chain i j (G.children i j)) {c d : Nat × Nat}
    (hc : c ∈ G.children i j) (hd : d ∈ G.children i j) {v : Nat}
    (hvc : c.1 ≤ v ∧ v ≤ c.2) (hvd : d.1 ≤ v ∧ v ≤ d.2) : c = d := by
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.1 hc
  obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.1 hd
  rcases Nat.lt_trichotomy a b with h | h | h
  · have := Chain.lt_of_lt hch a b ha hb h; omega
  · subst h; rfl
  · have := Chain.lt_of_lt hch b a hb ha h; omega

theorem child_of_mem (hch : Chain i j (G.children i j)) {v : Nat} (h1 : i ≤ v) (h2 : v ≤ j) :
    ∃ d ∈ G.children i j, d.1 ≤ v ∧ v ≤ d.2 := Chain.mem hch v h1 h2

open Classical in
/-- **The test of `typenoeud` says prime exactly when `G[S]` and its complement
are connected.** -/
theorem kind_prime_iff (hF : FactId G) (hij : i < j) (hjn : j < n) (hS : G.SI i j) :
    G.kind i j = .prime ↔ (G.Connected (rng (n := n) i j) ∧ G.compl.Connected (rng (n := n) i j)) := by
  obtain ⟨hch, hall⟩ := children_chain hF hij hjn hS
  have hSs : G.IsStrong (rng (n := n) i j) := hS.2.2
  obtain ⟨p1, q1, p2, q2, rest, hc, hp1, hp2⟩ := children_length hF hij hjn hS
  have h0 : G.IsChild (rng (n := n) i j) (rng p1 q1) := (hall (p1, q1) (by rw [hc]; simp)).2.2
  have h1 : G.IsChild (rng (n := n) i j) (rng p2 q2) := (hall (p2, q2) (by rw [hc]; simp)).2.2
  have hq1 : p1 ≤ q1 := (hall (p1, q1) (by rw [hc]; simp)).1.1
  have hq2 : p2 ≤ q2 := (hall (p2, q2) (by rw [hc]; simp)).1.1
  have d01 : VSet.Disjoint (rng (n := n) p1 q1) (rng p2 q2) := by
    intro v hv hv'; simp only [rng] at hv hv'; omega
  have hunion : VSet.Eqv (rng (n := n) p1 q2) (VSet.union (rng p1 q1) (rng p2 q2)) := by
    intro v; simp only [rng, VSet.union]; omega
  have hkind : G.kind i j = if G.IsModule (rng (n := n) p1 q2) then
      (if ∃ (h1 : p1 < n) (h2 : q2 < n), G.adj ⟨p1, h1⟩ ⟨q2, h2⟩ then Kind.series
        else Kind.parallel) else Kind.prime := by
    simp only [kind, hc]
  have hmod : ¬ (G.Connected (rng (n := n) i j) ∧ G.compl.Connected (rng (n := n) i j)) →
      G.IsModule (rng (n := n) p1 q2) := by
    intro h
    by_cases hcon : G.Connected (rng (n := n) i j)
    · have hcon' : ¬ G.compl.Connected (rng (n := n) i j) := fun h' => h ⟨hcon, h'⟩
      exact ((G.isModule_compl_iff _).1 (IsChild.union_isModule ((G.isStrong_compl_iff _).2 hSs)
        hcon' (isChild_compl_iff.2 h0) (isChild_compl_iff.2 h1))).congr fun v => (hunion v).symm
    · exact (IsChild.union_isModule hSs hcon h0 h1).congr fun v => (hunion v).symm
  constructor
  · intro hk
    refine Classical.byContradiction fun h => ?_
    rw [hkind, ite_eq_left_of_eq_true _ _ (eq_true (hmod h))] at hk
    split at hk <;> exact absurd hk (by simp)
  · rintro ⟨hcon, hcon'⟩
    have hnm : ¬ G.IsModule (rng (n := n) p1 q2) := fun hm =>
      IsChild.union_not_module mem_finRange' hSs hcon hcon' h0 h1 d01 (hm.congr hunion)
    rw [hkind, ite_eq_right_of_eq_false _ _ (eq_false hnm)]

/-- In the degenerate case, the children from a given one to the last form a
module (and from the first to a given one). -/
theorem tail_union_module (H : Graph (Fin n)) (hS : H.IsStrong (rng (n := n) i j))
    (hdis : ¬ H.Connected (rng (n := n) i j)) (hch : Chain i j (G.children i j))
    (hchild : ∀ c ∈ G.children i j, H.IsChild (rng (n := n) i j) (rng c.1 c.2))
    {a b : Nat} (hia : i ≤ a) (hbj : b ≤ j)
    (hstart : a = i ∨ ∃ c ∈ G.children i j, c.1 = a)
    (hend : b = j ∨ ∃ c ∈ G.children i j, c.2 = b) :
    H.IsModule (rng (n := n) a b) := by
  intro x y z hx hy hz
  have hxS : rng (n := n) i j x := by simp only [rng] at hx ⊢; omega
  have hyS : rng (n := n) i j y := by simp only [rng] at hy ⊢; omega
  by_cases hzS : rng (n := n) i j z
  · -- `z` lies in a child different from the children of `x` and `y`
    have noedge : ∀ w : Fin n, rng (n := n) a b w → ¬ H.adj w z := by
      intro w hw
      have hwS : rng (n := n) i j w := by simp only [rng] at hw ⊢; omega
      simp only [rng] at hw hwS hzS hz
      obtain ⟨d, hd, hd1, hd2⟩ := child_of_mem hch hwS.1 hwS.2
      obtain ⟨e, he, he1, he2⟩ := child_of_mem hch hzS.1 hzS.2
      have hde : d ≠ e := by
        rintro rfl
        -- the child would cross the boundary at `a` or at `b`
        rcases Nat.lt_or_ge z.val a with hza | hza
        · rcases hstart with rfl | ⟨c, hc, hca⟩
          · omega
          · have hc1 : c.1 ≤ c.2 := by
              obtain ⟨v, hv⟩ := (hchild c hc).ne
              simp only [rng] at hv; omega
            have := child_eq_of_common hch hc hd (v := a) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
            subst this; omega
        · have hzb : b < z.val := by omega
          rcases hend with rfl | ⟨c, hc, hcb⟩
          · omega
          · have hc1 : c.1 ≤ c.2 := by
              obtain ⟨v, hv⟩ := (hchild c hc).ne
              simp only [rng] at hv; omega
            have := child_eq_of_common hch hc hd (v := b) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
            subst this; omega
      refine IsChild.no_edge hS hdis (hchild d hd) (hchild e he) ?_ (by simp only [rng]; omega)
        (by simp only [rng]; omega)
      intro v hv hv'
      simp only [rng] at hv hv'
      exact hde (child_eq_of_common hch hd he hv hv')
    exact ⟨fun h => (noedge x hx h).elim, fun h => (noedge y hy h).elim⟩
  · exact hS.1 hxS hyS hzS

end Children

/-! ### Canonical generator at the children boundaries -/

section Boundary

variable [DecidableRel G.adj] {i j : Nat}

/-- `R` at the start of a child that is not the first. -/
theorem R_child (hF : FactId G) (hij : i < j) (hjn : j < n) (hS : G.SI i j)
    {Rf : Nat → Nat} (hR : ∀ x < n, G.CanonR x (Rf x)) {t : Nat} (ht : 1 ≤ t)
    (htl : t < (G.children i j).length) :
    Rf ((G.children i j)[t]).1 =
      if G.kind i j = .prime then ((G.children i j)[t]).2 else j := by
  obtain ⟨hch, hall⟩ := children_chain hF hij hjn hS
  have hct := hall _ (List.getElem_mem htl)
  have hc0 : (G.children i j)[0].1 = i := by
    obtain ⟨p1, q1, p2, q2, rest, hc, hp1, _⟩ := children_length hF hij hjn hS
    simp [hc, hp1]
  have h0t := Chain.lt_of_lt hch 0 t (by omega) htl (by omega)
  have hc00 := (hall _ (List.getElem_mem (show 0 < (G.children i j).length by omega))).1.1
  have hbd := Chain.bounds hch _ (List.getElem_mem htl)
  generalize hcdef : (G.children i j)[t] = c at hct hbd h0t
  have hic : i < c.1 := by omega
  have hcn : c.2 < n := hct.1.2.1
  obtain ⟨r1, r2, r3, r4⟩ := hR c.1 (by omega)
  -- every module interval `[c.1, y]` ends inside `N`
  have bound : ∀ y, c.1 ≤ y → y < n → G.inF c.1 y → y ≤ j := by
    intro y hy hyn hF'
    refine Classical.byContradiction fun hyj => ?_
    have hM := (inF_iff hy hyn).1 hF'
    apply hS.2.2.2 _ hM
    refine ⟨⟨⟨c.1, by omega⟩, ⟨by simp; omega, by simp; omega⟩, ⟨by simp, by simp; omega⟩⟩,
      ⟨⟨i, by omega⟩, ⟨by simp, by simp; omega⟩, by simp [rng]; omega⟩,
      ⟨⟨y, hyn⟩, ⟨by simp; omega, by simp⟩, by simp [rng]; omega⟩⟩
  by_cases hk : G.kind i j = .prime
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hk)]
    obtain ⟨hcon, hcon'⟩ := (kind_prime_iff hF hij hjn hS).1 hk
    have bound2 : ∀ y, c.1 ≤ y → y < n → G.inF c.1 y → y ≤ c.2 := by
      intro y hy hyn hF'
      refine Classical.byContradiction fun hyc => ?_
      have hyj := bound y hy hyn hF'
      have hM := (inF_iff hy hyn).1 hF'
      obtain ⟨T, hT, hMT, hTS, hTp⟩ := exists_strong_between mem_finRange' hS.2.2 hcon hcon' _ hM
        (fun v hv => by simp only [rng] at hv ⊢; omega)
        ⟨⟨i, by omega⟩, by simp [rng]; omega, by simp [rng]; omega⟩
        ⟨⟨c.1, by omega⟩, by simp [rng]; omega⟩
      have := hct.2.2.max T hT (fun v hv => hMT v (by simp only [rng] at hv ⊢; omega)) hTS hTp
        ⟨y, hyn⟩ (hMT _ ⟨by simp; omega, by simp⟩)
      simp only [rng] at this; omega
    have hmod : G.inF c.1 c.2 := (inF_iff hct.1.1 hcn).2 hct.1.2.2.1
    have := r4 c.2 hcn hmod
    have := bound2 (Rf c.1) r1 r2 r3
    omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hk)]
    have hmod : G.inF c.1 j := by
      refine (inF_iff (by omega) hjn).2 ?_
      have hnc : ¬ (G.Connected (rng (n := n) i j) ∧ G.compl.Connected (rng (n := n) i j)) :=
        fun h => hk ((kind_prime_iff hF hij hjn hS).2 h)
      have hcm : ∃ d ∈ G.children i j, d.1 = c.1 := ⟨c, hcdef ▸ List.getElem_mem htl, rfl⟩
      by_cases hcon : G.Connected (rng (n := n) i j)
      · have hcon' : ¬ G.compl.Connected (rng (n := n) i j) := fun h => hnc ⟨hcon, h⟩
        exact (G.isModule_compl_iff _).1 (tail_union_module G.compl ((G.isStrong_compl_iff _).2 hS.2.2)
          hcon' hch (fun d hd => isChild_compl_iff.2 (hall d hd).2.2) (by omega)
          (Nat.le_refl _) (Or.inr hcm) (Or.inl rfl))
      · exact tail_union_module G hS.2.2 hcon hch (fun d hd => (hall d hd).2.2)
          (by omega) (Nat.le_refl _) (Or.inr hcm) (Or.inl rfl)
    have := r4 j hjn hmod
    have := bound (Rf c.1) r1 r2 r3
    omega

/-- `L` at the end of a child that is not the last. -/
theorem L_child (hF : FactId G) (hij : i < j) (hjn : j < n) (hS : G.SI i j)
    {Lf : Nat → Nat} (hL : ∀ x < n, G.CanonL x (Lf x)) {t : Nat}
    (htl : t + 1 < (G.children i j).length) :
    Lf ((G.children i j)[t]).2 =
      if G.kind i j = .prime then ((G.children i j)[t]).1 else i := by
  obtain ⟨hch, hall⟩ := children_chain hF hij hjn hS
  have hct := hall _ (List.getElem_mem (show t < (G.children i j).length by omega))
  have htm := Chain.lt_of_lt hch t ((G.children i j).length - 1) (by omega) (by omega) (by omega)
  have hbm := Chain.bounds hch _ (List.getElem_mem (show (G.children i j).length - 1 <
    (G.children i j).length by omega))
  have hbd := Chain.bounds hch _ (List.getElem_mem (show t < (G.children i j).length by omega))
  generalize hcdef : (G.children i j)[t] = c at hct hbd htm
  have hcj : c.2 < j := by omega
  have hcn : c.2 < n := hct.1.2.1
  obtain ⟨l1, l2, l3⟩ := hL c.2 hcn
  have bound : ∀ x, x ≤ c.2 → G.inF x c.2 → i ≤ x := by
    intro x hx hF'
    refine Classical.byContradiction fun hxi => ?_
    have hM := (inF_iff hx hcn).1 hF'
    apply hS.2.2.2 _ hM
    refine ⟨⟨⟨c.2, hcn⟩, ⟨by simp; omega, by simp; omega⟩, ⟨by simp; omega, by simp⟩⟩,
      ⟨⟨j, hjn⟩, ⟨by simp; omega, by simp⟩, by simp [rng]; omega⟩,
      ⟨⟨x, by omega⟩, ⟨by simp, by simp; omega⟩, by simp [rng]; omega⟩⟩
  by_cases hk : G.kind i j = .prime
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hk)]
    obtain ⟨hcon, hcon'⟩ := (kind_prime_iff hF hij hjn hS).1 hk
    have bound2 : ∀ x, x ≤ c.2 → G.inF x c.2 → c.1 ≤ x := by
      intro x hx hF'
      refine Classical.byContradiction fun hxc => ?_
      have hxi := bound x hx hF'
      have hM := (inF_iff hx hcn).1 hF'
      obtain ⟨T, hT, hMT, hTS, hTp⟩ := exists_strong_between mem_finRange' hS.2.2 hcon hcon' _ hM
        (fun v hv => by simp only [rng] at hv ⊢; omega)
        ⟨⟨j, hjn⟩, by simp [rng]; omega, by simp [rng]; omega⟩
        ⟨⟨c.2, hcn⟩, by simp [rng]; omega⟩
      have := hct.2.2.max T hT (fun v hv => hMT v (by simp only [rng] at hv ⊢; omega)) hTS hTp
        ⟨x, by omega⟩ (hMT _ ⟨by simp, by simp; omega⟩)
      simp only [rng] at this; omega
    have hmod : G.inF c.1 c.2 := (inF_iff hct.1.1 hcn).2 hct.1.2.2.1
    have := l3 c.1 hct.1.1 hmod
    have := bound2 (Lf c.2) l1 l2
    omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hk)]
    have hmod : G.inF i c.2 := by
      refine (inF_iff (by omega) hcn).2 ?_
      have hnc : ¬ (G.Connected (rng (n := n) i j) ∧ G.compl.Connected (rng (n := n) i j)) :=
        fun h => hk ((kind_prime_iff hF hij hjn hS).2 h)
      have hcm : ∃ d ∈ G.children i j, d.2 = c.2 :=
        ⟨c, hcdef ▸ List.getElem_mem (show t < (G.children i j).length by omega), rfl⟩
      by_cases hcon : G.Connected (rng (n := n) i j)
      · have hcon' : ¬ G.compl.Connected (rng (n := n) i j) := fun h => hnc ⟨hcon, h⟩
        exact (G.isModule_compl_iff _).1 (tail_union_module G.compl ((G.isStrong_compl_iff _).2 hS.2.2)
          hcon' hch (fun d hd => isChild_compl_iff.2 (hall d hd).2.2) (Nat.le_refl _)
          (by omega) (Or.inl rfl) (Or.inr hcm))
      · exact tail_union_module G hS.2.2 hcon hch (fun d hd => (hall d hd).2.2)
          (Nat.le_refl _) (by omega) (Or.inl rfl) (Or.inr hcm)
    have := l3 i (by omega) hmod
    have := bound (Lf c.2) l1 l2
    omega

end Boundary

/-! ### Generic list facts -/

section Lists

theorem perm_of_count {l₁ l₂ : List Nat} (h : ∀ v, l₁.count v = l₂.count v) : l₁.Perm l₂ :=
  List.perm_iff_count.2 h

theorem flatMap_perm {α : Type} {l : List α} {f g : α → List Nat} (h : ∀ c ∈ l, (f c).Perm (g c)) :
    (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons]
    exact (h a (by simp)).append (ih fun c hc => h c (by simp [hc]))

theorem toks_append (A B : List (Nat × Nat)) : toks (A ++ B) = toks A ++ toks B := by
  simp [toks, List.flatMap_append]

theorem toks_flatMap {α : Type} (l : List α) (g : α → List (Nat × Nat)) :
    toks (l.flatMap g) = l.flatMap (fun c => toks (g c)) := by
  induction l with
  | nil => simp [toks]
  | cons a l ih => simp only [List.flatMap_cons, toks_append, ih]

theorem flatMap_four {α : Type} (l : List α) (a b c d : α → Nat) :
    (l.flatMap fun x => [a x, b x, c x, d x]).Perm
      ((l.flatMap fun x => [a x, b x]) ++ (l.flatMap fun x => [c x, d x])) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    refine perm_of_count fun v => ?_
    have := (List.perm_iff_count.1 ih) v
    simp only [List.flatMap_cons, List.count_append, List.count_cons, List.count_nil] at this ⊢
    omega

/-- Counting lemma behind the degenerate case. -/
theorem degen_count {α : Type} (A B : Nat) (f g : α → Nat) :
    ∀ (cs : List α) (h : cs ≠ []),
      ((cs.dropLast.flatMap fun c => [A, f c]) ++ (cs.tail.flatMap fun c => [g c, B]) ++
        [g (cs.head h), f (cs.getLast h)]).Perm
      ((cs.flatMap fun c => [g c, f c]) ++ (List.replicate (cs.length - 1) [A, B]).flatten)
  | [], h => absurd rfl h
  | [x], _ => by simp
  | x :: y :: zs, _ => by
    have ih := degen_count A B f g (y :: zs) (by simp)
    refine perm_of_count fun v => ?_
    have hv := (List.perm_iff_count.1 ih) v
    have hlast : (x :: y :: zs).getLast (by simp) = (y :: zs).getLast (by simp) :=
      List.getLast_cons (by simp)
    rw [hlast]
    rw [List.dropLast_cons_of_ne_nil (by simp)]
    simp only [List.tail_cons, List.head_cons, List.flatMap_cons, List.length_cons,
      List.count_append, List.count_cons, List.count_nil] at hv ⊢
    rw [show zs.length + 1 + 1 - 1 = (zs.length + 1 - 1) + 1 by omega, List.replicate_succ,
      List.flatten_cons, List.count_append] at *
    simp only [List.count_cons, List.count_nil] at hv ⊢
    omega

end Lists

/-! ### The tokens -/

section Tokens

variable (Lf Rf : Nat → Nat)

/-- The tokens `[L[x], x]`. -/
def tokL (x : Nat) : List Nat := [2 * Lf x, 2 * x + 1]

/-- The tokens `[x, R[x]]`. -/
def tokR (x : Nat) : List Nat := [2 * x, 2 * Rf x + 1]

/-- The token array `tab1` of Algo 6. -/
def algo6Tokens (n : Nat) : List Nat :=
  (List.range n).flatMap fun x => [2 * Lf x, 2 * x + 1, 2 * x, 2 * Rf x + 1]

/-- Algo 6: sort the tokens and match them. -/
def algo6 (n : Nat) : List (Nat × Nat) := matchSorted (algo6Tokens Lf Rf n)

/-- Tokens `[L[y], y]` for `y ∈ [a, b-1]` and `[x, R[x]]` for `x ∈ [a+1, b]`. -/
def blockToks (a b : Nat) : List Nat :=
  (List.range' a (b - a)).flatMap (tokL Lf) ++ (List.range' (a + 1) (b - a)).flatMap (tokR Rf)

theorem range'_split {a b c : Nat} (hab : a ≤ b) (hbc : b < c) :
    List.range' a (c - a) = List.range' a (b - a) ++ b :: List.range' (b + 1) (c - (b + 1)) := by
  have := @List.range'_append_1 a (b - a) (c - a - (b - a))
  rw [show a + (b - a) = b by omega, show b - a + (c - a - (b - a)) = c - a by omega] at this
  rw [← this, show c - a - (b - a) = (c - (b + 1)) + 1 by omega, List.range'_succ]

/-- Splitting a block along a chain of children. -/
theorem block_chain : ∀ {p j : Nat} {cs : List (Nat × Nat)}, Chain p j cs → cs ≠ [] →
    (blockToks Lf Rf p j).Perm ((cs.flatMap fun c => blockToks Lf Rf c.1 c.2) ++
      (cs.dropLast.flatMap fun c => tokL Lf c.2) ++ (cs.tail.flatMap fun c => tokR Rf c.1))
  | _, _, [], _, h => absurd rfl h
  | p, j, [c], ⟨e1, e2, e3⟩, _ => by
    simp only [Chain] at e3
    have : j = c.2 := by omega
    subst this; subst e1
    simp
  | p, j, c :: d :: cs, ⟨e1, e2, e3⟩, _ => by
    have ih := block_chain e3 (by simp)
    obtain ⟨f1, f2, f3⟩ := e3
    have hle := Chain.le f3
    subst e1
    have s1 := range'_split (a := c.1) (b := c.2) (c := j) e2 (by omega)
    have s2 := range'_split (a := c.1 + 1) (b := c.2 + 1) (c := j + 1) (by omega) (by omega)
    rw [show j + 1 - (c.1 + 1) = j - c.1 by omega, show c.2 + 1 - (c.1 + 1) = c.2 - c.1 by omega,
      show j + 1 - (c.2 + 1 + 1) = j - (c.2 + 1) by omega] at s2
    refine perm_of_count fun v => ?_
    have hv := (List.perm_iff_count.1 ih) v
    rw [List.dropLast_cons_of_ne_nil (by simp)]
    simp only [blockToks, s1, s2, List.flatMap_append, List.flatMap_cons, List.tail_cons,
      List.count_append, f1] at hv ⊢
    omega

end Tokens

/-! ### The list `P*` -/

section PStar

variable (G) (Lf Rf : Nat → Nat)

open Classical in
/-- The part of `P*` contributed by the node `[i, j]`. -/
noncomputable def localStar (i j : Nat) : List (Nat × Nat) :=
  if G.kind i j = .prime then (G.children i j).dropLast ++ (G.children i j).tail
  else G.children i j ++ List.replicate ((G.children i j).length - 2) (i, j)

/-- The tokens of the positions attached to the node `[i, j]`. -/
noncomputable def localIdx (i j : Nat) : List Nat :=
  ((G.children i j).dropLast.flatMap fun c => tokL Lf c.2) ++
    ((G.children i j).tail.flatMap fun c => tokR Rf c.1)

/-- `P*` below the node `[i, j]` (fuel `f`). -/
noncomputable def allLocal : Nat → Nat → Nat → List (Nat × Nat)
  | 0, _, _ => []
  | f + 1, i, j =>
    if i = j then [] else G.localStar i j ++ (G.children i j).flatMap fun c => allLocal f c.1 c.2

/-- All attached tokens below the node `[i, j]`. -/
noncomputable def allIdx : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, i, j =>
    if i = j then [] else G.localIdx Lf Rf i j ++ (G.children i j).flatMap fun c => allIdx f c.1 c.2

/-- The laminar list matched by Algo 6. -/
noncomputable def pstar : List (Nat × Nat) := (0, n - 1) :: (0, n - 1) :: G.allLocal n 0 (n - 1)

variable {G Lf Rf}

theorem block_allIdx (hF : FactId G) : ∀ f i j, G.SI i j → j - i + 1 ≤ f →
    (blockToks Lf Rf i j).Perm (G.allIdx Lf Rf f i j) := by
  intro f
  induction f with
  | zero => intro i j _ hf; omega
  | succ f ih =>
    intro i j hS hf
    by_cases hij : i = j
    · subst hij; simp [blockToks, allIdx]
    · have hlt : i < j := Nat.lt_of_le_of_ne hS.1 hij
      obtain ⟨hch, hall⟩ := children_chain hF hlt hS.2.1 hS
      have hne : G.children i j ≠ [] := by
        obtain ⟨p1, q1, p2, q2, rest, hc, _, _⟩ := children_length hF hlt hS.2.1 hS
        rw [hc]; simp
      have h1 := block_chain Lf Rf hch hne
      have h2 : ((G.children i j).flatMap fun c => blockToks Lf Rf c.1 c.2).Perm
          ((G.children i j).flatMap fun c => G.allIdx Lf Rf f c.1 c.2) :=
        flatMap_perm fun c hc => ih c.1 c.2 (hall c hc).1
          (by have := child_size hch hc (hall c hc).2.1; omega)
      simp only [allIdx, hij, ite_false, localIdx]
      refine perm_of_count fun v => ?_
      have e1 := (List.perm_iff_count.1 h1) v
      have e2 := (List.perm_iff_count.1 h2) v
      simp only [List.count_append] at e1 e2 ⊢
      omega

end PStar

/-! ### The tokens of a node match its part of `P*` -/

section Local

variable {Lf Rf : Nat → Nat} [DecidableRel G.adj]

theorem flatMap_congr_mem {α β : Type} {l : List α} {f g : α → List β} (h : ∀ c ∈ l, f c = g c) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, h a (by simp), ih fun c hc => h c (by simp [hc])]

theorem Chain.getLast : ∀ {p j : Nat} {cs : List (Nat × Nat)}, Chain p j cs → (h : cs ≠ []) →
    (cs.getLast h).2 = j
  | _, _, [], _, h => absurd rfl h
  | _, _, [c], ⟨_, _, e3⟩, _ => by simp only [Chain] at e3; simp; omega
  | _, _, c :: d :: cs, ⟨_, _, e3⟩, _ => by
    rw [List.getLast_cons (by simp)]
    exact Chain.getLast e3 (by simp)

theorem replicate_toks (k : Nat) (p : Nat × Nat) :
    toks (List.replicate k p) = (List.replicate k [2 * p.1, 2 * p.2 + 1]).flatten := by
  induction k with
  | zero => simp [toks]
  | succ k ih =>
    rw [List.replicate_succ, List.replicate_succ, List.flatten_cons, ← ih]
    simp [toks]

theorem localIdx_perm (hF : FactId G) {i j : Nat} (hij : i < j) (hjn : j < n) (hS : G.SI i j)
    (hL : ∀ x < n, G.CanonL x (Lf x)) (hR : ∀ x < n, G.CanonR x (Rf x)) :
    (G.localIdx Lf Rf i j).Perm (toks (G.localStar i j)) := by
  obtain ⟨hch, hall⟩ := children_chain hF hij hjn hS
  obtain ⟨p1, q1, p2, q2, rest, hc, hp1, hp2⟩ := children_length hF hij hjn hS
  have hlen : 2 ≤ (G.children i j).length := by rw [hc]; simp
  have hne : G.children i j ≠ [] := by rw [hc]; simp
  -- the values of `L` and `R` at the boundaries
  have hLd : ∀ c ∈ (G.children i j).dropLast,
      tokL Lf c.2 = [2 * (if G.kind i j = .prime then c.1 else i), 2 * c.2 + 1] := by
    intro c hc'
    obtain ⟨t, ht, e⟩ := List.mem_iff_getElem.1 hc'
    rw [List.getElem_dropLast] at e
    rw [List.length_dropLast] at ht
    subst e
    simp only [tokL, L_child hF hij hjn hS hL (t := t) (by omega)]
  have hRd : ∀ c ∈ (G.children i j).tail,
      tokR Rf c.1 = [2 * c.1, 2 * (if G.kind i j = .prime then c.2 else j) + 1] := by
    intro c hc'
    obtain ⟨t, ht, e⟩ := List.mem_iff_getElem.1 hc'
    rw [List.getElem_tail] at e
    rw [List.length_tail] at ht
    subst e
    simp only [tokR, R_child hF hij hjn hS hR (t := t + 1) (by omega) (by omega)]
  unfold localIdx localStar
  rw [flatMap_congr_mem hLd, flatMap_congr_mem hRd]
  by_cases hk : G.kind i j = .prime
  · simp only [hk, ite_true, toks_append]
    exact List.Perm.refl _
  · simp only [hk, ite_false, toks_append, replicate_toks]
    have hd := degen_count (2 * i) (2 * j + 1) (fun c : Nat × Nat => 2 * c.2 + 1)
      (fun c => 2 * c.1) (G.children i j) hne
    have hhead : (G.children i j).head hne = (p1, q1) := by simp [hc]
    have hlast := Chain.getLast hch hne
    rw [hhead, hlast] at hd
    simp only [hp1] at hd
    refine perm_of_count fun v => ?_
    have e := (List.perm_iff_count.1 hd) v
    rw [show (G.children i j).length - 1 = ((G.children i j).length - 2) + 1 by omega,
      List.replicate_succ, List.flatten_cons] at e
    simp only [toks, List.count_append] at e ⊢
    simp only [List.count_cons, List.count_nil] at e
    omega

theorem allIdx_perm (hF : FactId G) (hL : ∀ x < n, G.CanonL x (Lf x))
    (hR : ∀ x < n, G.CanonR x (Rf x)) : ∀ f i j, G.SI i j → j - i + 1 ≤ f →
    (G.allIdx Lf Rf f i j).Perm (toks (G.allLocal f i j)) := by
  intro f
  induction f with
  | zero => intro i j _ hf; omega
  | succ f ih =>
    intro i j hS hf
    by_cases hij : i = j
    · subst hij; simp [allIdx, allLocal, toks]
    · have hlt : i < j := Nat.lt_of_le_of_ne hS.1 hij
      obtain ⟨hch, hall⟩ := children_chain hF hlt hS.2.1 hS
      simp only [allIdx, allLocal, hij, ite_false, toks_append, toks_flatMap]
      exact (localIdx_perm hF hlt hS.2.1 hS hL hR).append (flatMap_perm fun c hc =>
        ih c.1 c.2 (hall c hc).1 (by have := child_size hch hc (hall c hc).2.1; omega))

end Local

/-! ### Algo 6 is correct -/

section Main

variable {Lf Rf : Nat → Nat} [DecidableRel G.adj]

theorem tokens_perm (hn : 0 < n) :
    (algo6Tokens Lf Rf n).Perm (blockToks Lf Rf 0 (n - 1) ++ tokL Lf (n - 1) ++ tokR Rf 0) := by
  have h4 : (algo6Tokens Lf Rf n).Perm
      ((List.range n).flatMap (tokL Lf) ++ (List.range n).flatMap (tokR Rf)) :=
    flatMap_four (List.range n) (fun x => 2 * Lf x) (fun x => 2 * x + 1) (fun x => 2 * x)
      (fun x => 2 * Rf x + 1)
  have r1 : List.range n = List.range' 0 (n - 1) ++ [n - 1] := by
    rw [List.range_eq_range', show n = (n - 1) + 1 by omega, ← List.range'_append_1]
    simp
  have r2 : List.range n = 0 :: List.range' 1 (n - 1) := by
    rw [List.range_eq_range', show n = (n - 1) + 1 by omega, List.range'_succ]
    simp
  have eL : (List.range n).flatMap (tokL Lf) =
      (List.range' 0 (n - 1)).flatMap (tokL Lf) ++ tokL Lf (n - 1) := by
    rw [r1, List.flatMap_append]; simp
  have eR : (List.range n).flatMap (tokR Rf) =
      tokR Rf 0 ++ (List.range' 1 (n - 1)).flatMap (tokR Rf) := by
    rw [r2, List.flatMap_cons]
  refine h4.trans ?_
  rw [eL, eR]
  unfold blockToks
  simp only [Nat.sub_zero, Nat.zero_add]
  refine perm_of_count fun v => ?_
  simp only [List.count_append]
  omega

omit [DecidableRel G.adj] in
theorem si_laminar {p q : Nat × Nat} (hp : G.SI p.1 p.2) (hq : G.SI q.1 q.2) :
    (p.2 < q.1 ∨ q.2 < p.1) ∨ (q.1 ≤ p.1 ∧ p.2 ≤ q.2) ∨ (p.1 ≤ q.1 ∧ q.2 ≤ p.2) := by
  refine Classical.byContradiction fun h => ?_
  have hp1 := hp.1; have hp2 := hp.2.1; have hq1 := hq.1; have hq2 := hq.2.1
  have hc : (p.1 < q.1 ∧ q.1 ≤ p.2 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ p.1 ≤ q.2 ∧ q.2 < p.2) := by omega
  rcases hc with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact hp.2.2.2 _ hq.2.2.1
      ⟨⟨⟨q.1, by omega⟩, ⟨by simp; omega, by simp; omega⟩, ⟨by simp, by simp; omega⟩⟩,
       ⟨⟨p.1, by omega⟩, ⟨by simp, by simp; omega⟩, by simp [rng]; omega⟩,
       ⟨⟨q.2, by omega⟩, ⟨by simp; omega, by simp⟩, by simp [rng]; omega⟩⟩
  · exact hq.2.2.2 _ hp.2.2.1
      ⟨⟨⟨p.1, by omega⟩, ⟨by simp; omega, by simp; omega⟩, ⟨by simp, by simp; omega⟩⟩,
       ⟨⟨q.1, by omega⟩, ⟨by simp, by simp; omega⟩, by simp [rng]; omega⟩,
       ⟨⟨p.2, by omega⟩, ⟨by simp; omega, by simp⟩, by simp [rng]; omega⟩⟩

omit [DecidableRel G.adj] in
theorem allLocal_si (hF : FactId G) : ∀ f i j, G.SI i j → j - i + 1 ≤ f →
    ∀ p ∈ G.allLocal f i j, G.SI p.1 p.2 := by
  intro f
  induction f with
  | zero => intro i j _ hf; omega
  | succ f ih =>
    intro i j hS hf p hp
    by_cases hij : i = j
    · simp [allLocal, hij] at hp
    · have hlt : i < j := Nat.lt_of_le_of_ne hS.1 hij
      obtain ⟨hch, hall⟩ := children_chain hF hlt hS.2.1 hS
      simp only [allLocal, hij, ite_false, List.mem_append, List.mem_flatMap] at hp
      rcases hp with hp | ⟨c, hc, hp⟩
      · unfold localStar at hp
        split at hp
        · rcases List.mem_append.1 hp with h | h
          · exact (hall p (List.dropLast_subset _ h)).1
          · exact (hall p ((List.tail_sublist _).subset h)).1
        · rcases List.mem_append.1 hp with h | h
          · exact (hall p h).1
          · rw [(List.mem_replicate.1 h).2]; exact hS
      · exact ih c.1 c.2 (hall c hc).1 (by have := child_size hch hc (hall c hc).2.1; omega) p hp

theorem mem_dropLast_or_tail {α : Type} {l : List α} (hl : 2 ≤ l.length) {x : α} (hx : x ∈ l) :
    x ∈ l.dropLast ∨ x ∈ l.tail := by
  match l, hl with
  | a :: b :: rest, _ =>
    rcases List.mem_cons.1 hx with rfl | h
    · left; rw [List.dropLast_cons_of_ne_nil (by simp)]; simp
    · right; simpa using h

omit [DecidableRel G.adj] in
theorem allLocal_complete (hF : FactId G) : ∀ f i j, G.SI i j → j - i + 1 ≤ f →
    ∀ a b, G.SI a b → i ≤ a → b ≤ j → ¬ (a = i ∧ b = j) → (a, b) ∈ G.allLocal f i j := by
  intro f
  induction f with
  | zero => intro i j _ hf; omega
  | succ f ih =>
    intro i j hS hf a b hab hia hbj heq
    have hlt : i < j := by
      refine Nat.lt_of_le_of_ne hS.1 fun e => heq ?_
      have := hab.1; omega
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
    simp only [allLocal, show i ≠ j from Nat.ne_of_lt hlt, ite_false, List.mem_append,
      List.mem_flatMap]
    by_cases hd' : a = d.1 ∧ b = d.2
    · left
      have : (a, b) = d := by rw [hd'.1, hd'.2]
      rw [this]
      unfold localStar
      have hlen : 2 ≤ (G.children i j).length := by
        obtain ⟨p1, q1, p2, q2, rest, hc, _, _⟩ := children_length hF hlt hS.2.1 hS
        rw [hc]; simp
      split
      · exact List.mem_append.2 (mem_dropLast_or_tail hlen hd)
      · exact List.mem_append_left _ hd
    · right
      exact ⟨d, hd, ih d.1 d.2 (hall d hd).1
        (by have := child_size hch hd (hall d hd).2.1; omega) a b hab hd1 hbd.2 hd'⟩

/-- **Algo 6 returns exactly the strong intervals.** -/
theorem algo6_spec (hF : FactId G) (hn : 0 < n) (hL : ∀ x < n, G.CanonL x (Lf x))
    (hR : ∀ x < n, G.CanonR x (Rf x)) (s e : Nat) :
    (s, e) ∈ algo6 Lf Rf n ↔ G.SI s e := by
  have hroot : G.SI 0 (n - 1) :=
    ⟨Nat.zero_le _, by omega, G.isStrong_univ.congr fun v => by
      simp only [VSet.univ, rng, true_iff]; omega⟩
  have hL0 : Lf (n - 1) = 0 := by
    obtain ⟨_, _, h⟩ := hL (n - 1) (by omega)
    have := h 0 (Nat.zero_le _) (inF_full hn); omega
  have hR0 : Rf 0 = n - 1 := by
    obtain ⟨_, h1, _, h⟩ := hR 0 hn
    have := h (n - 1) (by omega) (inF_full hn); omega
  have hsi : ∀ p ∈ G.pstar, G.SI p.1 p.2 := by
    intro p hp
    simp only [pstar, List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · exact hroot
    · exact hroot
    · exact allLocal_si hF n 0 (n - 1) hroot (by omega) p hp
  have hwf : WF G.pstar := fun p hp => (hsi p hp).1
  have hlam : Laminar G.pstar := fun p hp q hq => si_laminar (hsi p hp) (hsi q hq)
  have hT : (algo6Tokens Lf Rf n).Perm (toks G.pstar) := by
    have h1 := tokens_perm (Lf := Lf) (Rf := Rf) hn
    have h2 := block_allIdx (G := G) (Lf := Lf) (Rf := Rf) hF n 0 (n - 1) hroot (by omega)
    have h3 := allIdx_perm hF hL hR n 0 (n - 1) hroot (by omega)
    refine perm_of_count fun v => ?_
    have e1 := (List.perm_iff_count.1 h1) v
    have e2 := (List.perm_iff_count.1 h2) v
    have e3 := (List.perm_iff_count.1 h3) v
    simp only [pstar, toks, List.flatMap_cons] at e3 ⊢
    simp only [tokL, tokR, hL0, hR0, List.count_append] at e1 ⊢
    simp only [List.count_cons, List.count_nil] at e1 ⊢
    omega
  have hP := matchSorted_perm hwf hlam hT
  unfold algo6
  rw [hP.mem_iff]
  constructor
  · intro h; exact hsi _ h
  · intro h
    by_cases hr : s = 0 ∧ e = n - 1
    · rw [hr.1, hr.2]; simp [pstar]
    · simp only [pstar, List.mem_cons]
      right; right
      exact allLocal_complete hF n 0 (n - 1) hroot (by omega) s e h (Nat.zero_le _)
        (by have := h.2.1; omega) hr

/-- **The whole of Algo 3, 5, 6** on the generator computed by "algo 9". -/
theorem algo6_canonical (hF : FactId G) (hn : 0 < n) (s e : Nat) :
    (s, e) ∈ algo6 (G.canonL G.supL) (G.canonR G.supR) n ↔ G.SI s e :=
  algo6_spec hF hn (fun _ h => canonL_supL h) (fun _ h => canonR_supR h) s e

end Main

end Graph

end ModularDecomposition
