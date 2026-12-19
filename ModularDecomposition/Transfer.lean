import ModularDecomposition.MDTree
import ModularDecomposition.Algo1

/-!
# From positions back to vertices: the end-to-end theorem

Phase 2 was proved for the *positional graph* on `Fin n`, where vertex `a` is
the `a`-th vertex of the factorizing permutation `τ`.  Here we transfer it back
to the original graph:

* `comap`: the graph `a ~ b ↔ τ[a] ~ τ[b]`; modules and strong modules
  correspond (`isModule_comap_iff`, `isStrong_comap_iff`);
* `factId_of_isFactorizing`: a factorizing permutation `τ` of `G` makes the
  identity order factorizing for the positional graph;
* `IsMDTree.map`: an MD tree of the positional graph, relabelled by `a ↦ τ[a]`,
  is an MD tree of `G`;
* **`modular_decomposition_correct`**: `algo1` followed by `algo2` produces the
  modular decomposition tree of `G`.
-/

namespace ModularDecomposition

open VSet Node

universe u v

/-! ### Relabelling trees -/

namespace Node

variable {α : Type u} {β : Type v} (f : α → β)

mutual
/-- Relabel the leaves of a tree. -/
def map : Node α → Node β
  | leaf a => leaf (f a)
  | node k cs => node k (mapList cs)
/-- Relabel a forest. -/
def mapList : List (Node α) → List (Node β)
  | [] => []
  | c :: cs => map c :: mapList cs
end

theorem mapList_eq : ∀ cs : List (Node α), mapList f cs = cs.map (map f)
  | [] => by simp [mapList]
  | c :: cs => by simp [mapList, mapList_eq cs]

@[simp] theorem map_leaf (a : α) : (leaf a).map f = leaf (f a) := by simp [map]
@[simp] theorem map_node (k : Kind) (cs : List (Node α)) :
    (node k cs).map f = node k (cs.map (map f)) := by simp [map, mapList_eq]

mutual
theorem leaves_map : ∀ t : Node α, (t.map f).leaves = t.leaves.map f
  | leaf _ => by simp
  | node k cs => by
    rw [map_node, leaves_node, leaves_node, ← mapList_eq, leavesList_map cs]
theorem leavesList_map : ∀ cs : List (Node α),
    leavesList (mapList f cs) = (leavesList cs).map f
  | [] => by simp [mapList]
  | c :: cs => by simp [mapList, leaves_map c, leavesList_map cs]
end

theorem IsSubtree.map {t s : Node α} (h : t.IsSubtree s) : (t.map f).IsSubtree (s.map f) := by
  induction h with
  | refl => exact IsSubtree.refl _
  | child hc _ ih =>
    rw [map_node]
    exact IsSubtree.child (List.mem_map_of_mem hc) ih

theorem IsSubtree.of_map {t : Node α} {s : Node β} (h : (t.map f).IsSubtree s) :
    ∃ s', t.IsSubtree s' ∧ s = s'.map f := by
  generalize hT : t.map f = T at h
  induction h generalizing t with
  | refl => exact ⟨t, IsSubtree.refl _, hT.symm⟩
  | @child k cs c s hc _ ih =>
    cases t with
    | leaf _ => simp at hT
    | node k' cs' =>
      rw [map_node] at hT
      injection hT with _ hcs
      subst hcs
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
      obtain ⟨s', hs', rfl⟩ := ih rfl
      exact ⟨s', IsSubtree.child hc' hs', rfl⟩

end Node

namespace Graph

/-! ### Pulling a graph back along a map -/

variable {V : Type u} {W : Type v}

/-- The graph on `W` induced by `f : W → V`. -/
def comap (G : Graph V) (f : W → V) : Graph W where
  adj a b := G.adj (f a) (f b)
  symm h := G.symm h
  loopless _ h := G.loopless _ h

section Bij

variable {G : Graph V} {f : W → V} {g : V → W}
  (hfg : ∀ v, f (g v) = v) (hgf : ∀ w, g (f w) = w)
include hfg hgf

theorem isModule_comap_iff (M : VSet W) :
    (G.comap f).IsModule M ↔ G.IsModule (fun v => M (g v)) := by
  constructor
  · intro h x y z hx hy hz
    have := h hx hy hz
    simp only [comap, hfg] at this
    exact this
  · intro h x y z hx hy hz
    have := h (x := f x) (y := f y) (z := f z) (by simpa [hgf] using hx)
      (by simpa [hgf] using hy) (by simpa [hgf] using hz)
    exact this

theorem isStrong_comap_iff (M : VSet W) :
    (G.comap f).IsStrong M ↔ G.IsStrong (fun v => M (g v)) := by
  constructor
  · intro h
    refine ⟨(isModule_comap_iff hfg hgf M).1 h.1, fun N hN hov => ?_⟩
    have hN' : (G.comap f).IsModule (fun w => N (f w)) :=
      (isModule_comap_iff hfg hgf _).2 (hN.congr fun v => by simp [hfg])
    obtain ⟨⟨x, h1, h2⟩, ⟨y, h3, h4⟩, ⟨z, h5, h6⟩⟩ := hov
    exact h.2 _ hN' ⟨⟨g x, h1, by simpa [hfg] using h2⟩, ⟨g y, h3, by simpa [hfg] using h4⟩,
      ⟨g z, by simpa [hfg] using h5, h6⟩⟩
  · intro h
    refine ⟨(isModule_comap_iff hfg hgf M).2 h.1, fun N hN hov => ?_⟩
    obtain ⟨⟨x, h1, h2⟩, ⟨y, h3, h4⟩, ⟨z, h5, h6⟩⟩ := hov
    exact h.2 _ ((isModule_comap_iff hfg hgf N).1 hN)
      ⟨⟨f x, by simpa [hgf] using h1, by simpa [hgf] using h2⟩,
       ⟨f y, by simpa [hgf] using h3, by simpa [hgf] using h4⟩,
       ⟨f z, by simpa [hgf] using h5, by simpa [hgf] using h6⟩⟩

theorem vset_map (s : Node W) (x : V) : (s.map f).vset x ↔ s.vset (g x) := by
  simp only [vset, Node.leaves_map, List.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩; rw [hgf]; exact hw
  · intro h; exact ⟨g x, h, hfg x⟩

theorem labelOK_map {k : Kind} {cs : List (Node W)} (h : (G.comap f).LabelOK k cs) :
    G.LabelOK k (cs.map (Node.map f)) := by
  cases k with
  | series =>
    intro i j hi hj hij x y hx hy
    simp only [List.getElem_map, vset_map hfg hgf] at hx hy
    have := h i j (by simpa using hi) (by simpa using hj) hij _ _ hx hy
    simpa [comap, hfg] using this
  | parallel =>
    intro i j hi hj hij x y hx hy
    simp only [List.getElem_map, vset_map hfg hgf] at hx hy
    have := h i j (by simpa using hi) (by simpa using hj) hij _ _ hx hy
    simpa [comap, hfg] using this
  | prime =>
    obtain ⟨⟨i, j, hi, hj, hij, x, y, hx, hy, hxy⟩, ⟨i', j', hi', hj', hij', x', y', hx', hy', hxy'⟩⟩ := h
    refine ⟨⟨i, j, by simpa using hi, by simpa using hj, hij, f x, f y, ?_, ?_, hxy⟩,
      ⟨i', j', by simpa using hi', by simpa using hj', hij', f x', f y', ?_, ?_, hxy'⟩⟩ <;>
    simp only [List.getElem_map, vset_map hfg hgf, hgf] <;> assumption

/-- **An MD tree of the pulled-back graph, relabelled, is an MD tree of `G`.** -/
theorem IsMDTree.map {t : Node W} (h : (G.comap f).IsMDTree t) : G.IsMDTree (t.map f) := by
  have finj : ∀ a b, f a = f b → a = b := fun a b e => by rw [← hgf a, ← hgf b, e]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [Node.leaves_map]
    have hnd := h.perm.1
    generalize t.leaves = L at hnd
    induction L with
    | nil => exact List.nodup_nil
    | cons a l ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih hnd.2⟩
      obtain ⟨b, hb, e⟩ := List.mem_map.1 hm
      exact hnd.1 (finj b a e ▸ hb)
  · intro x
    rw [Node.leaves_map, ← hfg x]
    exact List.mem_map_of_mem (h.perm.2 (g x))
  · intro k cs hs
    obtain ⟨s', hs', e⟩ := Node.IsSubtree.of_map f hs
    cases s' with
    | leaf a => simp at e
    | node k' cs' =>
      rw [Node.map_node] at e
      injection e with ek ecs
      subst ek; subst ecs
      rw [List.length_map]
      exact h.arity _ _ hs'
  · intro s hs
    obtain ⟨s', hs', rfl⟩ := Node.IsSubtree.of_map f hs
    exact ((isStrong_comap_iff hfg hgf _).1 (h.strong s' hs')).congr fun x =>
      (vset_map hfg hgf s' x).symm
  · intro M hM hne
    have hM' : (G.comap f).IsStrong (fun w => M (f w)) :=
      (isStrong_comap_iff hfg hgf _).2 (hM.congr fun v => by simp [hfg])
    obtain ⟨x, hx⟩ := hne
    obtain ⟨s', hs', hEq⟩ := h.complete _ hM' ⟨g x, by simpa [hfg] using hx⟩
    refine ⟨s'.map f, Node.IsSubtree.map f hs', fun v => ?_⟩
    rw [vset_map hfg hgf, ← hEq (g v)]
    show M v ↔ M (f (g v))
    rw [hfg]
  · intro k cs hs
    obtain ⟨s', hs', e⟩ := Node.IsSubtree.of_map f hs
    cases s' with
    | leaf a => simp at e
    | node k' cs' =>
      rw [Node.map_node] at e
      injection e with ek ecs
      subst ek; subst ecs
      exact labelOK_map hfg hgf (h.label _ _ hs')

end Bij

/-! ### The positional graph of a permutation -/

section Positions

variable [DecidableEq V] {G : Graph V} {τ : List V}

omit [DecidableEq V] in
theorem mem_middle_iff {l₁ l l₂ : List V} (e : τ = l₁ ++ l ++ l₂) (hnd : τ.Nodup) {b : Nat}
    (hb : b < τ.length) : τ[b] ∈ l ↔ l₁.length ≤ b ∧ b < l₁.length + l.length := by
  subst e
  have getL : ∀ k (hk : k < l.length), (l₁ ++ l ++ l₂)[l₁.length + k]'(by simp; omega) = l[k] := by
    intro k hk
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
    simp
  constructor
  · intro h
    obtain ⟨k, hk, ek⟩ := List.mem_iff_getElem.1 h
    have := getL k hk
    rw [ek] at this
    have hk' : l₁.length + k < (l₁ ++ l ++ l₂).length := by simp; omega
    have := (List.Nodup.getElem_inj hnd (hi := hk') (hj := hb)).1 this
    omega
  · intro h
    have e2 : (l₁ ++ l ++ l₂)[b] = l[b - l₁.length]'(by omega) := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
    rw [e2]; exact List.getElem_mem _

variable (hτ : IsPerm τ)
include hτ

/-- Position of a vertex in `τ`. -/
def posOf (v : V) : Fin τ.length := ⟨τ.idxOf v, List.idxOf_lt_length_of_mem (hτ.2 v)⟩

theorem get_posOf (v : V) : τ[(posOf hτ v).val] = v := List.getElem_idxOf _

theorem posOf_get (a : Fin τ.length) : posOf hτ τ[a.val] = a :=
  Fin.ext (List.Nodup.idxOf_getElem hτ.1 a.val a.isLt)

/-- **A factorizing permutation makes the positional order factorizing.** -/
theorem factId_of_isFactorizing (hF : G.IsFactorizing τ) :
    FactId (G.comap (fun a : Fin τ.length => τ[a.val])) := by
  intro M hM hne
  have hfg := get_posOf hτ
  have hgf := posOf_get hτ
  have hM' := (isStrong_comap_iff (G := G) (f := fun a : Fin τ.length => τ[a.val]) hfg hgf M).1 hM
  obtain ⟨l₁, l, l₂, e, hl⟩ := hF.2 _ hM'
  have key : ∀ b : Fin τ.length, M b ↔ l₁.length ≤ b.val ∧ b.val < l₁.length + l.length := by
    intro b
    have := hl τ[b.val]
    simp only [hgf] at this
    rw [this, mem_middle_iff e hτ.1 b.isLt]
  obtain ⟨a, ha⟩ := hne
  have := (key a).1 ha
  refine ⟨l₁.length, l₁.length + l.length - 1, fun b => ?_⟩
  rw [key b]; simp only [rng]; omega

/-- The tree computed by phase 2 for the permutation `τ`, with real vertices at
the leaves. -/
noncomputable def treeOfPerm (G : Graph V) (hpos : 0 < τ.length) : Node V :=
  ((G.comap (fun a : Fin τ.length => τ[a.val])).mdTree hpos).map (fun a => τ[a.val])

/-- **Phase 2 on the original graph.** -/
theorem treeOfPerm_isMDTree (hF : G.IsFactorizing τ) (hpos : 0 < τ.length) :
    G.IsMDTree (treeOfPerm G hpos) :=
  IsMDTree.map (get_posOf hτ) (posOf_get hτ)
    (mdTree_isMDTree hpos (factId_of_isFactorizing hτ hF))

end Positions

/-- **Correctness of the modular decomposition algorithm.**  Run phase 1
(`algo1`, abstract machine `AlgStep`) from the trivial partition `[σ]` until a
stable partition `P` into classes of size ≤ 1: its flattening `τ` is a
factorizing permutation, and phase 2 (`algo2`: strong intervals, their tree and
the `typenoeud` labels) applied to `τ` yields the modular decomposition tree. -/
theorem modular_decomposition_correct [DecidableEq V] (G : Graph V) [DecidableRel G.adj]
    {σ : List V} (hσ : IsPerm σ) (hne : σ ≠ []) {P : OPart V}
    (hr : Star G.AlgStep (.stable [σ]) (.stable P)) (hlen : ∀ X ∈ P, X.length ≤ 1) :
    G.IsFactorizing P.flatten ∧ ∃ (hpos : 0 < P.flatten.length),
      G.IsMDTree (treeOfPerm (τ := P.flatten) G hpos) := by
  have hF := algo1_correct hσ hr hlen
  obtain ⟨v, hv⟩ : ∃ v, v ∈ σ := by
    cases σ with
    | nil => exact absurd rfl hne
    | cons a _ => exact ⟨a, List.mem_cons_self⟩
  have hpos : 0 < P.flatten.length := List.length_pos_of_mem (hF.1.2 v)
  exact ⟨hF, hpos, treeOfPerm_isMDTree hF.1 hF hpos⟩

end Graph

end ModularDecomposition
