import ModularDecomposition.Algo7
import ModularDecomposition.Progress

/-!
# The computed phase 2 on the original graph

`treeOfPermComputed G τ` runs the computed phase 2 (`algo2Tree`: generator,
Algos 3, 5, 6, sorting, Algo 7, `typenoeud`) on the positional graph of `τ`
and puts the vertices of `τ` at the leaves. It equals `treeOfPerm`, so
`modular_decomposition_correct` / `modular_decomposition_total` apply to it.
-/

namespace ModularDecomposition

universe u

namespace Graph

variable {V : Type u} [DecidableEq V] {G : Graph V} [DecidableRel G.adj]

instance comapDecidable {W : Type} (f : W → V) : DecidableRel (G.comap f).adj :=
  fun a b => inferInstanceAs (Decidable (G.adj (f a) (f b)))

/-- Phase 2 as computed, on the original graph. -/
def treeOfPermComputed (G : Graph V) [DecidableRel G.adj] {τ : List V} (hpos : 0 < τ.length) :
    Node V :=
  ((G.comap (fun a : Fin τ.length => τ[a.val])).algo2Tree hpos).map (fun a => τ[a.val])

theorem treeOfPermComputed_eq {τ : List V} (hτ : IsPerm τ) (hF : G.IsFactorizing τ)
    (hpos : 0 < τ.length) : treeOfPermComputed G hpos = treeOfPerm G hpos := by
  unfold treeOfPermComputed treeOfPerm
  rw [algo2Tree_eq hpos (factId_of_isFactorizing hτ hF)]

/-- **The computed algorithm is correct**: phase 1 (any terminating run) then the
computed phase 2 yields the modular decomposition tree. -/
theorem computed_correct {σ : List V} (hσ : IsPerm σ) (hne : σ ≠ []) {P : OPart V}
    (hr : Star G.AlgStep (.stable [σ]) (.stable P)) (hlen : ∀ X ∈ P, X.length ≤ 1) :
    ∃ hpos : 0 < P.flatten.length, G.IsMDTree (treeOfPermComputed (τ := P.flatten) G hpos) := by
  obtain ⟨hF, hpos, ht⟩ := modular_decomposition_correct G hσ hne hr hlen
  exact ⟨hpos, by rw [treeOfPermComputed_eq hF.1 hF hpos]; exact ht⟩

end Graph

end ModularDecomposition
