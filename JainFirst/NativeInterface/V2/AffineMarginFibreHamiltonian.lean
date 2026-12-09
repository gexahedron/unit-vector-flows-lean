module

public import JainFirst.NativeInterface.V2.AffineFibreExclusiveHamiltonian
public import JainFirst.NativeInterface.V2.AffineTreeMarginExclusiveGerms
public import JainFirst.NativeInterface.V2.AffineTreeMarginTopology

/-! Exact Hamiltonian coefficients on the actual inset cuts and all inherited end charts. -/

open Set TauCeti
open scoped ContDiff Manifold

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer

set_option backward.isDefEq.respectTransparency false

variable {F H M O : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- The actual inset cuts give a smooth Hamiltonian one-form on each sewn fibre
with exact agreement on all cut regions and every surviving end. -/
theorem affineMarginHamiltonianForm_exists_endCompatible (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e)
    (w : Fin ((T.affineContract hT p hp).contraction.tree.edges + 1))
    (D : (v : Fin (T.edges + 1)) → PolygonData (T.domain v) form)
    (pair : O × O → (ℝ × M) → ℝ)
    (hEnd : ∀ v i,
      let S := endHalfStrip (decide (i = 0))
      let G := (D v).endChart i
      ∀ q ∈ S, ∀ x v₀, (D v).hamiltonianForm (G.toFun q) x (fderivWithin ℝ G.toFun S q v₀) =
        v₀.2 * pair (T.punctureLabels v i) (q.2, x))
    (hmatch : let A := T.affineContract hT p hp
      let C := T.affineMarginCutFamily hT p hp
      ∀ (u v : {v // A.contraction.vertex v = w}), u.val ≠ v.val → ∀ z : ℂ,
        let f := (A.gauge u.val).trans (A.gauge v.val).symm
        z ∈ C.thin u.val → f.toFun z ∈ C.thin v.val → ∀ x v₀,
          (D v.val).hamiltonianForm (f.toFun z) x (fderivWithin ℝ f.toFun closedDisc z v₀) =
            (D u.val).hamiltonianForm z x v₀) :
    let A := T.affineContract hT p hp
    let C := T.affineMarginCutFamily hT p hp
    let S := (A.contraction.tree.domain w).surface
    ∃ K : ℂ → M → ℂ →L[ℝ] ℝ,
      (∀ v, ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ K p.1 p.2 v) (S ×ˢ univ)) ∧
      (∀ (v : {v // A.contraction.vertex v = w}) (z : ℂ), z ∈ C.region v.val → ∀ x v₀,
        K ((A.gauge v.val).toFun z) x (fderivWithin ℝ (A.gauge v.val).toFun closedDisc z v₀) =
          (D v.val).hamiltonianForm z x v₀) ∧
      ∃ B : ∀ j, AffineFibreEnd C w j,
        (Pairwise fun i j ↦ Disjoint ((B i).chart.toFun '' endHalfStrip (decide (i = 0)))
          ((B j).chart.toFun '' endHalfStrip (decide (j = 0)))) ∧
        ∀ j,
          let U := endHalfStrip (decide (j = 0))
          (⟨(B j).vertex, (B j).index⟩ : Σ v : Fin (T.edges + 1), Fin (T.arity v + 1)) =
            A.originalPuncture w j ∧
          ((B j).chart.toFun '' U ⊆ C.exclusiveImage (B j).vertex) ∧
          ∀ q ∈ U, ∀ x v₀, K ((B j).chart.toFun q) x
              (fderivWithin ℝ (B j).chart.toFun U q v₀) =
            v₀.2 * pair (A.contraction.tree.punctureLabels w j) (q.2, x) := by
  let C := T.affineMarginCutFamily hT p hp
  obtain ⟨K, hSmooth, hK⟩ := C.hamiltonianForm_exists (affineMarginCutFamily_openRegions T hT p hp) w D hmatch
  obtain ⟨hI, hO⟩ := affineMarginCutFamily_exclusiveGerms T hT p hp
  exact ⟨K, hSmooth, hK, C.exists_prescribedCollars_of_pullback hI hO w D pair K hK hEnd⟩

end JainFirst.NativeInterface.V2.DomainTree

