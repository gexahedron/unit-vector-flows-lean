module

public import JainFirst.Floer.AffineSewnPolygonPairStructures
import all JainFirst.NativeInterface.V2.AffineFibreExclusiveEnds

/-! Preserved ordered pair profiles on one common selection of inherited affine collars. -/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  {T : DomainTree O} {hT : T.Valid} {keep : Set (Fin T.edges)} {A : AffineContraction T hT keep}

/-- The same actual inherited chart reads both prescribed coefficients on its complete half-strip. -/
theorem AffineCutFamily.exists_prescribedPairCollars_of_pullbacks (C : AffineCutFamily A)
    (hI : C.ExclusiveInputGerms) (hO : C.ExclusiveOutputGerms) (w : Fin (A.contraction.tree.edges + 1))
    (D : (v : Fin (T.edges + 1)) → PolygonData (T.domain v) form)
    (P : O × O → StripData form) (K : ℂ → M → ℂ →L[ℝ] ℝ)
    (J : ℂ → SmoothAlmostComplexStructure I M)
    (hK : ∀ (v : {v // A.contraction.vertex v = w}) (z : ℂ), z ∈ C.region v.val → ∀ x τ,
      K ((A.gauge v.val).toFun z) x (fderivWithin ℝ (A.gauge v.val).toFun closedDisc z τ) =
        (D v.val).hamiltonianForm z x τ)
    (hJ : ∀ (v : {v // A.contraction.vertex v = w}) (z : ℂ), z ∈ C.region v.val →
      J ((A.gauge v.val).toFun z) = (D v.val).complexStructure z)
    (hD : ∀ v i, let S := endHalfStrip (decide (i = 0))
      let G := (D v).endChart i
      let Q := P (T.punctureLabels v i)
      ∀ q ∈ S, ∀ x,
        (∀ τ, (D v).hamiltonianForm (G.toFun q) x (fderivWithin ℝ G.toFun S q τ) =
          τ.2 * Q.hamiltonian (q.2, x)) ∧
        ((D v).complexStructure (G.toFun q)).toEndomorphism x = Q.complexStructure.tangentEndomorphism (q.2, x)) :
    ∃ B : ∀ j, AffineFibreEnd C w j,
      (Pairwise fun i j ↦ Disjoint ((B i).chart.toFun '' endHalfStrip (decide (i = 0)))
        ((B j).chart.toFun '' endHalfStrip (decide (j = 0)))) ∧
      ∀ j, let U := endHalfStrip (decide (j = 0))
        let G := (B j).chart
        let Q := P (A.contraction.tree.punctureLabels w j)
        (⟨(B j).vertex, (B j).index⟩ : Σ v : Fin (T.edges + 1), Fin (T.arity v + 1)) =
          A.originalPuncture w j ∧
        (G.toFun '' U ⊆ C.exclusiveImage (B j).vertex) ∧
        ∃ (r : ℝ) (hr : 0 ≤ r),
          (B j).sourceChart = ((D (B j).vertex).endChart (B j).index).deepen r hr ∧
          ∀ q ∈ U, ∀ x,
            (∀ τ, K (G.toFun q) x (fderivWithin ℝ G.toFun U q τ) = τ.2 * Q.hamiltonian (q.2, x)) ∧
            (J (G.toFun q)).toEndomorphism x = Q.complexStructure.tangentEndomorphism (q.2, x) := by
  choose B r hr hB using fun j ↦ exists_exclusivePrescribedEnd C (fun v ↦ (D v).endChart) hI hO w j
  refine ⟨B, AffineFibreEnd.pairwise_chart_images B, ?_⟩
  intro j
  refine ⟨(hB j).1, (hB j).2.2, r j, hr j, (hB j).2.1, ?_⟩
  intro q hq x
  let b := B j
  refine ⟨fun τ ↦ ?_, ?_⟩
  · exact b.hamiltonianForm_eq_prescribed D (fun l ↦ (P l).hamiltonian) (r j) (hr j) (hB j).2.1 K
      (hK ⟨b.vertex,b.fibre⟩) (fun q' hq' x' τ ↦ (hD b.vertex b.index q' hq' x').1 τ) q hq x τ
  · exact b.structure_eq_prescribed D P (r j) (hr j) (hB j).2.1 J
      (hJ ⟨b.vertex,b.fibre⟩) (fun q' hq' x' ↦ (hD b.vertex b.index q' hq' x').2) q hq x

end JainFirst.NativeInterface.V2.DomainTree

