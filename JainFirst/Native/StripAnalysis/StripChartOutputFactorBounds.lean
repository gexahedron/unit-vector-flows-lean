module

public import JainFirst.Native.StripAnalysis.StripChartLocalInverse
public import JainFirst.Native.StripAnalysis.GeometricHalfStripTailModel
import all JainFirst.Native.StripAnalysis.GeometricHalfStripTailModel
import all JainFirst.Native.BlockF2ActualEndCoefficients
import JainFirst.Floer.V4.PairExistence.StationaryAdaptedCharts

/-! The exact target factors used in the collar operator inherit uniform
bounds from the actual normalized chart structure and fibre maps. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.StripAnalysis

open Floer JainFirst.Floer.V4

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Under the actual complex-frame intertwining, both the transverse-to-
longitudinal target factor and its inverse use the same bounded chart field. -/
theorem stripChartOutputFactor_bounds
    (C : V →L[ℝ] W) (J : V →L[ℝ] V) (A : W →L[ℝ] W)
    (hC : C.IsInvertible) (hJ : ∀ u, J (J u) = -u) (hInter : A.comp C = C.comp J) :
    (C.comp J).IsInvertible ∧
      (C.comp J).inverse = C.inverse.comp (-A) ∧
      ‖C.comp J‖ ≤ ‖A‖ * ‖C‖ ∧ ‖(C.comp J).inverse‖ ≤ ‖C.inverse‖ * ‖A‖ := by
  obtain ⟨hI,hIn⟩ := stripChartOutputFactor_inverse C J hC hJ
  have hComm : (-J).comp C.inverse = C.inverse.comp (-A) := by
    ext a
    have he : A a = C (J (C.inverse a)) := by
      have h := DFunLike.congr_fun hInter (C.inverse a)
      simpa only [ContinuousLinearMap.comp_apply,hC.self_apply_inverse] using h
    have h := congrArg C.inverse he
    rw [hC.inverse_apply_self] at h
    change -(J (C.inverse a)) = C.inverse (-A a)
    rw [map_neg,h]
  have hInv : (C.comp J).inverse = C.inverse.comp (-A) := hIn.trans hComm
  refine ⟨hI,hInv,?_,?_⟩
  · rw [← hInter]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  · rw [hInv,← norm_neg A]
    exact ContinuousLinearMap.opNorm_comp_le _ _

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]

omit [I.Boundaryless] in
/-- Source chart expressions that agree near a point give the identical
principal and zeroth coefficient with the original within-strip derivative. -/
theorem stripEndChartJetSymbol_eq_of_eventuallyEq
    (J : SmoothAlmostComplexStructure I M) (ψ : PartialDiffeomorph I 𝓘(ℝ,V) M V ∞)
    {u u' : ℝ × ℝ → M} {q : ℝ × ℝ} (h : u =ᶠ[𝓝 q] u') :
    stripEndChartJetSymbol J ψ u q = stripEndChartJetSymbol J ψ u' q := by
  have hw : (ψ ∘ u) =ᶠ[𝓝 q] ψ ∘ u' :=
    h.mono fun _ hq ↦ congrArg (fun x : M ↦ ψ x) hq
  have hD := hw.fderivWithin_eq_of_nhds (𝕜 := ℝ) (s := closedStrip)
  have hValue := hw.self_of_nhds
  unfold stripEndChartJetSymbol stripEndChartPrincipal stripEndChartZerothOrder
    JainFirst.Native.Slice.Block.stripChartZerothOrder
  change stripCRJetCoefficient (J.chartPushforward ψ.toOpenPartialHomeomorph ((ψ ∘ u) q)) _ =
    stripCRJetCoefficient (J.chartPushforward ψ.toOpenPartialHomeomorph ((ψ ∘ u') q)) _
  rw [hD,hValue]

/-- The chart complex field is bounded on the whole closed width of the
same end once its actual reverse-flow image approaches the prescribed center. -/
theorem exists_bounded_stripEndChartPrincipal_tail
    (out : Bool) (J : SmoothAlmostComplexStructure I M)
    (ψ : PartialDiffeomorph I 𝓘(ℝ,V) M V ∞) (u : ℝ × ℝ → M) {x : M}
    (hψ : x ∈ ψ.source)
    (hLim : Tendsto u (endFilter out ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 x)) :
    ∃ R ≥ (0 : ℝ), ∃ B > 0, ∀ q ∈ closedStrip, R < signedStripTailLength out q →
      ‖stripEndChartPrincipal J ψ u q‖ ≤ B := by
  let Jψ := J.chartPushforward ψ.toOpenPartialHomeomorph
  have hJ : ContinuousAt Jψ (ψ x) :=
    (contDiffOn_partialChartStructure J ψ).continuousOn.continuousAt
      (ψ.open_target.mem_nhds (ψ.map_source hψ))
  have hS : ContinuousAt ψ x := ψ.contMDiffOn.continuousOn.continuousAt (ψ.open_source.mem_nhds hψ)
  have h := ((hJ.comp hS).tendsto.comp hLim).eventually
    ((isOpen_lt continuous_norm continuous_const).mem_nhds (lt_add_one ‖Jψ (ψ x)‖))
  have hTail := eventually_prod_principal_iff.mp h
  obtain ⟨R,hR,hDepth⟩ := signedTailThreshold out hTail
  exact ⟨R,hR,‖Jψ (ψ x)‖ + 1,by positivity,
    fun q hq hq' ↦ (hDepth q hq' q.2 hq).le⟩

end JainFirst.Native.StripAnalysis
