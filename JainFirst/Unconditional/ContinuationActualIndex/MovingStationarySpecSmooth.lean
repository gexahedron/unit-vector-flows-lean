module

public import JainFirst.Pairwise.HamiltonianImageContinuationChartCompactness
import JainFirst.Floer.V4.PairExistence.ChordEndSmoothCoordinates
import JainFirst.Floer.V4.PairExistence.StationaryAdaptedCharts
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! Smoothness in the original fixed physical end frame. The auxiliary
local chart is used only to read smoothness at the one fixed point. -/

@[expose] public noncomputable section

open Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 900000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}

/-- The literal spectral ACS of the stationary end datum is smooth on the model fibre
in the supplied constant physical endpoint frame. Neither the datum nor the
frame is changed, and the coefficient is not extended by clamping time. -/
theorem stationaryEndFixedFrame_spec_contDiff
    (P : StripData form) (x : M) (e : E ≃L[ℝ] TangentSpace I x)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (hx : x ∈ ψ.source) :
    ContDiff ℝ ∞ (fun t : ℝ ↦
      (((ContinuationData.ofStripData P).targetStructure (0,t) x).transport
        e.symm.toLinearEquiv).toLinearMap.toContinuousLinearMap) := by
  let A : TangentSpace I x →L[ℝ] E := mfderiv I 𝓘(ℝ, E) ψ x
  let G : E ≃L[ℝ] E := e.trans (partialChartFrame ψ x hx)
  let Jc (t : ℝ) := chordEndChartStructure P.complexStructure ψ (t,ψ x)
  let J (t : ℝ) := ((ContinuationData.ofStripData P).targetStructure (0,t) x).transport
    e.symm.toLinearEquiv
  have hA (v : E) : G v = A (e v) :=
    DFunLike.congr_fun (partialChartFrame_toContinuousLinearMap ψ x hx) (e v)
  have hArg : ContDiff ℝ ∞ (fun t : ℝ ↦ (t,ψ x)) := contDiff_id.prodMk contDiff_const
  have hC : ContDiff ℝ ∞ Jc := by
    rw [← contDiffOn_univ]
    exact (contDiffOn_chordEndChartStructure P.complexStructure ψ).comp hArg.contDiffOn
      (fun t _ ↦ ⟨mem_univ t,ψ.map_source hx⟩)
  have hRead (t : ℝ) (w : TangentSpace I x) :
      ((ContinuationData.ofStripData P).targetStructure (0,t) x) w =
        (P.complexStructure.tangentEndomorphism (t,x) w : E) := by
    simp only [ContinuationData.targetStructure_apply, ContinuationData.ofStripData,
      ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.comp, ContMDiffAlmostComplexStructureFamily.ofContMDiff,
      ContMDiffSection.coeFn_mk, ContMDiffMap.coeFn_mk]
  change ContDiff ℝ ∞ (fun t : ℝ ↦ (J t).toLinearMap.toContinuousLinearMap)
  have hEq : (fun t : ℝ ↦ (J t).toLinearMap.toContinuousLinearMap) =
      fun t ↦ G.symm.toContinuousLinearMap.comp ((Jc t).comp G.toContinuousLinearMap) := by
    funext t
    apply ContinuousLinearMap.ext
    intro v
    change e.symm (((ContinuationData.ofStripData P).targetStructure (0,t) x) (e v)) =
      G.symm (Jc t (G v))
    apply G.injective
    rw [G.apply_symm_apply]
    calc
      G (e.symm (((ContinuationData.ofStripData P).targetStructure (0,t) x) (e v))) =
          A (((ContinuationData.ofStripData P).targetStructure (0,t) x) (e v)) := by
        rw [hA, e.apply_symm_apply]
      _ = A (P.complexStructure.tangentEndomorphism (t,x) (e v)) := by
        rw [hRead t (e v)]
      _ = Jc t (G v) :=
        (chordEndChartStructure_mfderiv P.complexStructure ψ t hx (e v)).symm.trans
          (congrArg (Jc t) (hA v).symm)
  rw [hEq]
  exact contDiff_const.clm_comp (hC.clm_comp contDiff_const)

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationFredholm.stationaryEndFixedFrame_spec_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stationaryEndFixedFrame_spec_contDiff

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
