module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryRetainedLocalReadout
public import JainFirst.Floer.V4.PairExistence.SpatialStripShiftFrameCovariance
public import JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition
import all JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition
import all JainFirst.Pairwise.CobordismFixedBoundaryEndCoordinates
import all JainFirst.Native.BlockF2ClosedCore

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Agreement of the exact native pair-frame coefficients and the
nonlinear residual's original finite feature formulas. The Hamiltonian
vanishes on this literal selected cylindrical branch. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2
open JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 120000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ds" => ((1,0) : Point)
local notation "dt" => ((0,1) : Point)

section Chart

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

omit [FiniteDimensional ℝ E] in
/-- At the actual point of a zero-H tube, freeze only the time at which
the almost-complex structure is evaluated. Both coordinate derivatives
are taken in the actual displaced physical chart. -/
theorem zeroHamiltonian_pairCoefficients_eq_coordinateTube
    (U : SpatialStripTube I (M := M) δ planes) (A : StripData form)
    (hZero : ∀ t y, A.hamiltonian (t,y) = 0)
    (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    {z : Point} (hz : z ∈ openStrip) {x : E} (hx : x ∈ ball (0 : E) U.radius)
    (hy : U.tube (z,x) ∈ ψ.source) :
    let Φ := U.coordinateTube ψ
    let V := chartFibreFDeriv Φ z x
    let J := cobordismFixedBoundary_endComplex A ψ (z.2,Φ (z,x))
    U.pairPrincipalInFrame A z x = V.inverse.comp (J.comp V) ∧
      U.pairZerothResidualInFrame A z x = V.inverse (spatialChartCRResidual Φ (fun _ ↦ J) ds dt z x) := by
  intro Φ V J
  let ℐ := A.complexStructure.freezeSmooth z.2
  let G := U.tube_frame z x hx
  let C := partialChartFrame ψ (U.tube (z,x)) hy
  let B := U.coordinateTubeFibreEquiv ψ z x hx hy
  have hV : V = B.toContinuousLinearMap := U.chartFibreFDeriv_coordinateTube_eq ψ hz hx hy
  have hJ (v : E) : C (A.complexStructure.tangentEndomorphism (z.2,U.tube (z,x)) v) = J (C v) := by
    have h := partialChartFrame_structure ℐ ψ hy v
    simpa only [ℐ,C,J,Φ,SpatialStripTube.coordinateTube,Function.comp_apply,
      cobordismFixedBoundary_endComplex,ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_apply] using h
  constructor
  · rw [hV,ContinuousLinearMap.inverse_equiv]
    apply ContinuousLinearMap.ext
    intro v
    simp only [SpatialStripTube.pairPrincipalInFrame,dite_eq_left hx,ContinuousLinearMap.comp_apply]
    have hB : B = G.symm.trans C := rfl
    rw [hB]
    change G (A.complexStructure.tangentEndomorphism (z.2,U.tube (z,x)) (G.symm v)) =
      G (C.symm (J (C (G.symm v))))
    rw [← hJ,C.symm_apply_apply]
  · have hLower : U.pairZerothResidualInFrame A z x = U.geometricResidualInFrame ℐ z x := by
      simp only [SpatialStripTube.pairZerothResidualInFrame,SpatialStripTube.geometricResidualInFrame,
        dite_eq_left hx, show (fun y ↦ A.hamiltonian (z.2,y)) = fun _ ↦ 0 from funext (hZero z.2),
        SmoothTwoForm.hamiltonianVectorField_const,Pi.zero_apply,sub_zero,ℐ,
        ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
        ContMDiffAlmostComplexStructureFamily.freeze_apply]
    rw [hLower,U.geometricResidualInFrame_eq_coordinateTube ψ ℐ hz hx hy]
    rfl

end Chart

section Component

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u : C(Square,M)} {Fr : CobordismFixedBoundaryAmbientFrame i u}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u Fr.matrix}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ}
  {PL : Bool → ℝ → Submodule ℝ E}

omit [I.Boundaryless] in
/-- The original ambient feature formulas in a selected cylindrical
component are the actual pair-frame coefficients of its own weighted
tube. Exact ambient readback intertwines both longitudinal and transverse
directions at the actual displaced point. -/
theorem originalCylindricalComponent_coefficients_eq_pair
    (C : CobordismFixedBoundarySpatialSectionData A T δ PL)
    (hu : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap u) closedStrip)
    (hZero : ∀ t y, A.hamiltonian (t,y) = 0)
    {z : Point} (hz : z ∈ openStrip) {x : E}
    (hx : x ∈ ball (0 : E) C.S.radius) (hxT : x ∈ ball (0 : E) T.radius) :
    C.principal (C.background z,x) = C.S.pairPrincipalInFrame A z x ∧
    C.zerothResidual (C.background z,x) = C.S.pairZerothResidualInFrame A z x := by
  let χ := cobordismFixedBoundary_physicalFeatures i u Fr.matrix
  let F := T.smoothReadout
  let v := (C.background z,x)
  let q := cobordismFixedBoundary_valueFeature v
  let R := cobordismFixedBoundary_globalReadout F q
  let U := C.S
  let J := spatialAmbientStructure i C.normalize A.complexStructure
  let e := U.tube_frame z x hx
  let y := U.tube (z,x)
  let L : TangentSpace I y →L[ℝ] W := mfderiv I 𝓘(ℝ,W) i y
  let Ψ (p : Point × E) := F (χ p.1,p.2)
  have hc : z ∈ closedStrip := Ioo_subset_Icc_self hz
  have hn := stripClosed_mem_nhds hz
  have hBg : C.background z = (χ z,fderiv ℝ χ z) := by
    rw [C.background_exact z hc,cobordismFixedBoundary_spatialJetAt,fderivWithin_of_mem_nhds hn]
  have hq : q = (χ z,x) := by simp only [q,v,cobordismFixedBoundary_valueFeature,hBg]
  have hDom : q ∈ cobordismFixedBoundary_readoutDomain F :=
    (C.coefficientDomain ⟨C.background_mem (subset_closure (mem_range_self z)),hx⟩).1
  have hU (w : Point) (b : E) : U.tube (w,b) = T.tube ((stripParameter w.1,chordParameter w.2),b) := by
    rw [← U.compactTube_pullback,C.compactTube_eq]
  have hEmb : Ψ =ᶠ[𝓝 (z,x)] i ∘ U.tube := by
    filter_upwards [prod_mem_nhds hn (isOpen_ball.mem_nhds hxT)] with p hp
    change F (χ p.1,p.2) = i (U.tube p)
    rw [hU p.1 p.2]
    exact (T.exact_readout _ _ hp.2).symm
  have hV (b : E) : fiberDerivative F q b = L (e.symm b) := by
    have he : (Ψ ∘ fun b : E ↦ (z,b)) =ᶠ[𝓝 x] ((i ∘ U.tube) ∘ fun b : E ↦ (z,b)) :=
      hEmb.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt.tendsto
    have hDf := hasFDerivAt_fiberDerivative F (T.readout_smooth.differentiable (by simp) (χ z,x))
    have hP := U.tube_smooth (z,x) ⟨hc,hx⟩
    have hP' := hP.contMDiffAt (prod_mem_nhds hn (isOpen_ball.mem_nhds hx))
    have hComp := hP'.comp x (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt
    have hF := hComp.mdifferentiableAt (by simp)
    rw [hq,← hDf.fderiv,show (fun b ↦ F (χ z,b)) = Ψ ∘ fun b ↦ (z,b) from rfl]
    change fderiv ℝ (Ψ ∘ fun b : E ↦ (z,b)) x b = _
    rw [he.fderiv_eq]
    change fderiv ℝ (i ∘ fun b ↦ U.tube (z,b)) x b = L (e.symm b)
    have h := mfderiv_comp_apply x (i.contMDiff.mdifferentiableAt (by simp)) hF b
    rw [mfderiv_eq_fderiv] at h
    exact h.trans (congrArg L (U.tube_frame_symm z x hx b).symm)
  have hH (a : Point) : cobordismFixedBoundary_horizontal F v a =
      L (mfderiv 𝓘(ℝ,Point) I (fun w ↦ U.tube (w,x)) z a) := by
    have hχ0 := (contDiffOn_cobordismFixedBoundary_physicalFeatures i u Fr hu) z hc
    have hχ := (hχ0.contDiffAt hn).differentiableAt (by simp)
    have hDf := (T.readout_smooth.differentiable (by simp) (χ z,x)).hasFDerivAt.comp z
      (hχ.hasFDerivAt.prodMk (hasFDerivAt_const x z))
    have he : (Ψ ∘ fun w : Point ↦ (w,x)) =ᶠ[𝓝 z] ((i ∘ U.tube) ∘ fun w : Point ↦ (w,x)) :=
      hEmb.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt.tendsto
    have hP := U.tube_smooth (z,x) ⟨hc,hx⟩
    have hP' := hP.contMDiffAt (prod_mem_nhds hn (isOpen_ball.mem_nhds hx))
    have hComp := hP'.comp z (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
    have hF := hComp.mdifferentiableAt (by simp)
    have hh := DFunLike.congr_fun hDf.fderiv a
    change fderiv ℝ (Ψ ∘ fun w ↦ (w,x)) z a = fderiv ℝ F (χ z,x) (fderiv ℝ χ z a,0) at hh
    rw [he.fderiv_eq] at hh
    have hm := mfderiv_comp_apply z (i.contMDiff.mdifferentiableAt (by simp)) hF a
    rw [mfderiv_eq_fderiv] at hm
    change fderiv ℝ (i ∘ fun w ↦ U.tube (w,x)) z a = _ at hm
    change fderiv ℝ F q ((C.background z).2 a,0) = _
    rw [hq,hBg]
    exact hh.symm.trans hm
  have hR (t : TangentSpace I y) : R (L t) = e t := by
    have hh := hV (e t)
    rw [e.symm_apply_apply] at hh
    rw [← hh]
    exact cobordismFixedBoundary_globalReadout_left hDom _
  have hJ (v : TangentSpace I y) :
      J (z.2,i y) (L v) = L (A.complexStructure.tangentEndomorphism (z.2,y) v) :=
    spatialAmbientStructure_apply_inclusion i C.normalize A.complexStructure C.O_open i.contMDiff C.normalize_smooth
      (fun p _ ↦ C.ambientInclusion (mem_range_self p)) C.normalize_left z.2 y v
  have ht : cobordismFixedBoundary_timedValue F v = (z.2,i y) := by
    change cobordismFixedBoundary_timedValue F (C.background z,x) = _
    rw [C.finiteState_timedValue z hc x hxT]
    change (z.2,i (T.tube ((stripParameter z.1,chordParameter z.2),x))) = (z.2,i (U.tube (z,x)))
    rw [hU]
  constructor
  · rw [C.principal_eq,SpatialStripTube.pairPrincipalInFrame,dite_eq_left hx]
    apply ContinuousLinearMap.ext
    intro b
    change R (J (cobordismFixedBoundary_timedValue F v) (fiberDerivative F q b)) =
      e (A.complexStructure.tangentEndomorphism (z.2,y) (e.symm b))
    rw [ht,hV,hJ,hR]
  · rw [C.zerothResidual_eq,SpatialStripTube.pairZerothResidualInFrame,dite_eq_left hx]
    change R (cobordismFixedBoundary_horizontal F v ds +
      J (cobordismFixedBoundary_timedValue F v) (cobordismFixedBoundary_horizontal F v dt)) = _
    rw [ht,hH,hH,hJ,← map_add,hR]
    rw [show (fun y ↦ A.hamiltonian (z.2,y)) = fun _ ↦ 0 from funext (hZero z.2),
      SmoothTwoForm.hamiltonianVectorField_const,Pi.zero_apply,sub_zero]

end Component

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.zeroHamiltonian_pairCoefficients_eq_coordinateTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.zeroHamiltonian_pairCoefficients_eq_coordinateTube

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.originalCylindricalComponent_coefficients_eq_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.originalCylindricalComponent_coefficients_eq_pair
