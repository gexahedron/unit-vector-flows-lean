module

public import JainFirst.Pairwise.CobordismFixedBoundaryCentreSymbol
public import JainFirst.Unconditional.MovingEndInverse.PointModel
public import JainFirst.Pairwise.CobordismFixedBoundaryFiniteStateReadout
public import JainFirst.Floer.V4.PairExistence.SpatialTubeCoefficientFirstJet
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
import all JainFirst.NativeInterface.V2.Strips

/-! Read both coefficients of the fixed-boundary autonomous section at an arbitrary small constant displacement. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 120000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict openStrip : Measure Point)
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)
local instance endOrbitPhysicalFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {u₀ : C(Square, M)} {F : CobordismFixedBoundaryAmbientFrame i u₀}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ F.matrix}

local notation "Features" => (CobordismFixedBoundaryFeatures E W)
local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)

local instance endOrbitPhysicalFeaturesAddGroup : NormedAddCommGroup Features := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance endOrbitPhysicalFeaturesSpace : NormedSpace ℝ Features := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance endOrbitPhysicalJetsAddGroup : NormedAddCommGroup Jets := by
  unfold CobordismFixedBoundarySpatialJets
  infer_instance
local instance endOrbitPhysicalJetsSpace : NormedSpace ℝ Jets := by
  unfold CobordismFixedBoundarySpatialJets
  infer_instance

namespace CobordismFixedBoundarySpatialSectionData

variable (C : CobordismFixedBoundarySpatialSectionData A T δ planes)

theorem orbit_coefficients (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u₀) Floer.closedStrip)
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    {z : Point} (hz : z ∈ openStrip) (x : E)
    (hx : x ∈ ball 0 C.S.radius) (hx' : x ∈ ball 0 T.radius) :
    C.principal (C.background z,x) = C.S.pairPrincipalInFrame A z x ∧
    C.zerothResidual (C.background z,x) = C.S.pairZerothResidualInFrame A z x := by
  let q (w : Point) : Square := (stripParameter w.1, chordParameter w.2)
  let χ := cobordismFixedBoundary_physicalFeatures i u₀ F.matrix
  let Λ := T.smoothReadout
  let ψ := fun w : Point ↦ C.S.tube (w,x)
  let p : Jets × E := (C.background z, x)
  let V := fiberDerivative Λ (χ z, x)
  let L := cobordismFixedBoundary_globalReadout Λ (χ z, x)
  let e : E ≃L[ℝ] E := C.S.tube_frame z x hx
  let D : E →L[ℝ] W := mfderiv I 𝓘(ℝ, W) i (ψ z)
  let A₀ : E →L[ℝ] E := A.complexStructure.tangentEndomorphism (z.2,ψ z)
  let J := spatialAmbientStructure i C.normalize A.complexStructure (z.2,i (ψ z))
  have hzC : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
  have hzN : Floer.closedStrip ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz) (fun _ hw ↦ Ioo_subset_Icc_self hw)
  have htube (w : Point) (v : E) : C.S.tube (w,v) = T.tube (q w,v) := by
    rw [← C.S.compactTube_pullback, C.compactTube_eq]
  have hReadMap : (fun w : Point ↦ Λ (χ w,x)) =ᶠ[𝓝 z] i ∘ ψ := by
    exact Eventually.of_forall fun w ↦
      (T.exact_readout (q w) x hx').symm.trans (congrArg i (htube w x).symm)
  have hψ : ContMDiffOn 𝓘(ℝ, Point) I ∞ ψ Floer.closedStrip :=
    C.S.tube_smooth.comp ((contDiff_id.contDiffOn.prodMk contDiffOn_const).contMDiffOn)
      (fun w hw ↦ ⟨hw,hx⟩)
  have hDiffψ := ((hψ z hzC).contMDiffAt hzN).mdifferentiableAt (by simp)
  have hχ := contDiffOn_cobordismFixedBoundary_physicalFeatures i u₀ F hu
  have hχd := ((hχ z hzC).contDiffAt hzN).differentiableAt (by simp)
  have hΛd := (T.readout_smooth.differentiable (by simp) (χ z,x)).hasFDerivAt.comp z
    (hχd.hasFDerivAt.prodMk (hasFDerivAt_const x z))
  have hPoint : cobordismFixedBoundary_valueFeature p = (χ z,x) := by
    change cobordismFixedBoundary_valueFeature (C.background z,x) = _
    rw [C.background_exact z hzC]
    rfl
  have hTime : cobordismFixedBoundary_timedValue Λ p = (z.2,i (ψ z)) :=
    (C.finiteState_timedValue z hzC x hx').trans
      (congrArg (fun y : M ↦ (z.2,i y)) (htube z x).symm)
  have hHorizontal (w : Point) :
      cobordismFixedBoundary_horizontal Λ p w = D (mfderiv 𝓘(ℝ, Point) I ψ z w) := by
    have hphys := mfderiv_comp_apply z (i.contMDiff.mdifferentiableAt (by simp)) hDiffψ w
    rw [mfderiv_eq_fderiv] at hphys
    have hDer := congrArg (fun B : Point →L[ℝ] W ↦ B w) (hΛd.congr_of_eventuallyEq hReadMap.symm).fderiv
    change fderiv ℝ (i ∘ ψ) z w = fderiv ℝ Λ (χ z,x) (fderiv ℝ χ z w,0) at hDer
    refine Eq.trans ?_ (hDer.symm.trans hphys)
    change cobordismFixedBoundary_horizontal Λ (C.background z,x) w = _
    rw [C.background_exact z hzC]
    change fderiv ℝ Λ (χ z,x) (fderivWithin ℝ χ Floer.closedStrip z w,0) = _
    rw [fderivWithin_of_mem_nhds hzN]
  have hVD (v : E) : V v = D (e.symm v) := by
    have h := DFunLike.congr_fun (T.derivative_readout (q z) x hx') v
    let di (m : M) : E →L[ℝ] W := mfderiv I 𝓘(ℝ, W) i m
    change V v = di (T.tube (q z,x))
      (mfderiv 𝓘(ℝ, E) I (fun d ↦ T.tube (q z,d)) x v) at h
    rw [← htube,show (fun d : E ↦ T.tube (q z,d)) = (fun d ↦ C.S.tube (z,d))
      from funext (fun d ↦ (htube z d).symm)] at h
    exact h.trans (congrArg (fun y : E ↦ D y) (C.S.tube_frame_symm z x hx v).symm)
  have hLV : LeftInverse L V := cobordismFixedBoundary_globalReadout_left
    (T.readout_deriv_injective (q z) x hx')
  have hLD (v : E) : L (D v) = e v := by
    have h := hVD (e v)
    rw [e.symm_apply_apply] at h
    rw [← h]
    exact hLV (e v)
  have hJ (v : E) : J (D v) = D (A₀ v) :=
    spatialAmbientStructure_apply_inclusion i C.normalize A.complexStructure C.O_open i.contMDiff
      C.normalize_smooth (fun y _ ↦ C.ambientInclusion (mem_range_self y)) C.normalize_left z.2 _ v
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    have hg : C.principal p v = L (J (V v)) := by
      rw [C.principal_eq]
      unfold cobordismFixedBoundary_principal
      rw [hPoint,hTime]
      rfl
    change C.principal p v = _
    rw [hg,hVD,hJ,hLD,SpatialStripTube.pairPrincipalInFrame,dite_eq_left hx]
    rfl
  · have hf : C.zerothResidual p =
        L (cobordismFixedBoundary_horizontal Λ p ds + J (cobordismFixedBoundary_horizontal Λ p dt)) := by
      rw [C.zerothResidual_eq]
      unfold cobordismFixedBoundary_zerothResidual
      rw [hPoint,hTime]
    change C.zerothResidual p = _
    rw [hf,hHorizontal,hHorizontal,hJ,← map_add,hLD,SpatialStripTube.pairZerothResidualInFrame,
      dite_eq_left hx,show (fun y ↦ A.hamiltonian (z.2,y)) = fun _ ↦ 0 from funext (hZero z.2),
      SmoothTwoForm.hamiltonianVectorField_const,Pi.zero_apply,sub_zero]
    rfl

end CobordismFixedBoundarySpatialSectionData

end JainFirst.Pairwise
