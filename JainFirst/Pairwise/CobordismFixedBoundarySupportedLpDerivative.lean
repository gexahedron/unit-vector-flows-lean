module

public import JainFirst.Pairwise.CobordismFixedBoundarySupportedResidual
public import JainFirst.Pairwise.CobordismFixedBoundarySupportedVariation
public import JainFirst.Pairwise.CobordismFixedBoundarySupportedWindow
public import JainFirst.Native.SpatialRelativeSection
import all JainFirst.Floer.StripCore
import all JainFirst.NativeInterface.V2.Strips

/-!
# The exact weighted L⁴ derivative along a supported real path

The existing native completed section and its original centre frame are
kept. If the chosen field's closed support avoids both complete chord
faces, the apparent finite window drops out both from the actual
residual and its derivative. No choice of the paper's admissible support
or of a simultaneous Banach parameter space is asserted.
-/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "dt" => ((0, 1) : Point)
local instance supportedScalarLpFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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
  {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
  {F : CobordismFixedBoundaryAmbientFrame i u.map}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}
  (C : CobordismFixedBoundarySpatialSectionData A T δ planes)

local notation "Features" => (CobordismFixedBoundaryFeatures E W)
local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)
local notation "Field" => Cₛ^∞⟮ModelWithCorners.prod (𝓘(ℝ)) I; E →L[ℝ] E,
  fun q : ℝ × M ↦ verticalTangentBundle I M 𝓘(ℝ) ℝ q →L[ℝ]
    verticalTangentBundle I M 𝓘(ℝ) ℝ q⟯

local instance supportedScalarLpFiniteMatrix : FiniteDimensional ℝ (E →L[ℝ] W) := ContinuousLinearMap.finiteDimensional
local instance supportedScalarLpFeaturesAddGroup : NormedAddCommGroup Features := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance supportedScalarLpFeaturesSpace : NormedSpace ℝ Features := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance supportedScalarLpJetsAddGroup : NormedAddCommGroup Jets := by
  unfold CobordismFixedBoundarySpatialJets
  infer_instance
local instance supportedScalarLpJetsSpace : NormedSpace ℝ Jets := by
  unfold CobordismFixedBoundarySpatialJets
  infer_instance
local instance supportedScalarLpFiniteFeatureDerivative : FiniteDimensional ℝ (Point →L[ℝ] Features) := ContinuousLinearMap.finiteDimensional
local instance supportedScalarLpProperJets : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance supportedScalarLpProperModel : ProperSpace E := FiniteDimensional.proper ℝ E

/-- The actual weighted nonlinear section at its unmodified state centre
has the genuine `L⁴` derivative along the native supported structure path.
Disjointness is from the two literal whole time-target chord faces, not
from substituted model chords. The final formula has no cutoff. -/
theorem exists_cobordismFixedBoundary_supportedVariation_weightedDerivative
    (hform : form.IsNondegenerate) (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (Y : Field) (hY : ∀ q : ℝ × M, (Y q).toLinearMap ∈
      (hform.symplecticFormAt q.2).compatibleTangentSpace (A.complexStructure.almostComplexStructureAt q))
    (hEnd : ∀ (out : Bool) (t : ChordInterval),
      ((t : ℝ), (if out then output else input).val t) ∉ Y.tsupport) :
    ∃ B : ℝ → StripData form, (∀ a, (B a).hamiltonian = A.hamiltonian) ∧
      JointStripComplexSmooth (fun a ↦ (B a).complexStructure) ∧
      (∀ a q, (a = 0 ∨ q ∉ Y.tsupport) →
        (B a).complexStructure.tangentEndomorphism q = A.complexStructure.tangentEndomorphism q) ∧
      ∃ (P : ℝ → StripLp (E := E) 4) (y : StripLp (E := E) 4),
        P 0 = C.sectionMap 0 ∧ HasDerivAt P y 0 ∧
        (∀ a, P a =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
          (F.frame (stripParameter z.1, chordParameter z.2)).symm (stripResidual (B a) u.map z)) ∧
        y =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
          (F.frame (stripParameter z.1, chordParameter z.2)).symm
            (Y (z.2, stripMap u.map z) (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z dt)) := by
  obtain ⟨R, _, hR⟩ := exists_cobordismFixedBoundary_supportedWindow_of_endFaces u Y.isClosed_tsupport hEnd
  let read (z : Point) : TangentSpace I (stripMap u.map z) →L[ℝ] E :=
    (F.frame (stripParameter z.1, chordParameter z.2)).symm.toContinuousLinearMap
  have hRead (z : Point) (v : TangentSpace I (stripMap u.map z)) :
      read z v = (F.frame (stripParameter z.1, chordParameter z.2)).symm v :=
    congrFun (ContinuousLinearEquiv.coe_coe (F.frame (stripParameter z.1, chordParameter z.2)).symm) v
  obtain ⟨B, hBH, hBs, hFix, hVel⟩ := exists_cobordismFixedBoundary_supportedVariation_residualDerivative
    hform A u hZero Y hY (fun _ ↦ 1) read
  let G := C.supportedPrincipal B
  let D := C.supportedZerothResidual B
  obtain ⟨hG, hD⟩ := C.supportedCoefficients_smooth B hBs
  let P (a : ℝ) : StripLp (E := E) 4 :=
    C.S.spatialRelativeSection (Z := Jets) C.background C.U C.U_open 0 G D hG hD R (0, a)
  have hZeroB (a t : ℝ) (x : M) : (B a).hamiltonian (t, x) = 0 := by
    rw [hBH a]
    exact hZero t x
  have hRef (z : Point) (hz : z ∈ closedStrip) : D (0, C.background z, 0) = 0 := by
    change C.supportedZerothResidual B (0, C.background z, 0) = 0
    rw [C.supportedZerothResidual_reference B (fun q ↦ hFix 0 q (Or.inl rfl)), C.zerothResidual_eq]
    exact C.baseResidual_zero z hz
  have hPhys (a : ℝ) {z : Point} (hz : z ∈ openStrip) :
      D (a, C.background z, 0) = read z (stripResidual (B a) u.map z) :=
    CobordismFixedBoundarySpatialSectionData.supportedZerothResidual_eq_physical u C B a (hZeroB a) hz
  have hFrozen (z : Point) (hz : z ∈ openStrip) (ht : R ≤ |z.1|) (a : ℝ) :
      D (a, C.background z, 0) = D (0, C.background z, 0) := by
    rw [hPhys a hz, hPhys 0 hz]
    have hq := hR z (Ioo_subset_Icc_self hz) ht
    have he := (hFix a (z.2, stripMap u.map z) (Or.inr hq)).trans
      (hFix 0 (z.2, stripMap u.map z) (Or.inl rfl)).symm
    have ht' : stripTimeDerivative (B a) u.map z = stripTimeDerivative (B 0) u.map z := by
      simp only [stripTimeDerivative, hBH]
    unfold stripResidual
    rw [he, ht']
  obtain ⟨L, hL, hLval⟩ := C.S.spatialRelativeSection_parameter_at_center_uncut (Z := Jets)
    C.background C.U C.U_open 0 G D hG hD R C.background_mem hFrozen
  refine ⟨B, hBH, hBs, hFix, P, L 1, ?_, hL.hasDerivAt, ?_, ?_⟩
  · have h := C.S.spatialRelativeSection_reference (Z := Jets) C.background C.U C.U_open 0 G D hG hD R
      C.background_mem 0 C.S.zero_mem_region
    change P 0 = _ at h
    rw [h, SpatialStripTube.spatialSection_zero, CobordismFixedBoundarySpatialSectionData.sectionMap,
      SpatialStripTube.spatialSection_zero]
  · intro a
    have hjet : (((0 : StripW1p δ planes 4)).val : Point → E × E × E) =ᵐ[ν] stripJet δ (fun _ ↦ (0 : E)) := by
      exact (Lp.coeFn_zero (E × E × E) 4 ν).trans
        (Eventually.of_forall fun z ↦ by simp [stripJet]; rfl)
    have ha := C.S.spatialRelativeSection_smoothCore (Z := Jets) C.background C.U C.U_open 0 G D hG hD R
      C.background_mem hRef (fun _ ↦ (0 : E)) 0 C.S.zero_mem_region a contDiffOn_const hjet
      (fun z hz ht ↦ hFrozen z hz ht a)
    filter_upwards [ha, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz hzO
    change P a z = _ at hz
    simp only [fderivWithin_const_apply, zero_apply, map_zero, zero_add, hPhys a hzO] at hz
    exact hz.trans (congrArg (fun v : E ↦ Real.exp (δ * |z.1|) • v) (hRead z _))
  · filter_upwards [hLval 1, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz hzO
    rw [hz, fderiv_apply_one_eq_deriv]
    have heq : (fun a : ℝ ↦ D (a, C.background z, 0)) =
        fun a : ℝ ↦ read z (stripResidual (B a) u.map z) := funext (fun a ↦ hPhys a hzO)
    have hd : HasDerivAt (fun a : ℝ ↦ read z (stripResidual (B a) u.map z))
        (read z (Y (z.2, stripMap u.map z) (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z dt))) 0 := by
      simpa only [stripResidual, one_smul] using hVel z
    rw [heq, hd.deriv]
    exact congrArg (fun v : E ↦ Real.exp (δ * |z.1|) • v) (hRead z _)

end JainFirst.Pairwise
