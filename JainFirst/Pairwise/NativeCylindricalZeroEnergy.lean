module

public import JainFirst.Pairwise.NativeCylindricalZeroGeometry
public import JainFirst.Pairwise.NativeCylindricalZeroEnergyReference
public import JainFirst.Floer.ConfinedMapEnergy
public import JainFirst.NativePairedCompletedZeroEnergyReadout
import all JainFirst.Pairwise.CobordismFixedBoundarySpatialBackground
import all JainFirst.Pairwise.CobordismFixedBoundaryRetraction
import all JainFirst.Floer.StripCore
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Original finite energy of locally recovered cylindrical zeros

The centre and the state are read by one retained finite ambient formula.
Subtracting its value at the centre turns the bounded background velocity
into a coefficient multiplying the L² displacement. Thus the literal map
has an L² longitudinal derivative. The confined pre-Strip density theorem
then constructs finite original energy on the noncompact target.

The smoothness and equation arguments are supplied by the actual weak-zero
regularity theorem. No native-strip representative of the unknown zero,
energy bound, alternate weight or replacement section is assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeCylindricalZero

open Floer Floer.V4 NativeInterface.V2 JainFirst.NativePairedCompletedZero
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance zeroEnergyExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "ν" => (volume.restrict openStrip : Measure Point)

variable {E W H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}
  (u : Strip A input output) (F : CobordismFixedBoundaryAmbientFrame i u.map)
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  (C : CobordismFixedBoundarySpatialSectionData A T δ planes)

local notation "Features" => CobordismFixedBoundaryFeatures E W
local notation "Jets" => CobordismFixedBoundarySpatialJets E W
local notation "χ" => cobordismFixedBoundary_physicalFeatures i u.map F.matrix

local instance zeroEnergyFeaturesAddGroup : NormedAddCommGroup Features := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance zeroEnergyFeaturesSpace : NormedSpace ℝ Features := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance zeroEnergyJetsAddGroup : NormedAddCommGroup Jets := by
  unfold CobordismFixedBoundarySpatialJets
  infer_instance
local instance zeroEnergyJetsSpace : NormedSpace ℝ Jets := by
  unfold CobordismFixedBoundarySpatialJets
  infer_instance

include u F C in
private theorem feature_velocity_bound (w : Point) (hw : w ∈ openStrip) :
    ‖fderiv ℝ χ w (1, 0)‖ ≤ ‖C.background‖ := by
  have h := congrArg (fun a : Jets ↦ a.2) (C.background_exact w (Ioo_subset_Icc_self hw))
  change (C.background w).2 = fderivWithin ℝ χ closedStrip w at h
  rw [fderivWithin_of_mem_nhds (stripClosed_mem_nhds hw)] at h
  rw [← h]
  have he : ‖(C.background w).2 (1, 0)‖ ≤ ‖(C.background w).2‖ := by
    simpa [Prod.norm_def] using ((C.background w).2).le_opNorm ((1, 0) : Point)
  exact he.trans ((norm_snd_le (C.background w)).trans (C.background.norm_coe_le_norm w))

include u F in
private theorem centre_readback :
    EqOn (i ∘ stripMap u.map) (fun w ↦ T.smoothReadout (χ w, (0 : E))) closedStrip := by
  intro w _
  change i (u.map (stripParameter w.1, chordParameter w.2)) =
    T.smoothReadout
      (cobordismFixedBoundaryFeature i u.map F.matrix (stripParameter w.1, chordParameter w.2),
        (0 : E))
  simpa only [T.center_eq] using
    T.exact_readout (stripParameter w.1, chordParameter w.2) 0 (mem_ball_self T.radius_pos)

/-- The literal recovered map has square-integrable ambient longitudinal
velocity at the same positive weight and in the retained local region. -/
theorem map_longitudinal_memLp
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0) (hδ : 0 < δ)
    (orbit : StripW1p δ planes 4)
    (hRaw : (orbit.val : Point → E × E × E) =ᵐ[ν]
      stripJet δ (fun z ↦ (F.frame (stripParameter z.1, chordParameter z.2)).symm
        (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z (1, 0))))
    (b : StripW1p δ planes 4) (hb : b ∈ region C)
    (hξ : ContDiffOn ℝ ∞ (C.S.fullBoundedValue b : Point → E) closedStrip) :
    MemLp (fun w ↦ fderiv ℝ (i ∘ stripMap (C.S.map b)) w (1, 0)) 2 ν := by
  let Λ := T.smoothReadout
  let ξ : Point → E := C.S.fullBoundedValue b
  let K := range (cobordismFixedBoundaryFeature i u.map F.matrix)
  have ho : IsOpen (openStrip : Set Point) := isOpen_Ioo.preimage continuous_snd
  have hχ := contDiffOn_cobordismFixedBoundary_physicalFeatures i u.map F u.smooth
  have hK : IsCompact K :=
    isCompact_range (cobordismFixedBoundaryFeature i u.map F.matrix).continuous
  have hχK : MapsTo χ openStrip K := fun w _ ↦
    ⟨(stripParameter w.1, chordParameter w.2), rfl⟩
  have hL2 := completed_value_and_velocity_memLp_two C.S hδ b hξ
  have hcentre := ambient_longitudinal_memLp_of_translationJet u F hδ orbit hRaw
  have hcentreL2 : MemLp (fun w ↦ fderiv ℝ (fun z ↦ Λ (χ z, (0 : E))) w (1, 0)) 2 ν := by
    apply MemLp.ae_eq ?_ hcentre
    filter_upwards [ae_restrict_mem ho.measurableSet] with w hw
    have he : (i ∘ stripMap u.map) =ᶠ[𝓝 w] (fun z ↦ Λ (χ z, (0 : E))) := by
      filter_upwards [stripClosed_mem_nhds hw] with z hz
      exact centre_readback u F hz
    exact DFunLike.congr_fun he.fderiv_eq (1, 0)
  have hreadL2 := memLp_reference_subtracted_velocity_two Λ T.readout_smooth χ ξ ho
    ((hχ.of_le (by simp)).mono (fun _ hw ↦ Ioo_subset_Icc_self hw))
    ((hξ.of_le (by simp)).mono (fun _ hw ↦ Ioo_subset_Icc_self hw))
    hK hχK (norm_nonneg (C.S.fullBoundedValue b)) (norm_nonneg C.background)
    (fun w _ ↦ (C.S.fullBoundedValue b).norm_coe_le_norm w)
    (feature_velocity_bound u F C) hcentreL2 hL2.1 hL2.2
  apply MemLp.ae_eq ?_ hreadL2
  filter_upwards [ae_restrict_mem ho.measurableSet] with w hw
  have he : (i ∘ stripMap (C.S.map b)) =ᶠ[𝓝 w] (fun z ↦ Λ (χ z, ξ z)) := by
    filter_upwards [stripClosed_mem_nhds hw] with z hz
    exact (physicalReadout u F C hZero b hb).readback hz
  exact (DFunLike.congr_fun he.fderiv_eq (1, 0)).symm

/-- Finite original energy follows from the actual smooth weak-zero
recovery; this theorem does not take a native representative as input. -/
theorem finiteEnergy_of_regular
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0) (hδ : 0 < δ)
    (orbit : StripW1p δ planes 4)
    (hRaw : (orbit.val : Point → E × E × E) =ᵐ[ν]
      stripJet δ (fun z ↦ (F.frame (stripParameter z.1, chordParameter z.2)).symm
        (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z (1, 0))))
    (b : StripW1p δ planes 4) (hb : b ∈ region C)
    (hξ : ContDiffOn ℝ ∞ (C.S.fullBoundedValue b : Point → E) closedStrip)
    (hMap : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (C.S.map b)) closedStrip)
    (hEq : ∀ z ∈ openStrip,
      mfderiv 𝓘(ℝ, Point) I (stripMap (C.S.map b)) z (1, 0) +
        A.complexStructure.tangentEndomorphism (z.2, stripMap (C.S.map b) z)
          (stripTimeDerivative A (C.S.map b) z) = 0) :
    IntegrableOn (stripDensity A (C.S.map b)) openStrip :=
  Floer.ConfinedMapEnergy.stripFiniteEnergy_of_longitudinal_memLp A i C.normalize
    C.O_open C.normalize_smooth C.ambientInclusion C.normalize_left (C.S.map b) hMap hEq
    (map_longitudinal_memLp u F C hZero hδ orbit hRaw b hb hξ)

end JainFirst.Pairwise.NativeCylindricalZero
