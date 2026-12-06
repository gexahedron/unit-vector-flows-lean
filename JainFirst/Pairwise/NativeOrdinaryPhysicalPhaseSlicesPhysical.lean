module

public import JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlicesAmbient
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSlicesPhysical

/-! Pull back a single physical phase through the whole original ball,
using the same reference physical inverse and the published real twist. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis
open TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "IP" => 𝓘(ℝ, Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (K : InteriorPhaseTest E)
  (C : PartialDiffeomorph (ModelWithCorners.prod IP 𝓘(ℝ, E))
    (ModelWithCorners.prod IP I) (Point × E) (Point × M) ∞)
  (a₀ : ℝ)
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

/-- The actual map of the full retained chart has the fixed physical
phase whose model is Θ_R⁻¹ of its literal state, for every regional state.
The reference inverse is not shrunk to a near-zero sub-ball. -/
theorem physicalPhase_pullback_of_twisted_plateau
    (Θ₀ Θ : E ≃ₗᵢ[ℝ] E) (hδ : 0 ≤ δ)
    (T : SpatialStripTube I (M := M) δ planes) (a : ℝ)
    (hplateau : ∀ w ∈ tsupport K.cutoff, ∀ v ∈ ball (0 : E) T.radius,
      (w - (a₀, 0), Θ₀ v) ∈ C.source ∧
      C (w - (a₀, 0), Θ₀ v) =
        (w - (a₀, 0), T.tube (w - (a, 0), Θ v)))
    (x : StripW1p δ planes 4) (hx : x ∈ T.region) :
    shiftedPhysicalMap a (T.map x) ∈ physicalPhaseDomain K C a₀ ∧
    physicalPhase K C a₀ Θ₀.symm.toContinuousLinearEquiv
      (shiftedPhysicalMap a (T.map x)) =
      literalPhaseFunctional K hδ a Θ x := by
  let m := shiftedPhysicalMap a (T.map x)
  let model (w : Point) := Θ.symm (T.fullBoundedValue x (w - (a, 0)))
  have heval (w : Point) (hw : w ∈ tsupport K.cutoff) :
      (w - (a₀, 0), m w) ∈ C.target ∧
      Θ₀.symm (C.symm (w - (a₀, 0), m w)).2 = model w := by
    have hw' : w - (a, 0) ∈ Floer.closedStrip := by
      change (w - (a, 0)).2 ∈ Icc (0 : ℝ) 1
      rw [Prod.snd_sub, sub_zero]
      exact Ioo_subset_Icc_self (K.interior hw)
    have hball : model w ∈ ball (0 : E) T.radius := by
      rw [mem_ball, dist_zero_right, show ‖model w‖ =
        ‖T.fullBoundedValue x (w - (a, 0))‖ from Θ.symm.norm_map _]
      rw [← dist_zero_right, ← mem_ball]
      rw [T.fullBoundedValue_apply]
      exact T.value_ball hx _
    have hm : m w = T.tube (w - (a, 0), Θ (model w)) := by
      rw [show Θ (model w) = T.fullBoundedValue x (w - (a, 0)) from
        Θ.apply_symm_apply _]
      exact T.stripMap_eq_tube_fullBoundedValue hx hw'
    obtain ⟨hsrc,hforward⟩ := hplateau w hw (model w) hball
    have hpt : C (w - (a₀, 0), Θ₀ (model w)) = (w - (a₀, 0), m w) :=
      hforward.trans (congrArg (fun y ↦ (w - (a₀, 0), y)) hm.symm)
    refine ⟨hpt ▸ C.map_source hsrc, ?_⟩
    have hinv : C.symm (w - (a₀, 0), m w) = (w - (a₀, 0), Θ₀ (model w)) :=
      (congrArg (fun y : Point × M ↦ C.symm y) hpt).symm.trans (C.left_inv hsrc)
    rw [hinv, Θ₀.symm_apply_apply]
  refine ⟨fun w hw ↦ (heval w hw).1, ?_⟩
  change physicalPhase K C a₀ Θ₀.symm.toContinuousLinearEquiv m =
    K.ambientFunctional δ hδ a Θ.symm.toContinuousLinearEquiv x.val
  rw [K.ambientFunctional_apply_tube hδ T x a Θ.symm.toContinuousLinearEquiv]
  let g : Point → ℝ := fun w ↦ K.cutoff w * K.covector (model w)
  have hshift : (∫ z, K.cutoff (z + (a, 0)) *
      K.covector (Θ.symm (T.fullBoundedValue x z)) ∂ν) = ∫ w, g w ∂ν := by
    have hmshift : MeasurableEmbedding (fun z : Point ↦ z + (a, 0)) :=
      (Homeomorph.addRight ((a, 0) : Point)).measurableEmbedding
    simpa only [g, model, add_sub_cancel_right] using
      (measurePreserving_nativeStripShift a).integral_comp hmshift g
  change physicalPhase K C a₀ Θ₀.symm.toContinuousLinearEquiv m =
    (∫ z, K.cutoff (z + (a, 0)) * K.covector (Θ.symm (T.fullBoundedValue x z)) ∂ν)
  rw [hshift]
  have hoff (w : Point) (hw : w ∉ tsupport K.cutoff) : g w = 0 := by
    simp [g, image_eq_zero_of_notMem_tsupport hw]
  refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero hoff)
  apply setIntegral_congr_fun (isClosed_tsupport K.cutoff).measurableSet
  intro w hw
  change K.cutoff w * K.covector (Θ₀.symm
    (C.symm (w - (a₀, 0), m w)).2) = g w
  rw [(heval w hw).2]

end JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

/-- info: 'JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.physicalPhase_pullback_of_twisted_plateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.physicalPhase_pullback_of_twisted_plateau
