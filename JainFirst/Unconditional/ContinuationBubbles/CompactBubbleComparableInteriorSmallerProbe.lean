module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableInteriorProbe

/-! The actual real charged probe of the selected compact neck and
its unshifted complex disk carry exactly the same original energy. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StripCompactness StableExtraction Extraction.SmallEnergy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

local notation "L" => Complex.equivRealProdCLM

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

/-- Express the smaller ball charge in the exact original native
complex coordinate, with the selected physical shift carried once.
Real edge sets remain null; no density is moved to a proxy map. -/
theorem integral_original_complex_smaller_neck_probe
    (u : ContinuationStrip D lower upper input output)
    (s : ℝ) (c y : ℂ) (d ρ : ℝ)
    (hStrip : originalNeckProbeFootprint L s (ball (planeRescale c d y) ρ) ⊆ closedStrip) :
    (∫ q in originalNeckProbeFootprint L s (ball (planeRescale c d y) ρ),
      continuationDensity D u.map q) =
      ∫ z in ball (planeRescale ((s : ℂ)+c) d y) ρ, continuationBubbleComplexDensity u z := by
  let A := ball (planeRescale c d y) ρ
  let B := ball (planeRescale ((s : ℂ)+c) d y) ρ
  let U := originalNeckProbeFootprint L s A
  have hz : planeRescale ((s : ℂ)+c) d y = planeRescale c d y + (s : ℂ) := by
    dsimp [planeRescale]
    abel
  have hEq : U = L '' B := by
    ext q
    constructor
    · rintro ⟨z,hzA,rfl⟩
      refine ⟨z+(s : ℂ),?_,?_⟩
      · change dist z (planeRescale c d y) < ρ at hzA
        simpa only [B,hz,mem_ball,dist_add_right] using hzA
      · rw [map_add]
        rfl
    · rintro ⟨z,hzB,rfl⟩
      refine ⟨z-(s : ℂ),?_,?_⟩
      · change dist (z - (s : ℂ)) (planeRescale c d y) < ρ
        rw [← dist_add_right _ _ (s : ℂ),sub_add_cancel,← hz]
        exact hzB
      · have hL : L (z-(s : ℂ))+(s,0) = L z := by
          rw [map_sub,show L (s : ℂ) = (s,0) from rfl,sub_add_cancel]
        exact hL
  have hPre : L ⁻¹' U = B := by rw [hEq,preimage_image_eq _ Complex.equivRealProdCLM.injective]
  have hNull : U ∩ openStrip =ᵐ[volume] U :=
    (closedStrip_ae_le_openStrip hStrip).mono fun _ hz ↦ and_iff_left_of_imp hz
  have h := continuationBubbleComplexDensity_integral u U
  rw [hPre,setIntegral_congr_set hNull] at h
  exact h.symm

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.integral_original_complex_smaller_neck_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.integral_original_complex_smaller_neck_probe
