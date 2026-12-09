module

public import JainFirst.Unconditional.ContinuationBreakingIndex.Framed
public import JainFirst.Unconditional.ContinuationBreakingIndex.NativeTube

/-!
# The original completed equation in its actual recentered physical tube

Translation of the original source by the same correction has exactly the
same derivative at its new centre.  Its physical residual is that of the
literal recentered tube, including the original weight and actual frames.
This establishes a fixed-datum realization; the full retained native atlas
also requires its parameter-family and native-zero-neighbourhood attachment.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationBreakingIndex

open JainFirst.Floer JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingNonlinear

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {X H M Amb : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × ((ℝ × ℝ) →L[ℝ] F))]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {A : FixedCoefficients incl F}
  {centre : C(ChordInterval × ChordInterval, M)}

variable (S : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)

/-- Source translation identifies the new derivative with the exact original
derivative at the correction, without an assumed chart conjugacy. -/
theorem recentered_section_fderiv (b : StripW1p δ S.planes 4) :
    fderiv ℝ (fun x ↦ S.sectionMap (b + x)) 0 = fderiv ℝ S.sectionMap b := by
  rw [fderiv_comp_add_left, add_zero]

/-- The translated section realizes the original continuation residual in
the actual recentered physical tube on its entire smooth core. -/
theorem recentered_section_physical_residual
    (b : StripW1p δ S.planes 4) (hb : b ∈ S.tube.core)
    {x : StripW1p δ S.planes 4} (hx : x ∈ (recenteredTube S.tube b hb).core) :
    (S.sectionMap (b + x) : (ℝ × ℝ) → X) =ᵐ[volume.restrict openStrip] fun z ↦
      Real.exp (δ * |z.1|) • (recenteredTube S.tube b hb).frame x z
        (continuationNativeResidual K ((recenteredTube S.tube b hb).map x) z) := by
  have hxRegion := (recenteredTube S.tube b hb).core_subset_region hx
  have hOriginal := S.physical_residual (b + x) (recenteredTube_core_add S.tube b hb hx)
  filter_upwards [hOriginal,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz hzOpen
  rw [recenteredTube_map S.tube b hb hxRegion,
    recenteredTube_frame S.tube b hb hxRegion (Ioo_subset_Icc_self hzOpen)]
  exact hz

/-- The new centre is the same recovered map and the same zero; its exact
completed derivative has full index one under the preceding slice inputs. -/
theorem recentered_section_index_one
    (hδ : 0 ≤ δ)
    (phase : StripW1p δ S.planes 4 →L[ℝ] ℝ) (hPhase : Surjective phase)
    (Q : phase.ker ≃L[ℝ] StripLp (E := X) 4)
    (hQ : ∀ v : phase.ker, (fderiv ℝ S.sectionMap 0) v.val = Q v)
    {bound : ℝ} (hBound : ‖phase.ker.subtypeL.comp Q.symm.toContinuousLinearMap‖ ≤ bound)
    (b : StripW1p δ S.planes 4) (hb : b ∈ S.tube.core)
    (hZero : S.sectionMap b = 0)
    (hSmallBall : ‖b‖ < fixedRemainderRadius A hδ)
    (hSmall : bound * (2 * fixedRemainderConstant A hδ * ‖b‖) < 1) :
    (recenteredTube S.tube b hb).map 0 = S.tube.map b ∧
      (fun x ↦ S.sectionMap (b + x)) 0 = 0 ∧
      (fderiv ℝ (fun x ↦ S.sectionMap (b + x)) 0).IsFredholm ∧
      (fderiv ℝ (fun x ↦ S.sectionMap (b + x)) 0).index = 1 := by
  refine ⟨recenteredTube_map_zero S.tube b hb, ?_, ?_⟩
  · simpa only [add_zero] using hZero
  · rw [recentered_section_fderiv]
    exact framedSection_index_one_of_small_state S hδ phase hPhase Q hQ
      hBound hSmallBall hSmall

end JainFirst.Unconditional.ContinuationBreakingIndex
