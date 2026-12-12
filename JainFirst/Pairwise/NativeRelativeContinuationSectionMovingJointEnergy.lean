module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactEnergy
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointTails
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsAnchoredLongitudinal
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2TraceBound

/-!
# Energy after a change of neck

The longitudinal derivatives coincide outside a bounded interval. On
the middle rectangle use smoothness up to the boundary. The original
translated structure has a finite cutoff at each real neck.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  NativeRelativeContinuationSection NativeSelectedContinuationSection
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Point" => ℝ × ℝ
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "ds" => ((1,0) : Point)
local notation "Λ" => HilbertParameters

/-- Smooth compact changes of a full ambient strip preserve longitudinal
square integrability. -/
theorem memLp_longitudinal_of_equal_tails
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : Point → V} (hf : ContDiffOn ℝ ∞ f Floer.closedStrip)
    (hg : ContDiffOn ℝ ∞ g Floer.closedStrip) (R : ℝ)
    (ht : ∀ z : Point, R ≤ |z.1| → g z = f z)
    (h : MemLp (fun z ↦ fderiv ℝ f z ds) 2 ν) :
    MemLp (fun z ↦ fderiv ℝ g z ds) 2 ν := by
  let d := fun z ↦ fderivWithin ℝ g Floer.closedStrip z ds -
    fderivWithin ℝ f Floer.closedStrip z ds
  have hc : ContinuousOn d Floer.closedStrip :=
    ((hg.continuousOn_fderivWithin uniqueDiffOn_closedStrip (by simp)).clm_apply
      continuousOn_const).sub
      ((hf.continuousOn_fderivWithin uniqueDiffOn_closedStrip (by simp)).clm_apply
        continuousOn_const)
  have hd : MemLp d 2 ν := by
    apply memLp_strip_of_exp_decay hc (a := 1) (C := 0) (R := R + 1) one_pos ?_ 2
    intro z hz hfar
    have ho : IsOpen {w : Point | R < |w.1|} := isOpen_lt continuous_const continuous_fst.abs
    have he : g =ᶠ[𝓝[Floer.closedStrip] z] f := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds
        (show R < |z.1| from (lt_add_one R).trans_le hfar))] with w hw
      exact ht w (show R < |w.1| from hw).le
    dsimp only [d]
    rw [he.fderivWithin_eq_of_mem hz,sub_self,norm_zero,zero_mul]
  apply MemLp.ae_eq ?_ (hd.add h)
  filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
  change d z + fderiv ℝ f z ds = _
  dsimp only [d]
  rw [fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz),
    fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz),sub_add_cancel]

section Moving

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {O K : Set M}
  (Kplus Kminus : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A) A A O K)
  (bplus bminus : Λ)

/-- The cutoff used to bound the actual energy density at a finite neck. -/
theorem moving_structure_at_boundedLength
    (T : ℝ) (c : Λ × Λ) (z : Point) (x : M) :
    (translatedData Kplus Kminus bplus bminus T c).complexStructure.tangentEndomorphism
      ((continuationBoundedLength (|T| + 2) z.1, z.2), x) =
    (translatedData Kplus Kminus bplus bminus T c).complexStructure.tangentEndomorphism
      (z, x) := by
  have hTail := moving_exact_common_tails Kplus Kminus bplus bminus
    (R := |T| + 2) (T := T) (by linarith) c
  rcases lt_or_ge z.1 (-(|T| + 2)) with hL | hL
  · have hWL := continuationBoundedLength_le_left (R := |T| + 2)
      (by positivity) hL.le
    exact (hTail.complexStructure _ (Or.inl hWL) z.2 x).trans
      ((hTail.complexStructure z.1 (Or.inl hL.le) z.2 x).symm)
  · rcases le_or_gt z.1 (|T| + 2) with hMiddle | hRight
    · have hw : (continuationBoundedLength (|T| + 2) z.1, z.2) = z :=
        Prod.ext (continuationBoundedLength_eq_of_mem ⟨hL, hMiddle⟩) rfl
      rw [hw]
    · have hWR := le_continuationBoundedLength_right (R := |T| + 2)
        (by positivity) hRight.le
      exact (hTail.complexStructure _ (Or.inr hWR) z.2 x).trans
        ((hTail.complexStructure z.1 (Or.inr hRight.le) z.2 x).symm)

end Moving

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
