module

public import JainFirst.Native.SmoothAmbientParameterSynthesis
public import JainFirst.Analysis.SmoothHilbertParameterBall
import all JainFirst.Native.SmoothAmbientParameterSynthesis
import all TauCeti.Analysis.LocallyConvex.WeightedSynthesis

/-! The same dense ambient smooth fields can be synthesized using Hilbert parameters. -/

public noncomputable section

open Function Set TauCeti TopologicalSpace Topology
open scoped ContDiff Distributions NNReal

namespace JainFirst.Native.Slice.Block.F3

open JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] (K : Compacts (ℝ × V))

/-- The Hilbert parameter uses the same weighted series of actual ambient
test fields. The rapidly decaying diagonal changes the parameter norm
while retaining each chosen test. -/
def smoothAmbientHilbertMap : HilbertParameters →L[ℝ] SmoothFields K :=
  (weightedSynthesis (ambientWithSeminorms K) (ambientBound K)).comp hilbertParameterDiagonal

private def hilbertToAmbientParameters : HilbertParameters →L[ℝ] SmoothAmbientParameters K :=
  (toSynthesisCarrier (ambientWithSeminorms K) (ambientBound K)).comp hilbertParameterDiagonal

private theorem smoothAmbientHilbertMap_eq_quotient (a : HilbertParameters) :
    smoothAmbientHilbertMap K a = smoothAmbientParameterMap K (hilbertToAmbientParameters K a) := by
  rw [smoothAmbientHilbertMap, hilbertToAmbientParameters, smoothAmbientParameterMap,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, synthesisCarrierMap_toSynthesisCarrier]

/-- Joint smoothness in the actual Hilbert norm, of every derivative order. -/
theorem contDiff_smoothAmbientHilbertMap_eval :
    ContDiff ℝ ∞ (fun q : HilbertParameters × (ℝ × V) ↦
      smoothAmbientHilbertMap K q.1 q.2) := by
  have h := (contDiff_smoothAmbientParameter_eval K).comp
    (((hilbertToAmbientParameters K).contDiff.comp contDiff_fst).prodMk contDiff_snd)
  simpa only [Function.comp_def, ← smoothAmbientHilbertMap_eq_quotient] using h

/-- Every selected smooth field is literally the image of one Hilbert
direction, so the linear parameter image is dense. -/
theorem denseRange_smoothAmbientHilbertMap : DenseRange (smoothAmbientHilbertMap K) := by
  have hseq : DenseRange (ambientTestSequence K) := denseRange_denseSeq (SmoothFields K)
  apply hseq.mono
  rintro _ ⟨n, rfl⟩
  let a : ℝ := synthesisWeight (ambientBounds K) n
  refine ⟨lp.single 2 n ((((1 / 2 : ℝ) ^ n)⁻¹) * a), ?_⟩
  rw [smoothAmbientHilbertMap, ContinuousLinearMap.comp_apply,
    hilbertParameterDiagonal_single, weightedSynthesis_single]
  have ha : a ≠ 0 := by
    change (synthesisWeight (ambientBounds K) n : ℝ) ≠ 0
    exact_mod_cast (synthesisWeight_pos (ambientBounds K) n).ne'
  rw [show (synthesisWeight (ambientBounds K) n : ℝ) = a from rfl, div_self ha, one_smul]

end JainFirst.Native.Slice.Block.F3
