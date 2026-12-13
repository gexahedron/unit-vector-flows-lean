module
public import JainFirst.Unconditional.FixedContinuationInverse.Frame

/-! Transport the orbit velocity to the fixed reference tube via the actual isometry of every later tube. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.NativeSelectedContinuationRegularity

open JainFirst.Pairwise.NativeRelativeContinuation
open JainFirst.Unconditional.CompactCompositionError
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E Amb F X H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}

local instance fixTransferFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance fixTransferJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance fixTransferJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))


variable {P Q : Bool → ℝ → Submodule ℝ E}
  {S : SpatialStripTube I (M := M) δ P}
  {U : SpatialStripTube I (M := M) δ Q}
  {x : StripW1p δ P 4} {y : StripW1p δ Q 4}


open JainFirst.Native.StripAnalysis
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Symbol" => Lp ((E × E × E) →L[ℝ] E) ∞ ν
local notation "Endo" => (E →L[ℝ] E)
local notation "Δ" R:max i:max => ((![R,0,-R] : Fin 3 → ℝ) i)
variable {K D : ContinuationData form} {lo hi lower upper : ChordInterval → Set M}
  {l h lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output i₀ o₀ : C(ChordInterval, M)} {v : ContinuationStrip K lo hi i₀ o₀}





open JainFirst.Unconditional.ContinuationPhysicalPhase

namespace StripLocation

variable {P₀ : StripData form} {L₀ L₁ : Set M} {x₀ y₀ : HamiltonianChord P₀ L₀ L₁}
  {u : Strip P₀ x₀ y₀} {A : FixedCoefficients incl F} {Y₀ Y : C(ChordInterval × ChordInterval,M)}
  (C : StripLocation incl X δ u.toContinuation l h)
  (U₀ : FramedSectionAt D δ lower upper lowerBrane upperBrane input output A Y₀)
  (U : FramedSectionAt D δ lower upper lowerBrane upperBrane input output A Y)
  {a₀ : ℝ} (p : OriginalReferencePhase u U₀.tube a₀)

def referenceVector (a : ℝ) (ξ : Point → E) (q : Point) : E :=
  C.insert U₀ a (q+(-a,0)) (ξ q)

theorem reference_smooth (a : ℝ) {ξ : Point → E} (hξ : ContDiffOn ℝ ∞ ξ Floer.openStrip) :
    ContDiffOn ℝ ∞ (C.referenceVector U₀ a ξ) Floer.openStrip := by
  obtain ⟨_,_,h⟩ := C.uniform_frames A
  exact ((h U₀ a (-a)).1.mono fun _ hz ↦ Ioo_subset_Icc_self hz).clm_apply hξ

theorem reference_agrees (q : Point) (hq : q ∈ componentPhaseWindow p.width) :
    stripMap u.toContinuation.map (q-(a₀,0)+(a₀,0)) = stripMap Y₀ (q-(a₀,0)) := by
  rw [sub_add_cancel,← U₀.centre_map]
  exact (p.centre q hq).symm

theorem reference_normalized (ξ : Point → E)
    (hv : ∀ q ∈ Floer.openStrip, ξ q = C.tube.frame C.state q
      (mfderiv 𝓘(ℝ,Point) I (stripMap u.map) q (1,0))) :
    (∫ q, p.test.cutoff q * p.test.covector (C.referenceVector U₀ a₀ ξ q)) = 1 := by
  refine Eq.trans ?_ p.normalized
  apply integral_congr_ae
  filter_upwards with q
  by_cases h : q ∈ tsupport p.test.cutoff
  · have hq := p.test_support h
    have hc : q - (a₀,0) ∈ Floer.closedStrip := by
      change q.2 - (0:ℝ) ∈ Icc (0:ℝ) 1
      rw [sub_zero]
      exact Ioo_subset_Icc_self hq.2
    have he : q + (-a₀,0) = q - (a₀,0) := by ext <;> simp [sub_eq_add_neg]
    unfold referenceVector
    rw [he,(C.frame_pair U₀ a₀ hc (reference_agrees U₀ p q hq)).1,
      ContinuousLinearMap.comp_apply,sub_add_cancel,hv q hq.2]
    exact congrArg (fun x : E ↦ p.test.cutoff q *
      p.test.covector (U₀.tube.frame 0 (q-(a₀,0)) x))
      ((C.tube.frame C.state q).symm_apply_apply
        (mfderiv 𝓘(ℝ,Point) I (stripMap u.map) q (1,0)))
  · rw [image_eq_zero_of_notMem_tsupport h,zero_mul,zero_mul]

theorem reference_insert (ξ : Point → E) (a : ℝ) (e : E ≃ₗᵢ[ℝ] E)
    (ht : ∀ q ∈ componentPhaseWindow p.width, ∀ b ∈ ball (0 : E) U.tube.radius,
      U₀.tube.tube (q-(a₀,0),e b) = U.tube.tube (q-(a,0),b))
    (z : Point) (hz : z+(a,0) ∈ tsupport p.test.cutoff) :
    e (C.insert U a z (ξ (z+(a,0)))) = C.referenceVector U₀ a₀ ξ (z+(a,0)) := by
  let q := z+(a,0)
  have hq : q ∈ componentPhaseWindow p.width := p.test_support hz
  have hw : q-(a₀,0) ∈ Floer.openStrip := by
    change q.2 - (0:ℝ) ∈ Ioo (0:ℝ) 1
    rw [sub_zero]
    exact hq.2
  have hc : z ∈ Floer.openStrip := by
    have : (z+(a,0)).2 ∈ Ioo (0:ℝ) 1 := hq.2
    rwa [Prod.snd_add,add_zero] at this
  have hq' := ht q hq
  rw [show q-(a,0) = z from add_sub_cancel_right _ _] at hq'
  obtain ⟨hh,hf⟩ := fixed_fibre_alignment U.tube U₀.tube e.toContinuousLinearEquiv hc hw hq'
  have hv : stripMap u.toContinuation.map (z+(a,0)) = stripMap Y z := by
    rw [← U.centre_map,hh,p.centre q hq]
    rfl
  have he : q + (-a₀,0) = q - (a₀,0) := by ext <;> simp [sub_eq_add_neg]
  change _ = C.insert U₀ a₀ (q+(-a₀,0)) (ξ q)
  rw [he,(C.frame_pair U₀ a₀ (Ioo_subset_Icc_self hw) (reference_agrees U₀ p q hq)).1,
    (C.frame_pair U a (Ioo_subset_Icc_self hc) hv).1,sub_add_cancel,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  exact hf _

end StripLocation

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
