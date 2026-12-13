module
public import JainFirst.Unconditional.CompactEndInverse.Control
public import JainFirst.Unconditional.CompactCompositionInverse.Defect
public import JainFirst.Unconditional.CompactEndFrames.Selected
public import JainFirst.Unconditional.CompactEndPhase.Component
public import JainFirst.Unconditional.MovingEndInverse.NeckControl
public import JainFirst.Unconditional.MovingEndInverse.Stable
public import JainFirst.Unconditional.CompactEndInverse.Centre

public import JainFirst.Unconditional.CompactCompositionInverse.Reader
public import JainFirst.Unconditional.CompactCompositionInverse.Control
public import JainFirst.Unconditional.CompactCompositionInverse.Chosen

import all JainFirst.Native.BlockF2ClosedCore

/-! The whole translated middle patch lies in the true Hamiltonian tail of the fixed compact datum. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactEndInverse
open JainFirst.Unconditional.CompactCompositionInverse
  JainFirst.Unconditional.CompactEndResidual

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  (exists_continuationBoundedLength_firstJetBound)
open JainFirst.Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance compactEndDefectFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters


open JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.CompactCompositionError
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients

variable {E : Type} [Fintype E]
local notation "D" => Dart E
local notation "Param" => ℝ × HilbertParameters
local notation "Times" => Set.prod (Icc (-6 : ℝ) 6) (Icc (0 : ℝ) 1)

local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Base" => CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)
local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3))
local notation "Jet" => ((ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3)) × (Point →L[ℝ] (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
    (D → Vec3))))

local instance compactEndDefectDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactEndDefectDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactEndDefectJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet


open JainFirst.Unconditional.ContinuationBreakingPreglue
local notation "J" => cobordismFixedBoundary_sphereProductInclusion (Dart E)
local notation "S₀" => Floer.closedStrip
local notation "Target" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)


open JainFirst.Unconditional.CompactCompositionFrames
open JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.BreakingNeck
open JainFirst.Unconditional.ContinuationEndJets

variable {R : RoundTrip E} {m : NondegenerateEnd R.base R.lower R.upper} {e : Breaking R}
  {δ : ℝ} (W : JainFirst.Unconditional.CompactEndFrames.Family m e δ)

local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "hND" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))
local notation "Ω" T:max => domain (sideOf e) T
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Triple" => (Fibre × Fibre × Fibre)
local notation "Symbol" => Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞ ν

open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField stripWeightLogDerivative)


open JainFirst.Pairwise.NativeRelativeContinuationSection

theorem far_exact (e : Breaking R) {s : ℝ} (hs : |e.length| + 2 < |s|) (t : ℝ) :
    (∀ y, (R.datum e.length).complexStructure.tangentEndomorphism ((s,t),y) =
      R.base.complexStructure.tangentEndomorphism (t,y)) ∧
    ∀ y, (R.datum e.length).hamiltonian ((s,t),y) = R.base.hamiltonian (t,y) := by
  have he := compact_exact_common_tails R.forward R.reverse R.bf R.br
    (R := |e.length|+2) (T := e.length) (by linarith [le_abs_self e.length]) R.c
  have h : s ∈ sourceTails (|e.length|+2) := by
    rcases lt_abs.mp hs with h|h
    · exact Or.inr h.le
    · exact Or.inl (show s ≤ -(|e.length|+2) by linarith)
  exact ⟨he.complexStructure s h t,he.hamiltonian s h t⟩

theorem neck_defect
    (N : Symbol) (hn : ∀ᵐ z ∂ν, ∀ j : Triple,
      N z j = j.2.1 + (chartAt m e).field hND (z.2,0) j.2.2) :
    ∀ ε > (0 : ℝ), ∀ᶠ T in atTop, ∀ᵐ z ∂ν, z ∈ (Ω T) →
      let B := (chartAt m e).fromModel hND (memberAt W T).tube
      ‖(stripSmoothWeightSpliceSymbol (memberAt W T).stateSymbol δ z).comp
        (stripFibreJetField B z) - (B z).comp (stripSmoothWeightSpliceSymbol N δ z)‖ ≤ ε := by
  obtain ⟨L,hL,hc⟩ := control_on_neck W
  obtain ⟨C,hC,hf⟩ := (chartAt m e).field_control hND
  let K := max L C
  have hl : L ≤ K := le_max_left _ _
  have hj : C ≤ K := le_max_right _ _
  have hk : 0 ≤ K := hL.trans hl
  let A := K * (1 + K) + K * K * (1 + K) + K
  intro ε hε
  let η := ε/(A+1)
  have hA : 0 ≤ A := by unfold A; positivity
  have hη : 0 < η := by unfold η; positivity
  have hε' : A * η ≤ ε := by
    refine le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le) ?_
    unfold η
    rw [mul_div_cancel₀ _ (by positivity)]
  obtain ⟨r,hr,hf⟩ := hf η hη
  filter_upwards [hc,small_on_neck W (min η r) (lt_min hη hr),far (r := |e.length|+2) (sideOf e)] with T hb hs hfar
  let S := memberAt W T
  filter_upwards [stripSmoothWeightSpliceSymbol_ae S.stateSymbol δ,
    stripSmoothWeightSpliceSymbol_ae N δ,hn,S.physicalSymbol,Floer.openStrip_ae]
    with z hu hm hn' hp hz
  intro hz'
  have hu' (j : Triple) : stripSmoothWeightSpliceSymbol S.stateSymbol δ z j =
      j.2.1 + S.tube.continuationPrincipalInFrame (R.datum e.length) z 0 j.2.2 +
      fderiv ℝ (S.tube.continuationZerothResidualInFrame (R.datum e.length) z) 0 j.1 -
      stripWeightLogDerivative δ z.1 • j.1 := by rw [hu,hp]
  have hm' (j : Triple) : stripSmoothWeightSpliceSymbol N δ z j =
      j.2.1 + (chartAt m e).field hND (z.2,0) j.2.2 - stripWeightLogDerivative δ z.1 • j.1 := by
    rw [hm,hn']
  have hi : |e.length|+2 < |z.1| := by
    simpa only [sub_add_cancel] using hfar (z-(breakingCenter (sideOf e) T,0)) (Or.inr hz')
  have hx : ∀ᶠ w in 𝓝 z, chordFlow R.base w.2 0 (S.tube.tube (w,0)) ∈
      (chartAt m e).chart.source := by
    filter_upwards [(domain_open _ T).mem_nhds hz',stripClosed_mem_nhds hz]
      with w hw hw'
    exact (hs w ⟨hw,hw'⟩).1
  have H := (hs z ⟨hz',Ioo_subset_Icc_self hz⟩).2
  have HF := hf z.2 (Ioo_subset_Icc_self hz) _ (H.1.trans (min_le_right _ _))
  have HB := (hb.2.2 z ⟨hz',hz⟩).2.2
  obtain ⟨hJ,hH⟩ := far_exact e hi z.2
  refine ((chartAt m e).pointwise hND S.tube hz (R.datum e.length) (R.datum e.length)
    hJ hJ hH _ _ hu' hm' hx hk hη.le
    (HB.1.trans hl) (HB.2.2.trans hl) ((H.2 hz).trans (min_le_left _ _))
    ⟨HF.1,HF.2.1.trans hj,HF.2.2.1.trans hj,HF.2.2.2⟩ (by rw [sub_self,norm_zero]; exact hη.le)).trans hε'

end JainFirst.Unconditional.CompactEndInverse
