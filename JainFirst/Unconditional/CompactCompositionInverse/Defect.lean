module

public import JainFirst.Unconditional.CompactCompositionInverse.Pointwise
public import JainFirst.Unconditional.CompactCompositionInverse.CommonBound

import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative

/-! The weighted operator defect tends uniformly to zero on the growing central patch of every selected compact round trip. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactCompositionInverse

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

local instance compactLimitFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local notation "Feature" => ((ℝ × ℝ) × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3))
local notation "Jet" => (((ℝ × ℝ) × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3)) × (Point →L[ℝ] ((ℝ × ℝ) × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
    (D → Vec3))))

local instance compactLimitDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactLimitDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactLimitJetProper : ProperSpace Jet := by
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

variable {R : RoundTrip E} {p : R.Matched} {δ : ℝ} (W : Family p δ)

local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "hND" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))
local notation "Ω" T:max => spatialSpliceFramePatch T 1

local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Triple" => (Fibre × Fibre × Fibre)
local notation "Symbol" => Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞ ν

open JainFirst.Native.Slice.Block (stripWeightLogDerivative stripFibreJetField stripClosed_mem_nhds)

theorem middle_defect
    (N : Symbol) (hn : ∀ᵐ z ∂ν, ∀ j : Triple,
      N z j = j.2.1 + (atChord p).field hND (z.2,0) j.2.2) :
    ∀ ε > (0 : ℝ), ∀ᶠ T in atTop, ∀ᵐ z ∂ν, z ∈ (Ω T) →
      let B := (atChord p).fromModel hND (restored W T).tube
      ‖(stripSmoothWeightSpliceSymbol (restored W T).stateSymbol δ z).comp
        (stripFibreJetField B z) - (B z).comp (stripSmoothWeightSpliceSymbol N δ z)‖ ≤ ε := by
  obtain ⟨L,hL,hc⟩ := control_middle W
  obtain ⟨C,hC,hf⟩ := (atChord p).field_control hND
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
  filter_upwards [hc,centre_small W (min η r) (lt_min hη hr),variation_limit W η hη,
    eventually_ge_atTop (4 : ℝ)] with T hb hs hv ht
  let S := restored W T
  have hT : T ≤ neck W T := le_max_right _ _
  have he := selectedCompactRoundTrip_middle R.forward R.reverse R.bf R.br
    (by linarith : 1 ≤ neck W T)
  filter_upwards [stripSmoothWeightSpliceSymbol_ae S.stateSymbol δ,
    stripSmoothWeightSpliceSymbol_ae N δ,hn,S.physicalSymbol,Floer.openStrip_ae]
    with z hu hm hn' hp hz
  intro hz'
  have hu' (j : Triple) : stripSmoothWeightSpliceSymbol S.stateSymbol δ z j =
      j.2.1 + S.tube.continuationPrincipalInFrame (R.datum (neck W T)) z 0 j.2.2 +
      fderiv ℝ (S.tube.continuationZerothResidualInFrame (R.datum (neck W T)) z) 0 j.1 -
      stripWeightLogDerivative δ z.1 • j.1 := by rw [hu,hp]
  have hm' (j : Triple) : stripSmoothWeightSpliceSymbol N δ z j =
      j.2.1 + (atChord p).field hND (z.2,0) j.2.2 - stripWeightLogDerivative δ z.1 • j.1 := by
    rw [hm,hn']
  have hi : z.1 ∈ Icc (1-neck W T) (neck W T) := by
    have hh := abs_lt.mp (show |z.1| < 7*T/16 from hz')
    constructor <;> linarith
  have hx : ∀ᶠ w in 𝓝 z, chordFlow R.middle w.2 0 (S.tube.tube (w,0)) ∈
      (atChord p).chart.source := by
    filter_upwards [(isOpen_spatialSpliceFramePatch T 1).mem_nhds hz',stripClosed_mem_nhds hz]
      with w hw hw'
    exact (hs w ⟨hw,hw'⟩).1
  have H := (hs z ⟨hz',Ioo_subset_Icc_self hz⟩).2
  have HF := hf z.2 (Ioo_subset_Icc_self hz) _ (H.1.trans (min_le_right _ _))
  have HB := (hb.2.2 z ⟨hz',hz⟩).2.2
  have hJ := he.complexStructure z.1 hi z.2
  refine ((atChord p).pointwise hND S.tube hz (R.datum (neck W T)) (baseline R (neck W T))
    ?_ hJ (he.hamiltonian z.1 hi z.2) _ _ hu' hm' hx hk hη.le
    (HB.1.trans hl) (HB.2.2.trans hl) ((H.2 hz).trans (min_le_left _ _))
    ⟨HF.1,HF.2.1.trans hj,HF.2.2.1.trans hj,HF.2.2.2⟩ (hv z hz)).trans hε'
  unfold RoundTrip.datum selectedCompactRelativeData
  rw [relativeData_complexStructure]
  exact hJ

end JainFirst.Unconditional.CompactCompositionInverse
