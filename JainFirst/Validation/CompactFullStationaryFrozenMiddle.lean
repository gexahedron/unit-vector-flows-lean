module

public import JainFirst.Validation.CompositionGrowingOfSignedInterval
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmExactTimeReference
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactOneEnd
import all JainFirst.Pairwise.CobordismFixedBoundaryFrameMatrixProfile
import Lean
import Mathlib.Tactic

/-!
# The same original compact full-H frozen middle

At the matching chord, use the literal physical time-dependent potential.
The retained spectral data give every signed shift (not merely the two
endpoints). Continue the exact operator through the interval to the
original bilateral rate and then conjugate by the true smooth weight.
The second theorem reads this model back from one actual certified
compact end. No identity Hamiltonian flow, second stationary chart or
existence of an inverse at the desired rate is assumed.
-/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer NativeInterface.V2 Native.StripAnalysis
open StripGluing (TransverseChordPlanes)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Width" => Icc (0 : ℝ) 1
local notation "Point" => ℝ × ℝ
local notation "Endo" => E →L[ℝ] E
local notation "Jet" => E × E × E
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
open Native.Slice.Block

namespace NormalizedEndAttachment

variable {δ : ℝ} {P₀ P₁ : Submodule ℝ E} {Jp Zp : ℝ → Endo}

/-- The exact frozen model keeps all the longitudinal, transverse and
zeroth-order terms at every shift, in the same original physical frame. -/
theorem full_stationary_original_middle
    (F : NormalizedEndAttachment δ P₀ P₁ Jp Zp) (hδ : 0 ≤ δ)
    (hJp : ContDiffOn ℝ ∞ Jp Width) (M : Lp (Jet →L[ℝ] E) ∞ ν)
    (hM : ∀ᵐ z ∂ν, ∀ q : Jet, M z q = q.2.1 + Jp z.2 q.2.2 + Zp z.2 q.1) :
    let P : Bool → ℝ → Submodule ℝ E := fun b _ ↦ if b = true then P₁ else P₀
    (∀ᵐ z ∂ν, ∀ v : E, M z (0,v,0) = v) ∧
    (∀ a : ℝ, |a| ≤ δ → (stripJetOperator 0 P 4 (stripDirectionalSymbol M a)).IsInvertible) ∧
    (stripJetOperator δ P 4 M).IsInvertible ∧
    (stripJetOperator 0 P 4 (stripSmoothWeightSpliceSymbol M δ)).IsInvertible := by
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let P : Bool → ℝ → Submodule ℝ E := fun b _ ↦ if b = true then P₁ else P₀
  have hLong : ∀ᵐ z ∂ν, ∀ v : E, M z (0,v,0) = v := by
    filter_upwards [hM] with z hz v
    rw [hz]
    simp
  have hDir (a : ℝ) (ha' : |a| ≤ δ) :
      (stripJetOperator 0 P 4 (stripDirectionalSymbol M a)).IsInvertible := by
    have ha := ha'.trans_lt F.retained_lt_gap
    have hJs := contDiffOn_normalizedACS_of_actualGauge F.J Jp F.gauge hJp
      F.gauge_smooth F.inverse_smooth F.principal_intertwines
    exact signedPhysicalEnd_isInvertible_of_exactNormalizedChord F.form F.J F.J_compatible F.J_continuous hJs
      F.Q₀_lag F.Q₁_lag (F.transverse a ha) F.gauge F.gauge_smooth F.inverse_smooth
      F.gauge_lower F.gauge_upper F.inverse_lower F.inverse_upper Jp Zp F.principal_intertwines
      F.potential_cancels M hM
  have hGrow := growing_isInvertible_of_directional_interval P 4 M hLong hδ hDir
  refine ⟨hLong,hDir,hGrow,?_⟩
  exact (isInvertible_weightChart_iff (stripJetOperator δ P 4 M)
    (stripJetOperator 0 P 4 (stripSmoothWeightSpliceSymbol M δ))
    (stripWeightGauge δ 0 P 4) (stripWeightTargetGauge (V := E) δ 4)
    (stripJetOperator_smoothWeightSplice_gauge P 4 M δ hLong)).mp hGrow

end NormalizedEndAttachment
end JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000
open Native.StripAnalysis Native.Slice.Block
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => D → R²
local notation "A" => D → Vec3
local notation "Target" => D → UnitSphere
local notation "I" => sphereProductModel D
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "CompactFeatureBase" => CobordismFixedBoundaryFeatures Fibre A
local notation "Feature" => ℝ × CompactFeatureBase
local notation "Jet" => Feature × (Point →L[ℝ] Feature)

local instance frozenOriginalMiddleCompactOneEndBaseNormedGroup : NormedAddCommGroup CompactFeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance frozenOriginalMiddleCompactOneEndBaseNormedSpace : NormedSpace ℝ CompactFeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance frozenOriginalMiddleCompactOneEndFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance frozenOriginalMiddleCompactOneEndJetDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance frozenOriginalMiddleCompactOneEndJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

-- Use the same concrete normed feature-jet spaces as the retained producer,
-- so typeclass search does not unfold the dependent section repeatedly.
set_option synthInstance.maxHeartbeats 160000 in
local instance frozenOriginalMiddleContinuationEndFeatureJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet
local instance frozenOriginalMiddleFeatureFinite : FiniteDimensional ℝ Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance frozenOriginalMiddleFeatureJetFinite : FiniteDimensional ℝ Jet := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  infer_instance
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Raw" => (Fibre × Fibre × Fibre)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)} {D₀ : ContinuationData form} {Pminus Pplus : StripData form}
  {O K : Set (D → UnitSphere)} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ (D → EuclideanSpace ℝ (Fin 2))}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K} {a₀ : HilbertParameters}
  {S : SpatialStripTube (sphereProductModel D) (M := (D → UnitSphere)) δ planes}
  {Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := (D → EuclideanSpace ℝ (Fin 2))) 4}
  {L : StripW1p δ planes 4 →L[ℝ] StripLp (E := (D → EuclideanSpace ℝ (Fin 2))) 4}

namespace CompactRetainedEnd

/-- Apply directly to the particular matching end returned by
`exactCompactOneEnd`. This is a fixed physical model before varying
the gluing length or the intervening restored section. -/
theorem exists_stationary_middle_of_signedResult
    {C : ContinuationSectionCoefficients (Z := Jet) S family a₀ Ψ L}
    {positive : Bool} {r : ℝ} {P₀ P₁ : Submodule ℝ Fibre} {β : ℝ → Jet}
    (hδ : 0 ≤ δ) (hr : 0 < r) (hf : SignedResult C positive r P₀ P₁ β) :
    let P : Bool → ℝ → Submodule ℝ Fibre := fun b _ ↦ if b = true then P₁ else P₀
    ∃ M : Lp (Raw →L[ℝ] Fibre) ∞ ν,
      (∀ᵐ z ∂ν, M z = stripCRJetCoefficient (C.principal (a₀,β z.2,0))
        (fderiv ℝ (fun x : Fibre ↦ C.zeroth (a₀,β z.2,x)) 0)) ∧
      (∀ᵐ z ∂ν, ∀ v : Fibre, M z (0,v,0) = v) ∧
      (stripJetOperator δ P 4 M).IsInvertible ∧
      (stripJetOperator 0 P 4 (stripSmoothWeightSpliceSymbol M δ)).IsInvertible := by
  rcases hf with ⟨hβ,⟨B,hB,hT⟩,⟨F⟩⟩
  have hρ := cobordismFixedBoundary_exponentialMatrixRate_tendsto hr positive
  obtain ⟨hJ,_,_,M,_,_,_,_,_,hM⟩ := C.exactTimeReference positive β hβ hρ hB hT
  obtain ⟨hLong,_,hGrow,hSmooth⟩ := F.full_stationary_original_middle hδ hJ M hM
  refine ⟨M,?_,hLong,hGrow,hSmooth⟩
  filter_upwards [hM] with z hz
  exact ContinuousLinearMap.ext (fun j ↦ (hz j).trans (stripCRJetCoefficient_apply _ _ j).symm)

end CompactRetainedEnd
end JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Lean Elab Command in
#guard_msgs in
run_cmd do
  let names : Array Name := #[
    `JainFirst.Pairwise.NativeSelectedContinuationFredholm.NormalizedEndAttachment.full_stationary_original_middle,
    `JainFirst.Pairwise.NativeSelectedContinuationFredholm.CompactRetainedEnd.exists_stationary_middle_of_signedResult]
  for name in names do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains axiomName do
        throwError m!"Unexpected original frozen middle V106a axiom: {axiomName}"
