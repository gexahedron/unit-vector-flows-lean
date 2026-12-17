module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactifiedFredholm
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmClosedWidth
public import JainFirst.Unconditional.ContinuationActualIndex.ClosedWidthSpectrum
import all JainFirst.Pairwise.NativeSelectedContinuationFredholmShiftFrame
import all JainFirst.GluingSpliceSpectral

/-! Signed end tests of the literal normalized frozen profiles retain the
recorded positive endpoint gaps. No common cutoff is chosen here. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal Topology

namespace JainFirst.Unconditional.ContinuationActualIndex

open Floer NativeInterface.V2 Native.StripAnalysis Native.Slice.Block StripGluing
open JainFirst.Pairwise.NativeSelectedContinuationFredholm
open ContinuousLinearMap

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 5100000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "Point" => (ℝ × ℝ)
local notation "Endo" => (V →L[ℝ] V)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Jet" => V × V × V
local notation "Symbol" => Jet →L[ℝ] V
local notation "Width" => Icc (0 : ℝ) 1
set_option quotPrecheck false in
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩


local notation "face" d => ite (d = true) chordFinish chordStart

/-- The originally retained endpoint gap gives exactly the signed tests
on the actual normalized whole time paths at all weights up to the
original δ. The two recorded gaps are separately preserved. -/
theorem normalizedFrozenSignedTest_of_retainedEndTransversality
    (σ : SymplecticForm V) (J : C(Square, AlmostComplexStructure V))
    (hComp : ∀ w, σ.Compatible (J w))
    (Q : Bool → Bool → Submodule ℝ V) (hQ : ∀ d b, σ.IsLagrangian (Q d b))
    (hSmooth : ∀ d, ContDiffOn ℝ ∞
      (fun t : ℝ ↦ (J (face d,chordParameter t)).toLinearMap.toContinuousLinearMap) Width)
    (gap : Bool → ℝ) {δ : ℝ} (hδ : ∀ d, δ < gap d)
    (hTrans : let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
      ∀ (d : Bool) (a : ℝ), |a| < gap d →
        TransverseChordPlanes (shiftGenerator (fun t ↦ J (face d,chordParameter t)) a)
          (Q d false) (Q d true))
    (d : Bool) (a : ℝ) (ha : |a| ≤ δ) (M : Lp Symbol ∞ ν)
    (hM : ∀ᵐ z ∂ν, ∀ q : Jet, M z q = q.2.1 +
      (J (face d,chordParameter z.2)).toLinearMap.toContinuousLinearMap q.2.2) :
    (stripJetOperator 0 (fun b _ ↦ Q d b) 4 (stripDirectionalSymbol M a)).IsInvertible := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let j (t : ℝ) := J (face d,chordParameter t)
  have hJC : Continuous (fun t ↦ (j t).toLinearMap.toContinuousLinearMap) :=
    AlmostComplexStructure.isEmbedding_toContinuousLinearMap.continuous.comp
      (J.continuous.comp (continuous_const.prodMk continuous_projIcc))
  have hLocal := signedEnd_isInvertible_of_shiftTransverse_on_closedWidth σ j
    (fun t _ ↦ hComp (face d,chordParameter t)) hJC (hSmooth d) (hQ d false) (hQ d true)
    (hTrans d a (ha.trans_lt (hδ d))) M
    (by simpa only [j,LinearMap.coe_toContinuousLinearMap'] using hM)
  have hPlanes : (fun b (_ : ℝ) ↦ if b = true then Q d true else Q d false) =
      (fun b _ ↦ Q d b) := by
    funext b s
    cases b <;> rfl
  exact hPlanes ▸ hLocal

/-- A *literal* closed-width identification with the original normalized
chord chart transports its signed transversality, even if the compact
readback extends it by clamping outside the physical interval. -/
theorem normalizedFrozenTransverse_of_actualClosedWidth
    (J : C(Square, AlmostComplexStructure V)) (D : Bool → ℝ → AlmostComplexStructure V)
    (hEq : ∀ d t, t ∈ Width → J (face d,chordParameter t) = D d t)
    (Q : Bool → Bool → Submodule ℝ V) (gap : Bool → ℝ)
    (hTrans : let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
      ∀ (d : Bool) (a : ℝ), |a| < gap d →
        TransverseChordPlanes (shiftGenerator (D d) a) (Q d false) (Q d true)) :
    let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
    ∀ (d : Bool) (a : ℝ), |a| < gap d →
      TransverseChordPlanes (shiftGenerator (fun t ↦ J (face d,chordParameter t)) a)
        (Q d false) (Q d true) := by
  dsimp only
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  intro d a ha
  have hGen : EqOn (shiftGenerator (fun t ↦ J (face d,chordParameter t)) a)
      (shiftGenerator (D d) a) Width := by
    intro t ht
    unfold shiftGenerator
    change (-a) • (J (face d,chordParameter t)).toLinearMap.toContinuousLinearMap =
      (-a) • (D d t).toLinearMap.toContinuousLinearMap
    rw [hEq d t ht]
  exact (transverseChordPlanes_iff_of_eqOn_closedChordWidth hGen _ _).2 (hTrans d a ha)

/-- The same original gap at shift zero supplies transversality of the
normalized chord planes; no independent Lagrangian splitting is chosen. -/
theorem normalizedFrozenPlanes_disjoint_of_zeroShift
    (J : ℝ → AlmostComplexStructure V) (Q₀ Q₁ : Submodule ℝ V)
    (h : let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
      TransverseChordPlanes (shiftGenerator J 0) Q₀ Q₁) :
    Disjoint Q₀ Q₁ := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hs : shiftGenerator J 0 = (fun _ ↦ (0 : Endo)) := by
    funext t
    simp [shiftGenerator]
  have h1 : dysonSeriesLeft (shiftGenerator J 0) 1 = (1 : Endo) := by
    rw [hs,dysonSeriesLeft_const]
    simp
  change Disjoint Q₀ (Q₁.comap (dysonSeriesLeft (shiftGenerator J 0) 1).toLinearMap) at h
  rw [h1] at h
  change Disjoint Q₀ (Q₁.comap (LinearMap.id : V →ₗ[ℝ] V)) at h
  simpa only [Submodule.comap_id] using h

end JainFirst.Unconditional.ContinuationActualIndex

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.normalizedFrozenSignedTest_of_retainedEndTransversality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationActualIndex.normalizedFrozenSignedTest_of_retainedEndTransversality

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.normalizedFrozenPlanes_disjoint_of_zeroShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationActualIndex.normalizedFrozenPlanes_disjoint_of_zeroShift

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.normalizedFrozenTransverse_of_actualClosedWidth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationActualIndex.normalizedFrozenTransverse_of_actualClosedWidth
