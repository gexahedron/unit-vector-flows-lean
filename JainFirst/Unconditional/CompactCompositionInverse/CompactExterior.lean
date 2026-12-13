module

public import JainFirst.Unconditional.CompactCompositionInverse.Original
public import JainFirst.Unconditional.CompactCompositionInverse.Exterior
public import JainFirst.Unconditional.CompactCompositionFrames.Family
public import JainFirst.Unconditional.CompactCompositionError.Selected

/-! The exterior pieces of the compact comparison have the two selected continuation operators as their models. -/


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

local instance compactEndsFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance compactEndsDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactEndsDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactEndsJetProper : ProperSpace Jet := by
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

/-- Only the eventual tail is used. Below the threshold keep the first available length. -/
def neck (T : ℝ) : ℝ := max W.start T

theorem neck_eq {T : ℝ} (hT : W.start ≤ T) : neck W T = T := max_eq_right hT

def restored (T : ℝ) : Restored p δ W.coefficients (neck W T) :=
  (W.atLength (neck W T) (le_max_left _ _)).sectionAt

abbrev Model (i : Fin 3) :=
  SpliceModel δ (fun T ↦ (restored W T).planes) (fun T ↦ (restored W T).stateSymbol) i

abbrev First (p : R.Matched) (δ : ℝ) :=
  RigidComponent R.transverse.low R.transverse.high R.forward.family R.bf δ p.left

abbrev Last (p : R.Matched) (δ : ℝ) :=
  RigidComponent R.transverse.low R.transverse.high R.reverse.family R.br δ p.right

theorem first_model (hδ : 0 ≤ δ) (L : First p δ) :
    Nonempty (Model W 0) := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  refine exterior_model (sphereProductForm_isSymplectic (Dart E)).isNondegenerate W.coefficients
    L.geometry L.core p.left L.represented L.endJets L.symbol L.value L.ds L.invertible hδ
    0 (-δ) (by rw [abs_neg]; exact le_of_eq (abs_of_nonneg hδ))
    (fun T ↦ R.datum (neck W T)) (fun T ↦ p.preglue (neck W T)) (restored W) ?_
    (Eventually.of_forall fun _ _ _ ↦ rfl) (Eventually.of_forall fun _ _ _ ↦ rfl)
  filter_upwards [eventually_ge_atTop W.start,eventually_ge_atTop (32 : ℝ)] with T ht hT
  intro z hz
  have hs : z.1 < -T/16 := hz.1
  have hag := relativeData_agreesAt_base R.forward.family
    (selectedCompactRoundTrip R.forward R.reverse R.bf R.br).data T R.c z (by
      rw [real_closure_sourceCore_eq]
      intro hm
      linarith [hm.1.1, hm.1.2])
  rw [neck_eq W ht]
  have h := (W.atLength T ht).good
  refine ⟨?_,?_,?_,?_⟩
  · unfold RoundTrip.Matched.preglue
    rw [h.read z hz.2,formula_left p.chart _ _ (by linarith)]
    rfl
  · have eq : z + (T,0) = (z.1+T,z.2) := Prod.ext rfl (add_zero _)
    change AgreesAt (R.datum T) (R.forward.family.data R.bf) z (z+(T,0))
    rw [eq]
    exact hag.trans (selectedCompactRoundTrip_forward R.forward R.reverse R.bf R.br
      (by linarith) (s := z.1) (by linarith) z.2)
  · rw [abs_of_neg (by linarith : z.1 < 0)]
    linarith
  · rw [ite_eq_right (show ¬ 0 ≤ z.1 by linarith)]

theorem last_model (hδ : 0 ≤ δ) (L : Last p δ) :
    Nonempty (Model W 2) := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  refine exterior_model (sphereProductForm_isSymplectic (Dart E)).isNondegenerate W.coefficients
    L.geometry L.core p.right L.represented L.endJets L.symbol L.value L.ds L.invertible hδ
    2 δ (by exact le_of_eq (abs_of_nonneg hδ))
    (fun T ↦ R.datum (neck W T)) (fun T ↦ p.preglue (neck W T)) (restored W) ?_
    (Eventually.of_forall fun _ _ _ ↦ rfl) (Eventually.of_forall fun _ _ _ ↦ rfl)
  filter_upwards [eventually_ge_atTop W.start,eventually_ge_atTop (32 : ℝ)] with T ht hT
  intro z hz
  have hs : T/16 < z.1 := hz.1
  have hag := relativeData_agreesAt_base R.forward.family
    (selectedCompactRoundTrip R.forward R.reverse R.bf R.br).data T R.c z (by
      rw [real_closure_sourceCore_eq]
      intro hm
      linarith [hm.1.1, hm.1.2])
  rw [neck_eq W ht]
  have h := (W.atLength T ht).good
  refine ⟨?_,?_,?_,?_⟩
  · unfold RoundTrip.Matched.preglue
    rw [h.read z hz.2,formula_right p.chart _ _ (by linarith)]
    change stripMap p.right.map (z + (-T,0)) = stripMap p.right.map (z - (T,0))
    simp only [sub_eq_add_neg,Prod.neg_mk,neg_zero]
  · have eq : z + (-T,0) = (z.1-T,z.2) := Prod.ext (sub_eq_add_neg _ _).symm (add_zero _)
    change AgreesAt (R.datum T) (R.reverse.family.data R.br) z (z+(-T,0))
    rw [eq]
    exact hag.trans (selectedCompactRoundTrip_reverse R.forward R.reverse R.bf R.br
      (by linarith) (s := z.1) (by linarith) z.2)
  · rw [abs_of_pos (by linarith : 0 < z.1)]
    linarith
  · rw [ite_eq_left (show 0 ≤ z.1 by linarith)]

end JainFirst.Unconditional.CompactCompositionInverse
