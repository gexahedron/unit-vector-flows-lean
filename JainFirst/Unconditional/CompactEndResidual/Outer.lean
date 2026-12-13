module

public import JainFirst.Unconditional.CompactEndResidual.Decay
public import JainFirst.Unconditional.RelativeContinuationFredholm.CompactSelected
public import JainFirst.Unconditional.HomotopyEndBreakingPreglue.Generic
public import JainFirst.Unconditional.CompactCompositionInverse.Finite

/-! Both exact tails and both complete jet estimates at the original base of the ordered comparison. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactEndResidual
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.CompactCompositionError
  JainFirst.Unconditional.CompactCompositionInverse
  JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.ContinuationNearbyCoordinates
  JainFirst.Unconditional.HomotopyEndBreakingPreglue
  JainFirst.Pairwise.NativeRelativeContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
variable {E : Type} [Fintype E]
local notation "J" => cobordismFixedBoundary_sphereProductInclusion (Dart E)
local notation "Target" => (Dart E → UnitSphere)
local notation "hND" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))

variable {R : RoundTrip E} {δ : ℝ}

abbrev Relative (R : RoundTrip E) (t : ℝ) (i o : R.Outer) :=
  ContinuationStrip (R.datum t) (fun _ ↦ R.lower) (fun _ ↦ R.upper) i.val o.val

theorem tails (R : RoundTrip E) (t : ℝ) :
    NegativeExactTail (R.datum t) (fun _ ↦ R.lower) (fun _ ↦ R.upper)
      R.base R.lower R.upper (|t|+2) ∧
    PositiveExactTail (R.datum t) (fun _ ↦ R.lower) (fun _ ↦ R.upper)
      R.base R.lower R.upper (|t|+2) := by
  have he := compact_exact_common_tails R.forward R.reverse R.bf R.br
    (R := |t|+2) (T := t) (by linarith [le_abs_self t]) R.c
  refine ⟨⟨?_,fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩,⟨?_,fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩⟩
  · exact ⟨fun s h ↦ he.hamiltonian s (Or.inl h),fun s h ↦ he.complexStructure s (Or.inl h)⟩
  · have H : Ici (|t|+2+1) ⊆ sourceTails (|t|+2) :=
      fun _ h ↦ Or.inr (le_trans (le_add_of_nonneg_right zero_le_one) h)
    exact ⟨fun s h ↦ he.hamiltonian s (H h),fun s h ↦ he.complexStructure s (H h)⟩

theorem jets (hb : BaseWeight R δ) :
    (∀ {t : ℝ} {i o : R.Outer} (v : Relative R t i o), ContinuationStripFullEndJets v δ) ∧
    (∀ {x y : R.Outer} (u : Strip R.base x y), ContinuationStripFullEndJets u.toContinuation δ) := by
  have he : EndpointEndJets R.base R.lower R.upper δ := by
    intro K l u i o d t h hl hu w g hg
    exact hb.2 d h hl hu w g hg
  constructor
  · intro t i o v
    exact RelativeContinuationFredholm.compactRelative_fullEndJets_of_endpointSupplier
      R.forward R.reverse R.bf R.br (t,R.c) he (input := i) (output := o) v
  · intro x y u
    exact fullEndJets_of_endpointSuppliers he he (sm := 0) (sp := 0)
      (autonomous_exact R.base _) (autonomous_exact R.base _)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (input := x) (output := y) u.toContinuation


end JainFirst.Unconditional.CompactEndResidual
