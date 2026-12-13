module
public import JainFirst.Unconditional.CompactEndInverse.Insertion
public import JainFirst.Unconditional.CompactEndInverse.Alignment
public import JainFirst.Unconditional.CompactEndInverse.Transfer
public import JainFirst.Unconditional.CompactEndInverse.Stationary
public import JainFirst.Unconditional.CompactEndFrames.Selected
public import JainFirst.Unconditional.CompactEndPhase.Component
public import JainFirst.Unconditional.MovingEndInverse.NeckControl
public import JainFirst.Unconditional.MovingEndInverse.Stable
public import JainFirst.Unconditional.CompactEndInverse.Centre

public import JainFirst.Unconditional.CompactCompositionInverse.Reader
public import JainFirst.Unconditional.CompactCompositionInverse.Control
public import JainFirst.Unconditional.CompactCompositionInverse.Chosen

import all JainFirst.Native.BlockF2ClosedCore

/-! Match the retained outer component on its entire splice patch and on the fixed test window. -/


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

local instance compactEndOuterFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance compactEndOuterDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactEndOuterDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactEndOuterJetProper : ProperSpace Jet := by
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


open JainFirst.Unconditional.CompactEndPhase
  JainFirst.Unconditional.ContinuationPhysicalPhase
  JainFirst.Unconditional.ContinuationBreakingSlicedInverse
  JainFirst.Native.Slice.Block

local notation "L₀" => StripLp (E := Fibre) 4
variable {W} (P : FixedTest W) (C : OrbitLocation e δ)

theorem outer_patch (ξ : Point → Fibre) (hδ : 0 ≤ δ)
    (hv : VectorRecovery (sideOf e) hδ P.reference.test ξ (transportVector P C ξ)
      (stripJetOperator 0 C.planes 4
        (stripDirectionalSymbol C.coefficient (breakingSlope (sideOf e) δ)))) :
    ∃ B : EndPatch Fibre (fun T ↦ (memberAt W T).planes) (fun T ↦ (memberAt W T).stateSymbol)
      (sideOf e) δ (outerIndex (sideOf e)),
      VectorRecovery (sideOf e) hδ P.reference.test ξ (transportVector P C ξ)
        (stripJetOperator 0 B.X 4 B.A) ∧
        ∀ᶠ T in atTop, ∀ z : Point, z + (breakingShift (sideOf e) (2*T),0) ∈
          tsupport P.reference.test.cutoff →
          B.patch.toWhole T (z+(-breakingCenter (sideOf e) T,0))
            (ξ (z+(breakingShift (sideOf e) (2*T),0))) =
            transportVector P C ξ (z+(breakingShift (sideOf e) (2*T),0)) := by
  refine C.compact_orbit_insertion (Y := original W) (memberAt W) ξ (transportVector P C ξ)
    (sideOf e) hND hδ P.reference.test hv ?_ ?_ (Eventually.of_forall fun _ _ _ ↦ rfl)
    (Eventually.of_forall fun _ _ _ ↦ rfl)
  · filter_upwards [long_eq W,eventually_ge_atTop (P.neck/2)] with T ht hn z hz
    have hs : breakingShift (sideOf e) (2*T) = e.phaseShift (long W T) := by
      rw [shift_eq,ht]
    rw [hs] at hz ⊢
    exact transfer_once P C ξ (L := long W T) (by linarith) z (P.reference.test_support hz)
  · filter_upwards [(aligned_at_ends W).2,far (r := |e.length|+2) (sideOf e)] with T ht hf z hz
    intro w
    obtain ⟨hJ,hH⟩ := far_exact e (hf z (Or.inl hz.1)) w.2
    refine ⟨ht z hz,fun x ↦ ?_,fun x ↦ ?_⟩
    · change _ = R.base.hamiltonian ((w+(breakingShift (sideOf e) (2*T),0)).2,x)
      rw [Prod.snd_add,add_zero]
      exact hH x
    · rw [JainFirst.Unconditional.RelativeIdentityRegularity.identity_complexStructure,
        Prod.snd_add, add_zero]
      exact hJ x

end JainFirst.Unconditional.CompactEndInverse
