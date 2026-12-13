module
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryPhaseCorrection
public import JainFirst.Unconditional.CompactEndInverse.Estimate
public import JainFirst.Unconditional.CompactEndInverse.Named
public import JainFirst.Unconditional.CompactEndInverse.Marked
public import JainFirst.Unconditional.CompactEndFrames.Selected
public import JainFirst.Unconditional.CompactEndPhase.Component
public import JainFirst.Unconditional.MovingEndInverse.NeckControl
public import JainFirst.Unconditional.MovingEndInverse.Stable
public import JainFirst.Unconditional.CompactEndInverse.Centre

public import JainFirst.Unconditional.CompactCompositionInverse.Reader
public import JainFirst.Unconditional.CompactCompositionInverse.Control
public import JainFirst.Unconditional.CompactCompositionInverse.Chosen

import all JainFirst.Native.BlockF2ClosedCore

/-! At a retained compact end breaking, the measured orbit has a single kernel direction in the splice weight. -/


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

local instance compactEndInverseFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance compactEndInverseDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactEndInverseDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactEndInverseJetProper : ProperSpace Jet := by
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


open JainFirst.Unconditional.CompactEndPhase JainFirst.Unconditional.MovingEndInverse
  JainFirst.Unconditional.FixedContinuationChain.Compact
  JainFirst.Unconditional.ContinuationBreakingSlicedInverse
  JainFirst.NativeInterface
open JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary (cylindrical_directional_kernel_finrank_one)

local notation "Low" => R.transverse.low
local notation "High" => R.transverse.high

def RegularOrbit (e : Breaking R) (δ : ℝ) : Prop :=
  ActualStripStateRegular R.transverse.low R.transverse.high δ e.orbit

variable {W} (P : FixedTest W)

theorem compact_end_inverse [Nonempty (Dart E)]
    (hl : IsCompact R.lower) (hh : IsCompact R.upper)
    (hδ : 0 ≤ δ) (hw : BaseWeight R δ) (hr : FibreRegular R δ)
    (hreg : RegularOrbit e δ) (hn : e.orbit.Nonstationary)
    (hi : MemberIndex e (-1)) (ho : OrbitIndex e 1) :
    ∃ B > (0 : ℝ), ∀ᶠ L in atTop, Holds P hδ B L := by
  have := R.transverse.low_boundaryless
  have := R.transverse.high_boundaryless
  have := R.transverse.low_manifold
  have := R.transverse.high_manifold
  have h₀ : (Low).Valid hND :=
    ⟨R.transverse.low_manifold,R.transverse.nondegenerate.1,by rw [R.transverse.low_support]; exact hl⟩
  have h₁ : (High).Valid hND :=
    ⟨R.transverse.high_manifold,R.transverse.nondegenerate.2.1,by rw [R.transverse.high_support]; exact hh⟩
  have ht : 0 ≤ e.length := by
    cases e with
    | neg t ht _ _ _ _ _ => exact ht.le
    | pos t ht _ _ _ _ _ => exact ht.le
  obtain ⟨M,f,hF,hj⟩ := marked_member h₀ h₁ hw hr ht (centralInput e) (centralOutput e) (central e) hi
  obtain ⟨_,hp,hSp⟩ := hw.1 e.orbitInput
  obtain ⟨_,hm,hSm⟩ := hw.1 e.orbitOutput
  obtain ⟨C,ξ,u,hξ,hactual,hValue,hker,hIndex,hDir⟩ :=
    named_compact_orbit Low High R.transverse.nondegenerate.1 R.transverse.nondegenerate.2.1
      R.transverse.low_support R.transverse.high_support e.orbit hp hm hSp hSm hn
      ((jets hw).2 e.orbit) hreg
  have he : MeasuredAt R e.orbitInput e.orbitOutput e.orbit.toContinuation
      (stripJetOperator δ C.planes 4 C.coefficient).index :=
    of_index Low High R.base R.base e.orbitInput.val e.orbitOutput.val e.orbit.map
      (fun t ↦ R.transverse.low_support.symm.subset (e.orbit.atLower t))
      (fun t ↦ R.transverse.high_support.symm.subset (e.orbit.atUpper t))
      e.orbit.atOutput e.orbit.atInput hIndex
  have hk := measured_unique h₀ h₁ e.orbitInput e.orbitOutput e.orbit.toContinuation he ho
  obtain ⟨hFin,hRank⟩ := cylindrical_directional_kernel_finrank_one C.coefficient hδ C.ds hDir hk
    (breakingSlope (sideOf e) δ) (abs_breakingSlope (sideOf e) hδ)
  obtain ⟨_,Q,hQ⟩ := hDir (breakingSlope (sideOf e) δ) (abs_breakingSlope (sideOf e) hδ)
  exact estimate P C M ξ hδ hw
    (compact_vector_recovery (sideOf e) u ξ (transportVector P C ξ) hValue
      (transport_smooth P C hξ) hδ P.reference.test (transfer_normalized P C ξ hactual)
      C.coefficient C.ds hker _ rfl Q hQ hFin hRank.le) f hF hj

end JainFirst.Unconditional.CompactEndInverse
