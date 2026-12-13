module
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2WeightGauge
public import JainFirst.Unconditional.CompactEndInverse.Observation
public import JainFirst.Unconditional.CompactEndInverse.Partial
public import JainFirst.Unconditional.CompactEndInverse.Alignment
public import JainFirst.Unconditional.MovingEndInverse.MemberPart
public import JainFirst.Unconditional.CompactEndInverse.Transfer
public import JainFirst.Unconditional.CompactEndFrames.Selected
public import JainFirst.Unconditional.CompactEndPhase.Component
public import JainFirst.Unconditional.MovingEndInverse.NeckControl
public import JainFirst.Unconditional.MovingEndInverse.Stable
public import JainFirst.Unconditional.CompactEndInverse.Centre

public import JainFirst.Unconditional.CompactCompositionInverse.Reader
public import JainFirst.Unconditional.CompactCompositionInverse.Control
public import JainFirst.Unconditional.CompactCompositionInverse.Chosen

import all JainFirst.Native.BlockF2ClosedCore

/-! Transport the actual length derivative from the glued section to the central relative strip. -/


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

local instance compactEndColumnsFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance compactEndColumnsDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactEndColumnsDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactEndColumnsJetProper : ProperSpace Jet := by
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
  JainFirst.Unconditional.MovingEndInverse
  JainFirst.Native.Slice.Block

local notation "L₀" => StripLp (E := Fibre) 4

abbrev MemberLocation (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (e : Breaking R) (δ : ℝ) :=
  StripLocation J X δ (central e) (fun _ ↦ R.transverse.low) (fun _ ↦ R.transverse.high)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  (M : MemberLocation X e δ)

def familyColumn (T : ℝ) := column W (long W T) (le_max_left _ _)

theorem centre_observation (T : ℝ) :
    Observation (memberAt W T).tube R e.length 0
      (fun σ ↦ W.joint (long W T) (le_max_left _ _) (0,σ)) := by
  refine ⟨?_,?_⟩
  · have hs : DifferentiableAt ℝ (W.joint (long W T) (le_max_left _ _)) (0,0) :=
      smooth_at_origin W _ _
    exact hs.comp (0 : ℝ) (differentiableAt_const _ |>.prodMk differentiableAt_id)
  · filter_upwards [isOpen_Ioo.mem_nhds (show (0:ℝ) ∈ Ioo (-1:ℝ) 1 from
      ⟨by norm_num,by norm_num⟩)] with σ hs₁
    exact W.physical (long W T) (le_max_left _ _) 0 (memberAt W T).tube.zero_mem_core σ hs₁

theorem columns (f : ℝ → L₀) (hF : Observation M.tube R e.length M.state f) :
    let G := stripWeightTargetGauge (V := Fibre) δ 4
    ∀ᶠ T in atTop,
      let a := G.toContinuousLinearMap.comp (familyColumn W T)
      (∀ k, ∀ᵐ z ∂ν, T/2 < |z.1| → a k z = 0) ∧
      (∀ k, ∀ᵐ z ∂ν, M.extract (memberAt W T) 0 z (a k z) =
        (G.toContinuousLinearMap.comp (fderiv ℝ f 0)) k z) := by
  intro G
  have he := StripLocation.member_germ (sideOf e) (aligned_at_ends W).1 (|e.length|+2)
  filter_upwards [he,eventually_ge_atTop (2*(|e.length|+2))] with T ht hr
  let U := memberAt W T
  let l := familyColumn W T
  have H := centre_observation W T
  refine ⟨?_,?_⟩
  · intro k
    filter_upwards [stripWeightTargetGauge_ae δ 4 (l k),H.support k] with z hz h he
    change stripWeightTargetGauge δ 4 (l k) z = _
    rw [hz,show l k z = 0 from h (by linarith),smul_zero]
  · intro k
    have hh : ∀ᵐ z ∂ν, fderiv ℝ f 0 k z = M.extract U 0 z (l k z) := by
      refine hF.transfer H (M.extract U 0) ?_ ?_ k
      · rw [M.physical,U.centre_map]
        exact ht
      intro z hz hbound a
      have hp : stripMap (central e).map (z+(0,0)) = stripMap (original W T) z := by
        rw [show z+((0 : ℝ),0) = z from add_zero _]
        exact (ht z hz hbound).self_of_nhds
      have hf := (M.frame_pair U 0 (Ioo_subset_Icc_self hz) hp).2
      rw [hf,show z+((0 : ℝ),0) = z from add_zero _]
      exact congrArg (fun x : Fibre ↦ M.tube.frame M.state z x)
        ((U.tube.frame 0 z).symm_apply_apply a).symm
    filter_upwards [stripWeightTargetGauge_ae δ 4 (l k),
      stripWeightTargetGauge_ae δ 4 (fderiv ℝ f 0 k),hh] with z hl hf h
    change M.extract U 0 z (stripWeightTargetGauge δ 4 (l k) z) = stripWeightTargetGauge δ 4 (fderiv ℝ f 0 k) z
    rw [hl,hf,map_smul,h]

end JainFirst.Unconditional.CompactEndInverse
