module
public import JainFirst.Unconditional.CompactEndCoverage.Fields
public import JainFirst.Unconditional.CompactEndPhase.Paper
public import JainFirst.Unconditional.MovingEndCoverage.Core
public import JainFirst.Unconditional.MovingEndCoverage.Newton
public import JainFirst.Unconditional.CompactEndFrames.Equation

public import JainFirst.Unconditional.CompactEndFrames.Restored
public import JainFirst.Unconditional.CompactEndResidual.Breaking
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesNaturality
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReadout
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! Only the fixed central window sees the increment of the compact homotopy parameter. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactEndCoverage

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  (exists_continuationBoundedLength_firstJetBound)
open JainFirst.Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance compactCoverPhysicalFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Base" => CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)

local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3))
local notation "Jet" => ((ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3)) × (Point →L[ℝ] (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
    (D → Vec3))))

local instance compactCoverPhysicalDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactCoverPhysicalDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactCoverPhysicalJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

open JainFirst.Unconditional.ContinuationEquationContinuity
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Unconditional.CompactEndResidual

local notation "J" => cobordismFixedBoundary_sphereProductInclusion D
local notation "Target" => (D → UnitSphere)
local notation "ν" => (volume.restrict openStrip : Measure Point)


open JainFirst.Unconditional.CompactEndFrames
  JainFirst.Unconditional.CompactEndPhase
  JainFirst.Unconditional.MovingEndCoverage
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.CompactCompositionFrames
  JainFirst.Unconditional.ContinuationEndJets

variable {R : RoundTrip E} {m : NondegenerateEnd R.base R.lower R.upper} {e : Breaking R}
  {δ : ℝ} (W : JainFirst.Unconditional.CompactEndFrames.Family m e δ)

local notation "S₀" => Floer.closedStrip
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "cut" => (|e.length|+2)
local notation "jetP" => (Jet × (Fibre × ℝ))
local notation "Tgt" => StripLp (E := Fibre) 4
variable (L : ℝ) (hL : W.start ≤ L)
set_option quotPrecheck false
local notation "eqn" => (W.equation L hL)
local notation "State" => StripW1p δ (W.equation L hL).planes 4


variable (B : Fields W)

def physical (x : State) (σ : ℝ) (z : Point) : Fibre :=
  (eqn).tube.frame x z (continuationNativeResidual (R.datum (e.length+σ)) ((eqn).tube.map x) z)

theorem physical_window (x : State) {σ : ℝ} (hσ : σ ∈ Ioo (-1 : ℝ) 1)
    {z : Point} (hz : z ∈ openStrip) :
    physical W L hL x σ z = physical W L hL x (restrictIncrement cut z σ) z ∧
      restrictIncrement cut z σ ∈ Ioo (-1 : ℝ) 1 := by
  by_cases hm : z ∈ slab cut
  · rw [restrictIncrement,ite_eq_left hm]
    exact ⟨rfl,hσ⟩
  have hc : z ∈ S₀ := Ioo_subset_Icc_self hz
  have ht : cut < |z.1| := lt_of_not_ge fun hu ↦ hm ⟨abs_le.mp hu,hc⟩
  rw [restrictIncrement,ite_eq_right hm]
  have h₀ : (0 : ℝ) ∈ Ioo (-1:ℝ) 1 := by constructor <;> norm_num
  have he (u : ℝ) (hu : u ∈ Ioo (-1 : ℝ) 1) :
      (R.datum (e.length+u)).ExactOnStripData R.base (sourceTails cut) :=
    compact_exact_local_tails R.forward R.reverse R.bf R.br e.length
      (show e.length+u ∈ Ioo (e.length-1) (e.length+1) from
        ⟨by linarith [hu.1],by linarith [hu.2]⟩) R.c
  exact ⟨congrArg ((eqn).tube.frame x z)
    (residual_eq_of_exact (he σ hσ) (he 0 h₀) _ z (mem_sourceTails_of_le_abs ht.le)),h₀⟩

theorem window_chain {x : State} (hx : x ∈ (eqn).tube.core)
    {ξ : Point → Fibre} (hξ : ContDiffOn ℝ ∞ ξ S₀)
    (hj : (x.val : Point → Fibre × Fibre × Fibre) =ᵐ[ν] stripJet δ ξ)
    {σ : ℝ} (hσ : σ ∈ Ioo (-1 : ℝ) 1) {z : Point} (hz : z ∈ openStrip)
    (hi : ξ z ∈ ball (0:Fibre) B.r) :
    physical W L hL x σ z = fderivWithin ℝ ξ S₀ z (1,0) +
      B.principal ((eqn).background z,mask cut z (ξ z,σ)) (fderivWithin ℝ ξ S₀ z (0,1)) +
      B.zeroth ((eqn).background z,mask cut z (ξ z,σ)) := by
  obtain ⟨he,hT⟩ := physical_window W L hL x hσ hz
  let u := restrictIncrement cut z σ
  obtain ⟨hG,hF⟩ := B.native L hL z hz (ξ z) hi u hT
  rw [he,mask,hG,hF]
  exact (eqn).tube.frame_continuationResidual_eq_coefficients (R.datum (e.length+u)) hx ξ hξ hj hz

theorem zero_chain {z : Point} (hz : z ∈ openStrip) :
    physical W L hL 0 0 z = B.zeroth ((eqn).background z,0) := by
  have hj : (((0 : State).val) : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
      stripJet δ (fun _ ↦ 0) := by
    filter_upwards [Lp.coeFn_zero (E := Fibre × Fibre × Fibre) (p := 4) (μ := ν)] with z hz'
    change (0 : Lp (Fibre × Fibre × Fibre) 4 ν) z = _
    rw [hz']
    simp [stripJet]
    rfl
  have h := window_chain W L hL B (eqn).tube.zero_mem_core
    (ξ := fun _ ↦ 0) contDiffOn_const hj (σ := 0) (by constructor <;> norm_num) hz (mem_ball_self B.pos)
  have hm : mask cut z ((0:Fibre),0) = 0 := by
    simp [mask,restrictIncrement]
  rw [hm, fderivWithin_const_apply] at h
  simpa using h

end JainFirst.Unconditional.CompactEndCoverage
