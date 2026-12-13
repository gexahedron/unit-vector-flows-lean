module
import all JainFirst.Native.BlockF2TraceBound
public import JainFirst.Unconditional.CompactEndCoverage.Physical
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

/-! Factor the joint equation on smooth states, retaining the actual weighted parameter column. -/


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

local instance compactCoverCoreFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance compactCoverCoreDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactCoverCoreDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactCoverCoreJetProper : ProperSpace Jet := by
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

open JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference (full_measure_strip)

def atPoint (z : Point) : State × ℝ →L[ℝ] Fibre × ℝ :=
  ((BoundedContinuousFunction.evalCLM ℝ z).comp (eqn).tube.fullBoundedValue).prodMap
    (ContinuousLinearMap.id ℝ ℝ)

def symbolAt (z : Point) (v : Fibre × ℝ) :
    ((Fibre × ℝ) × Fibre × Fibre) →L[ℝ] Fibre :=
  jointFactor B.principal B.zeroth ((eqn).background z) (mask cut z v)

local notation "atVal" => (atPoint W L hL)
local notation "jetMap" => (localizedJet δ cut (eqn).planes)
local notation "symb" => (symbolAt W L hL B)
local notation "phys" => (physical W L hL)

theorem factor_core {x : State} (hx : x ∈ (eqn).tube.core)
    {σ : ℝ} (hσ : σ ∈ Ioo (-1 : ℝ) 1) (hs : ∀ z, ‖atVal z (x,σ)‖ < B.r) :
    Factors (W.joint L hL) jetMap atVal symb (x,σ) := by
  obtain ⟨ξ,hξ,hj⟩ := (eqn).tube.core_realized hx
  have h₀ : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  filter_upwards [full_measure_strip,W.physical L hL x hx σ hσ,
    W.physical L hL 0 (eqn).tube.zero_mem_core 0 h₀,localizedJet_smooth (R := cut) hj σ]
      with z hz h₁ h₂ h₃
  have hc : z ∈ S₀ := Ioo_subset_Icc_self hz
  have hv : atVal z (x,σ) = (ξ z,σ) :=
    Prod.ext ((eqn).tube.fullBoundedValue_smooth ξ x hξ hj hc) rfl
  have ht := hs z
  rw [hv] at ht
  have hU := B.contains ((eqn).background_mem z)
  have hxi : ξ z ∈ ball (0:Fibre) B.r := mem_ball_zero_iff.mpr ((norm_fst_le (ξ z,σ)).trans_lt ht)
  have hm : mask cut z (ξ z,σ) ∈ ball (0:Fibre × ℝ) B.r :=
    mem_ball_zero_iff.mpr ((mask_norm _ _ _).trans_lt ht)
  have he := window_chain W L hL B hx hξ hj hσ hz hxi
  have hz₀ := zero_chain W L hL B hz
  change W.joint L hL (x,σ) z - W.joint L hL (0,0) z = _
  refine Eq.trans ?_ (congrArg₂ (fun v j ↦ symb z v j) hv h₃).symm
  rw [h₁,h₂]
  change Real.exp (δ * |z.1|) • phys x σ z - Real.exp (δ * |z.1|) • phys 0 0 z = _
  rw [he,hz₀]
  exact (jointFactor_apply B.principal B.zeroth B.pos B.zeroth_smooth hU hm _ _ _).symm

end JainFirst.Unconditional.CompactEndCoverage
