module
public import JainFirst.Unconditional.CompactEndCoverage.Solve
public import JainFirst.Unconditional.CompactEndCoverage.Offset
import all JainFirst.Native.BlockF2TraceBound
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

/-! Fix one corrected state and one parameter displacement at every late gluing length. -/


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

local instance compactCoverTailFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance compactCoverTailDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactCoverTailDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactCoverTailJetProper : ProperSpace Jet := by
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


open JainFirst.Native.StripAnalysis JainFirst.Unconditional.CompactCompositionInverse

variable {W} (P : FixedTest W) (hδ : 0 ≤ δ)

structure Tail (M : ℝ) where
  start : ℝ
  start_le : P.neck ≤ start
  ρ : ℝ
  ρ_pos : 0 < ρ
  η : ℝ
  η_pos : 0 < η
  state : ∀ l, ∀ h : start ≤ l,
    StripW1p δ (W.equation l (P.start_le.trans (start_le.trans h))).planes 4 × ℝ
  corrected : ∀ l h, Corrected W l (P.start_le.trans (start_le.trans h))
    (P.functional hδ l (start_le.trans h)) M ρ η (state l h)
  positive : ∀ l h, 0 < e.length + (state l h).2
  small : ∀ ε > (0 : ℝ), ∀ᶠ l in atTop, ∀ h : start ≤ l, ‖state l h‖ < ε

theorem exists_tail (hw : BaseWeight R δ) {M : ℝ} (hM : 0 < M)
    (hi : ∀ᶠ l in atTop, ∃ h : P.neck ≤ l, HasPhysicalJointInverse (P.functional hδ l h)
      (fderiv ℝ (W.joint l (P.start_le.trans h)) 0) M) :
    Nonempty (Tail P hδ M) := by
  obtain ⟨ρ,hρ,η,hη,H⟩ := solve_joint W hδ hM
  have hp : 0 < 2*M := by positivity
  have ht : 0 < e.length := by
    cases e with
    | neg t ht _ _ _ _ _ => exact ht
    | pos t ht _ _ _ _ _ => exact ht
  have hs := offset_decay W hδ hw
  have hh : ∀ᶠ l in atTop, ∃ (h : P.neck ≤ l)
      (x : StripW1p δ (W.equation l (P.start_le.trans h)).planes 4 × ℝ),
      Corrected W l (P.start_le.trans h) (P.functional hδ l h) M ρ η x ∧
        0 < e.length+x.2 ∧ ‖x‖ ≤ 2*M*‖W.joint l (P.start_le.trans h) 0‖ := by
    filter_upwards [hi,hs (min ρ e.length / (2*M)) (div_pos (lt_min hρ ht) hp)]
      with l hi' hs'
    obtain ⟨h,h'⟩ := hi'
    obtain ⟨hρ',ht'⟩ := lt_min_iff.mp ((lt_div_iff₀' hp).mp (hs' (P.start_le.trans h)))
    obtain ⟨x,hx⟩ := H l (P.start_le.trans h) (P.functional hδ l h) h' hρ'.le
    have hn := hx.2.2.2.2.2.1
    have hσ := (_root_.norm_snd_le x).trans_lt (hn.trans_lt ht')
    rw [Real.norm_eq_abs] at hσ
    exact ⟨h,x,hx,by linarith [(abs_lt.mp hσ).1],hn⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 hh
  choose hstart u hu using hN
  refine ⟨⟨N,hstart N le_rfl,ρ,hρ,η,hη,u,fun l h ↦ (hu l h).1,
    fun l h ↦ (hu l h).2.1,?_⟩⟩
  intro ε hε
  filter_upwards [hs (ε/(2*M)) (div_pos hε hp)] with l hl h
  exact (hu l h).2.2.trans_lt ((lt_div_iff₀' hp).mp (hl _))

variable {P hδ} {M : ℝ} (Q : Tail P hδ M)

def Tail.length (l : ℝ) (h : Q.start ≤ l) := e.length + (Q.state l h).2

def Tail.read (l : ℝ) (h : Q.start ≤ l) : C(Square,Target) :=
  (W.equation l (P.start_le.trans (Q.start_le.trans h))).tube.map (Q.state l h).1

end JainFirst.Unconditional.CompactEndCoverage
