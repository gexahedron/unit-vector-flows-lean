module
public import JainFirst.Unconditional.CompactEndCoverage.Tail
public import JainFirst.Unconditional.CompactEndCoverage.Jets
public import JainFirst.Unconditional.CompactEndCoverage.Coordinates
public import JainFirst.Unconditional.CompactEndCoverage.Normalize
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

/-! The recovered solution is exactly the selected correction, including the actual length displacement. -/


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

local instance compactCoverCaptureFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance compactCoverCaptureDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactCoverCaptureDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactCoverCaptureJetProper : ProperSpace Jet := by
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


open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
  JainFirst.Unconditional.CompactCompositionInverse

theorem recovered_zero {t : ℝ} (v : Relative R t e.input e.output)
    {σ : ℝ} (ht : t = e.length + σ) (hσ : σ ∈ Ioo (-1:ℝ) 1)
    {x : State} (hx : x ∈ (eqn).tube.core) (hm : (eqn).tube.map x = v.map) :
    W.joint L hL (x,σ) = 0 := by
  subst t
  apply Lp.ext
  filter_upwards [W.physical L hL x hx σ hσ, JainFirst.Floer.openStrip_ae,Lp.coeFn_zero Fibre 4 ν]
    with z hz hzo h0
  have hr : continuationNativeResidual (R.datum (e.length+σ)) ((eqn).tube.map x) z = 0 := by
    rw [hm]
    exact v.equation z hzo
  rw [hz, h0, hr, _root_.map_zero, smul_zero]
  rfl

variable {W} {P : FixedTest W} {hδ : 0 ≤ δ} {M : ℝ} (Q : Tail P hδ M)

theorem capture_nearby (hl : IsCompact R.lower) (hu : IsCompact R.upper)
    (hw : BaseWeight R δ) :
    ∃ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ h : Q.start ≤ l, ∀ {t : ℝ} (v : Relative R t e.input e.output),
      |t-e.length| < min 1 Q.η → dist v.map (e.preglue m l) < ε →
      P.reference.phase (shiftedPhysicalMap (e.phaseShift l) v.map) = 0 →
      Q.length l h = t ∧ Q.read l h = v.map := by
  obtain ⟨ε,hε,H⟩ := coordinates W hl hu hδ Q.η_pos
  refine ⟨ε,hε,?_⟩
  filter_upwards [difference_jet m e hw] with l hj h t v ht hd hphase
  let hl₀ := P.start_le.trans (Q.start_le.trans h)
  let T := W.equation l hl₀
  obtain ⟨x,hx,he,hc,hval⟩ := H l hl₀ v (hj v) hd
  obtain ⟨h₁,hη⟩ := lt_min_iff.mp ht
  have ht' : t = e.length + (t-e.length) := by ring
  have hz := recovered_zero W l hl₀ v ht' (abs_lt.mp h₁) hc he
  have hp := (P.pullback hδ l (Q.start_le.trans h) x hx).2
  rw [he] at hp
  have hs : (x,t-e.length) = Q.state l h := by
    refine (Q.corrected l h).2.2.2.2.2.2.2 (x,t-e.length) (hp.symm.trans hphase) hz
      (.inr fun z ↦ ?_)
    change ‖(T.tube.fullBoundedValue x z,t-e.length)‖ ≤ Q.η
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact max_le (((T.tube.fullBoundedValue x).norm_coe_le_norm z).trans hval.le) hη.le
  unfold Tail.length Tail.read
  rw [← hs]
  exact ⟨ht'.symm,he⟩

end JainFirst.Unconditional.CompactEndCoverage
