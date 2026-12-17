module
public import JainFirst.Unconditional.CompactEndCoverage.Fields
public import JainFirst.Unconditional.CompactCompositionCoverage.Capture
public import JainFirst.Unconditional.MovingEndCoverage.Nearby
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

/-! Recover small smooth coordinates for a nearby map with the actual traces of the compact end. -/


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

local instance compactCoverCoordinatesFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance compactCoverCoordinatesDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactCoverCoordinatesDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactCoverCoordinatesJetProper : ProperSpace Jet := by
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


open JainFirst.Unconditional.CompactCompositionCoverage (composition_traces)

theorem readout_actual (a : Feature) (ha : a ∈ W.coefficients.featureSet) :
    ∃ x : Target, W.coefficients.readout (a,0) = (J) x ∧
      ∃ e : Fibre ≃L[ℝ] TangentSpace Iₛ x,
        fiberDerivative W.coefficients.readout (a,0) =
          (mfderiv Iₛ 𝓘(ℝ,Amb) J x).comp e.toContinuousLinearMap := by
  obtain ⟨x,hx,e,he⟩ := W.flow.features_actual _ (W.featureSet_flow _ ha)
  obtain ⟨hy,hf⟩ := W.readout_centre a ha
  refine ⟨x,hy.trans hx.symm,e,?_⟩
  unfold fiberDerivative
  rw [hf]
  exact ContinuousLinearMap.ext he


theorem coordinates (hl : IsCompact R.lower) (hu : IsCompact R.upper)
    (hδ : 0 ≤ δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0:ℝ), ∀ l hl, ∀ {t : ℝ} (v : Relative R t e.input e.output),
      MemLp (stripJet δ (fun z : Point ↦
        J (stripMap v.map z) - J (stripMap (e.preglue m l) z))) 4 ν →
      dist v.map (e.preglue m l) < η →
      ∃ x : StripW1p δ (W.equation l hl).planes 4,
        x ∈ (W.equation l hl).tube.region ∧ (W.equation l hl).tube.map x = v.map ∧
        x ∈ (W.equation l hl).tube.core ∧ ‖(W.equation l hl).tube.fullBoundedValue x‖ < ε := by
  let m₀ := R.transverse
  have := m₀.low_boundaryless
  have := m₀.high_boundaryless
  have := m₀.low_manifold
  have := m₀.high_manifold
  obtain ⟨r, hr, hrr, htr⟩ := composition_traces (form := sphereProductForm (Dart E))
    W.coefficients hl hu m₀.low m₀.high m₀.nondegenerate.1.isSmoothEmbedding
    m₀.nondegenerate.2.1.isSmoothEmbedding m₀.low_support m₀.high_support
  have hi : Isometry (J) := by
    rw [cobordismFixedBoundary_sphereProductInclusion,SmoothEmbedding.coe_ofIsSmoothEmbedding]
    exact sphereProductInclusion_isometry (Dart E)
  obtain ⟨a, ha, b, hb, H⟩ := nearby_core (form := sphereProductForm (Dart E))
    W.coefficients δ hδ hi hr hrr (readout_actual W)
  refine ⟨min a (ε/b),lt_min ha (div_pos hε hb),?_⟩
  intro l hl t v hj hd
  let T := W.equation l hl
  obtain ⟨x,hx,hv',hx',hbound⟩ := H T (htr T).1 (htr T).2 v.map v.smooth
    (fun s ↦ v.atLower (stripParameter s)) (fun s ↦ v.atUpper (stripParameter s)) hj (lt_min_iff.mp hd).1
  exact ⟨x,hx,hv',hx',hbound.trans_lt ((lt_div_iff₀' hb).mp (lt_min_iff.mp hd).2)⟩

end JainFirst.Unconditional.CompactEndCoverage
