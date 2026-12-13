module

public import JainFirst.Unconditional.CompactCompositionCoverage.Capture

public import JainFirst.Unconditional.CompactCompositionInverse.Finite
public import JainFirst.Unconditional.CompactCompositionFrames.Bounds

/-! Fix one correction for every large length, on exactly the chosen family. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactCompositionCoverage

open CompactCompositionInverse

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

local instance ccTailFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance ccTailDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance ccTailDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance ccTailJetProper : ProperSpace Jet := by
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

local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "hND" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))
local notation "Ω" T:max => spatialSpliceFramePatch T 1


set_option quotPrecheck false in
local notation "sol" q:max t:max => ContinuationStrip (RoundTrip.datum R t)
  (fun _ ↦ R.lower) (fun _ ↦ R.upper) (RoundTrip.Matched.input q).val (RoundTrip.Matched.output q).val
local notation "ν" => (volume.restrict openStrip : Measure Point)

open JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.ContinuationNearbyCoordinates


structure Tail where
  start : ℝ
  start_le : W.start ≤ start
  B : ℝ
  B_pos : 0 < B
  r : ℝ
  r_pos : 0 < r
  η : ℝ
  η_pos : 0 < η
  ρ : ℝ
  ρ_pos : 0 < ρ
  state : ∀ (T : ℝ) (h : start ≤ T), StripW1p δ (W.equation T (start_le.trans h)).planes 4
  capture : ∀ (T : ℝ) (h : start ≤ T),
    Captures W B r η ρ T (start_le.trans h) (state T h)
  small : ∀ ε > (0 : ℝ), ∀ᶠ T : ℝ in atTop, ∀ h : start ≤ T, ‖state T h‖ < ε

variable {W}

def Tail.read (q : Tail W) (T : ℝ) (h : q.start ≤ T) : C(Square, Target) :=
  (W.equation T (q.start_le.trans h)).tube.map (q.state T h)

theorem Tail.unique (q : Tail W) (T : ℝ) (h : q.start ≤ T)
    (y : StripW1p δ (W.equation T (q.start_le.trans h)).planes 4)
    (hy : y ∈ (W.equation T (q.start_le.trans h)).tube.region)
    (hz : (W.equation T (q.start_le.trans h)).sectionMap y = 0)
    (hn : ‖y‖ ≤ q.r) :
    y = q.state T h :=
  (q.capture T h).1.2.2.2.2 y hy hz (Or.inl hn)

theorem rigid_tail (b : Carrier R δ) (W : Family (actual R δ b) δ)
    (hδ : 0 < δ) (hl : IsCompact R.lower) (hu : IsCompact R.upper)
    (hb : BaseWeight R δ) (hm : MiddleWeight R δ) (hreg : RegularAt R δ R.bf R.br) :
    Nonempty (Tail W) := by
  obtain ⟨B,hB,hi⟩ := rigid_inverse R hδ hreg hm b W
  obtain ⟨r, hr, η, hη, ρ, hρ, hlate⟩ := late_capture W hδ.le hl hu hb hm hB hi
  obtain ⟨a,ha⟩ := eventually_atTop.1 hlate
  choose hstart x hx using ha
  have h₀ := hstart a le_rfl
  refine ⟨a,h₀,B,hB,r,hr,η,hη,ρ,hρ,x,hx,?_⟩
  intro t ht
  have hp : 0 < 2 * B := by positivity
  filter_upwards [W.small hδ.le (div_pos ht hp)] with T hb' hT
  exact lt_of_le_of_lt (hx T hT).1.2.2.1 ((lt_div_iff₀' hp).mp (hb' _))

end JainFirst.Unconditional.CompactCompositionCoverage
