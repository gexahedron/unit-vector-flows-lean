module

public import JainFirst.Unconditional.ContinuationActualIndex.ActualOriginalTubeFrameIdentity
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmChartData
public import JainFirst.Unconditional.ContinuationActualIndex.ActualHeldCompactClock
public import JainFirst.Unconditional.ContinuationActualIndex.StateExactFrameClock

/-! The finite principal of the original selected continuation chart
has the true compactified compatible extension in that identical fibre. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology ENNReal

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeSelectedContinuationFredholm
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 160000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {D Z : Type} [Fintype D]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Endo" => Fibre →L[ℝ] Fibre
local notation "Base" => CobordismFixedBoundaryFeatures Fibre A
local notation "Feature" => (Point × (ℝ × Base))
local notation "i" => cobordismFixedBoundary_fullAmbientInclusion D

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

local notation "mid" => stripTransportMidpoint
local notation "ωE" => NativeCylindricalEdgeFirst.edgeForm D
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The literal state coefficient is read in the same original physical
frame and compact source clock as the selected compatible principal.
The background type of the actual coefficient chart need not be changed. -/
theorem retainedMovingSection_principal_eq_exactHeldPhysicalPrincipal
    {D₀ : ContinuationData ωE} {Pminus Pplus : StripData ωE} {O K : Set Target}
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
    {lo hi : ChordInterval → Set Target} {input output : C(ChordInterval,Target)}
    (a₀ : HilbertParameters) (u : ContinuationStrip (family.data a₀) lo hi input output)
    {j₀ : SmoothEmbedding I₀ I ∞ N₀ Target} {j₁ : SmoothEmbedding I₁ I ∞ N₁ Target}
    (F : CobordismFixedBoundaryAmbientFrame i (planarGaugePullbackCenter W forward u.map))
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ (planarGaugePullbackCenter W forward u.map) F.matrix)
    (c : C(ChordInterval,ℝ)) (hc : ∀ s, c (stripParameter s) = continuationBoundedLength 1 s)
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube I (M := Target) δ planes)
    {Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := Fibre) 4}
    {L : StripW1p δ planes 4 →L[ℝ] StripLp (E := Fibre) 4}
    (C : ContinuationSectionCoefficients (Z := Z) S family a₀ Ψ L) :
    let v := planarGaugePullbackCenter W forward u.map
    let χ := compactContinuationPhysicalFeature forward c (cobordismFixedBoundaryFeature i v F.matrix)
    ∀ J : C(Square,AlmostComplexStructure Fibre),
    (∀ q, J q =
      (D₀.targetStructure (χ q).1 (u.map q)).transport
        (retainedMovingPhysicalVerticalFrame W forward u.map F q).symm.toLinearEquiv) →
    ContinuousOn ((fun z : Point ↦ (J (stripParameter z.1,chordParameter z.2)).toLinearMap.toContinuousLinearMap)) closedStrip →
    (∀ z ∈ closedStrip, ∀ x ∈ ball (0 : Fibre) S.radius,
      continuationPhysicalReadout W T.smoothReadout (stripMap χ z,x) = i (S.tube (z,x))) →
    EqOn C.statePrincipal ((fun z : Point ↦ (J (stripParameter z.1,chordParameter z.2)).toLinearMap.toContinuousLinearMap)) closedStrip := by
  dsimp only
  intro J hEq hJs hRead
  let v := planarGaugePullbackCenter W forward u.map
  let base := cobordismFixedBoundaryFeature i v F.matrix
  let χ := compactContinuationPhysicalFeature forward c base
  let a (z : Point) : Square := (stripParameter z.1,chordParameter z.2)
  let centre (z : Point) := u.map (a z)
  let e (z : Point) : Fibre ≃L[ℝ] Fibre :=
    retainedMovingPhysicalVerticalFrame W forward u.map F (a z)
  let τ (z : Point) : Point := (χ (a z)).1
  have hCentre (z : Point) (hz : z ∈ openStrip) : S.tube (z,0) = centre z := by
    have hzC := Ioo_subset_Icc_self hz
    exact (retainedMovingPhysicalVerticalFrame_eq_originalTubeFrame_symm W forward u.map F T c S
      z hzC (hRead z hzC)).1
  have hFrame (z : Point) (hz : z ∈ openStrip) :
      (show Fibre ≃L[ℝ] Fibre from (S.tube_frame z 0 (mem_ball_self S.radius_pos)).symm) = e z := by
    have hzC := Ioo_subset_Icc_self hz
    have hh := retainedMovingPhysicalVerticalFrame_eq_originalTubeFrame_symm W forward u.map F T c S
      z hzC (hRead z hzC)
    apply ContinuousLinearEquiv.ext
    funext w
    exact hh.2.1 w
  have hHeld (z : Point) (hz : z ∈ openStrip) :
      D₀.complexStructure.tangentEndomorphism (τ z,centre z) =
        (family.data a₀).complexStructure.tangentEndomorphism (z,centre z) := by
    have hClock : τ z = (continuationBoundedLength 1 z.1,z.2) :=
      compactContinuationPhysicalFeature_clock forward c hc base (Ioo_subset_Icc_self hz)
    rw [hClock]
    exact actualHeldContinuation_structure_at_original_compactClock family a₀ z (centre z)
  have hJRead (z : Point) (_hz : z ∈ openStrip) (w : Fibre) :
      (J (stripParameter z.1,chordParameter z.2)).toLinearMap.toContinuousLinearMap w =
        (e z).symm (D₀.complexStructure.tangentEndomorphism (τ z,centre z) (e z w)) := by
    change (J (a z)) w = _
    rw [hEq (a z), AlmostComplexStructure.transport_apply, ContinuationData.targetStructure_apply]; rfl
  exact C.statePrincipal_eq_exactFrameAndClock
    ((fun z : Point ↦ (J (stripParameter z.1,chordParameter z.2)).toLinearMap.toContinuousLinearMap)) hJs
    centre e τ hCentre hFrame hHeld hJRead

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingSection_principal_eq_exactHeldPhysicalPrincipal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingSection_principal_eq_exactHeldPhysicalPrincipal
