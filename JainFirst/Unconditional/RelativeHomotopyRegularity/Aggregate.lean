module

public import JainFirst.Unconditional.RelativeHomotopyRegularity.Original

/-!
# One relative parameter for all original moving comparison problems

The graph, end selection, cylindrical window and weight are common. A
problem records its already selected stage member, direction, the two
opposite comparison families and their selected parameters, and its two
complete original chords. Each problem's geometric input packet contains
the precise native Fredholm, universal-onto, countable-cover and identity
state statements used by Original.lean.

The proof derives a residual regularity set for each actual problem from
those inputs and intersects the countably many sets before choosing one
relative parameter. There is no per-problem choice of a good parameter.
The common parameter has both original Hilbert components and lies in one
ball prescribed before selection. Compact fixed-boundary comparisons are
not asserted by this moving-family statement.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.RelativeHomotopyRegularity

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
  JainFirst.NativeInterface.V2
  JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {V Edge : Type} [Fintype V] [Fintype Edge] [DecidableEq Edge]
  {G : Graph V Edge} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : Edge}
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart Edge)) (Dart Edge → UnitSphere)}
  {hRef : (sphereProductForm (Dart Edge)).Compatible Jref}
  {upper : Finset Edge × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart Edge)) (Dart Edge → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart Edge)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart Edge → Vec3} {Uend : Set (Dart Edge → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a Uend}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a Uend Q)
  (W : NativeCylindricalTestWindow hR) {p : HilbertParameters}

local notation "RD" => JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (RD → R²))
local notation "Λ" => HilbertParameters
local notation "RelativeParameter" => Λ × Λ
local notation "Window" => JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W

/-- One required moving problem, with all selected graph and endpoint
data recorded before the relative perturbation is chosen. -/
structure OriginalMovingProblem where
  stage : Finset Edge
  member : Λ
  forward : Bool
  first : Family G φ edge hRef upper hUpper hR Window stage a
    (retainedData hQ W p stage member) forward
  second : Family G φ edge hRef upper hUpper hR Window stage a
    (retainedData hQ W p stage member) (!forward)
  firstParameter : Λ
  secondParameter : Λ
  input : HamiltonianChord (retainedData hQ W p stage member)
    (movingLowerTrack G edge hRef upper hUpper Window a forward chordStart)
    (upperBrane edge hR stage).support
  output : HamiltonianChord (retainedData hQ W p stage member)
    (movingLowerTrack G edge hRef upper hUpper Window a forward chordStart)
    (upperBrane edge hR stage).support

local notation "Problem" => OriginalMovingProblem hQ W (p := p)

section InputPacket

variable (problem : Problem) (δ : ℝ)
  {J I : Type} (Z : J → Type)
  [∀ j, NormedAddCommGroup (Z j)] [∀ j, NormedSpace ℝ (Z j)]
  [∀ j, ProperSpace (Z j)]
  (charts : ∀ j, OriginalMovingChart hQ W problem.first problem.second
    problem.firstParameter problem.secondParameter δ problem.input problem.output (Z j))
  (selectedChart : I → J)

/-- Exactly the geometric predecessors for one original moving problem.
Regularity of a selected positive-neck fibre is not a field. -/
structure OriginalMovingSelectionInputs where
  fredholm : ∀ i τ c (x : StripW1p δ (charts (selectedChart i)).planes 4),
    x ∈ (charts (selectedChart i)).tube.core →
    (τ, c) ∈ movingNeckNeighborhood (charts (selectedChart i)).centreParameter.1 →
    0 < τ → ∀ u : (ContinuationStrip
        (translatedData
          (Family.family (OriginalMovingProblem.first problem))
          (Family.family (OriginalMovingProblem.second problem))
          (OriginalMovingProblem.firstParameter problem) (OriginalMovingProblem.secondParameter problem) τ c)
        (lowerTrack G edge hRef upper hUpper Window a (OriginalMovingProblem.forward problem) τ)
        (fun _ ↦ BraneData.support (upperBrane edge hR (OriginalMovingProblem.stage problem)))
        (Subtype.val (OriginalMovingProblem.input problem))
        (Subtype.val (OriginalMovingProblem.output problem))),
    (charts (selectedChart i)).physicalMap τ x = u.map →
    (fderiv ℝ (fun q : StripW1p δ (charts (selectedChart i)).planes 4 × ℝ ↦
      (charts (selectedChart i)).sectionMap (q.1, (q.2, c))) (x, τ)).IsFredholm
  totalOnto : ∀ i τ c (x : StripW1p δ (charts (selectedChart i)).planes 4),
    x ∈ (charts (selectedChart i)).tube.core →
    (τ, c) ∈ movingNeckNeighborhood (charts (selectedChart i)).centreParameter.1 →
    0 < τ → ∀ u : (ContinuationStrip
        (translatedData
          (Family.family (OriginalMovingProblem.first problem))
          (Family.family (OriginalMovingProblem.second problem))
          (OriginalMovingProblem.firstParameter problem) (OriginalMovingProblem.secondParameter problem) τ c)
        (lowerTrack G edge hRef upper hUpper Window a (OriginalMovingProblem.forward problem) τ)
        (fun _ ↦ BraneData.support (upperBrane edge hR (OriginalMovingProblem.stage problem)))
        (Subtype.val (OriginalMovingProblem.input problem))
        (Subtype.val (OriginalMovingProblem.output problem))),
    (charts (selectedChart i)).physicalMap τ x = u.map →
    Surjective (fderiv ℝ (charts (selectedChart i)).sectionMap (x, (τ, c)))
  cover : ∀ τ, 0 < τ → ∀ c (u : (ContinuationStrip
      (translatedData
        (Family.family (OriginalMovingProblem.first problem))
        (Family.family (OriginalMovingProblem.second problem))
        (OriginalMovingProblem.firstParameter problem) (OriginalMovingProblem.secondParameter problem) τ c)
      (lowerTrack G edge hRef upper hUpper Window a (OriginalMovingProblem.forward problem) τ)
      (fun _ ↦ BraneData.support (upperBrane edge hR (OriginalMovingProblem.stage problem)))
      (Subtype.val (OriginalMovingProblem.input problem))
      (Subtype.val (OriginalMovingProblem.output problem)))),
    ∃ (i : I) (x : StripW1p δ (charts (selectedChart i)).planes 4),
      x ∈ (charts (selectedChart i)).tube.core ∧
      (τ, c) ∈ movingNeckNeighborhood (charts (selectedChart i)).centreParameter.1 ∧
      (charts (selectedChart i)).physicalMap τ x = u.map
  identity : ∀ c (u : (ContinuationStrip
      (translatedData
        (Family.family (OriginalMovingProblem.first problem))
        (Family.family (OriginalMovingProblem.second problem))
        (OriginalMovingProblem.firstParameter problem) (OriginalMovingProblem.secondParameter problem) 0 c)
      (lowerTrack G edge hRef upper hUpper Window a (OriginalMovingProblem.forward problem) 0)
      (fun _ ↦ BraneData.support (upperBrane edge hR (OriginalMovingProblem.stage problem)))
      (Subtype.val (OriginalMovingProblem.input problem))
      (Subtype.val (OriginalMovingProblem.output problem)))), OriginalMovingIdentityStateRegular
    hQ W problem.first problem.second problem.firstParameter problem.secondParameter
    δ problem.input problem.output Z charts c u

variable [Countable I]

/-- The original input packet implies the actual native residual
regularity statement; residuality is a conclusion, not an input. -/
theorem OriginalMovingSelectionInputs.residual_regular
    (H : OriginalMovingSelectionInputs hQ W problem δ Z charts selectedChart) :
    ∀ᶠ c in residual RelativeParameter, ∀ τ, 0 ≤ τ →
      ∀ u : (ContinuationStrip
          (translatedData
            (Family.family (OriginalMovingProblem.first problem))
            (Family.family (OriginalMovingProblem.second problem))
            (OriginalMovingProblem.firstParameter problem) (OriginalMovingProblem.secondParameter problem) τ c)
          (lowerTrack G edge hRef upper hUpper Window a (OriginalMovingProblem.forward problem) τ)
          (fun _ ↦ BraneData.support (upperBrane edge hR (OriginalMovingProblem.stage problem)))
          (Subtype.val (OriginalMovingProblem.input problem))
          (Subtype.val (OriginalMovingProblem.output problem))), OriginalMovingNativeRegularAt
        hQ W problem.first problem.second problem.firstParameter problem.secondParameter
        δ problem.input problem.output Z charts τ c u :=
  originalMoving_residual_regular hQ W problem.first problem.second
    problem.firstParameter problem.secondParameter δ problem.input problem.output
    Z charts selectedChart H.fredholm H.totalOnto H.cover H.identity

end InputPacket

section CommonSelection

variable {B : Type} [Countable B]
  (problems : B → Problem) (δ : ℝ)
  {J I : B → Type} [∀ β, Countable (I β)]
  (Z : ∀ β, J β → Type)
  [∀ β, ∀ j, NormedAddCommGroup (Z β j)]
  [∀ β, ∀ j, NormedSpace ℝ (Z β j)]
  [∀ β, ∀ j, ProperSpace (Z β j)]
  (charts : ∀ β j, OriginalMovingChart hQ W (problems β).first (problems β).second
    (problems β).firstParameter (problems β).secondParameter
    δ (problems β).input (problems β).output (Z β j))
  (selectedChart : ∀ β, I β → J β)
  (inputs : ∀ β, OriginalMovingSelectionInputs hQ W (problems β)
    δ (Z β) (charts β) (selectedChart β))

/-- Simultaneous regularity of all original moving problems. The indices
may enumerate all stages, both directions and every full ordered chord
pair before selection; the same relative parameter appears everywhere. -/
def AllOriginalMovingProblemsRegular (c : RelativeParameter) : Prop :=
  ∀ β τ, 0 ≤ τ → ∀ u : (ContinuationStrip
      (translatedData
        (Family.family (OriginalMovingProblem.first (problems β)))
        (Family.family (OriginalMovingProblem.second (problems β)))
        (OriginalMovingProblem.firstParameter (problems β)) (OriginalMovingProblem.secondParameter (problems β)) τ c)
      (lowerTrack G edge hRef upper hUpper Window a (OriginalMovingProblem.forward (problems β)) τ)
      (fun _ ↦ BraneData.support (upperBrane edge hR (OriginalMovingProblem.stage (problems β))))
      (Subtype.val (OriginalMovingProblem.input (problems β)))
      (Subtype.val (OriginalMovingProblem.output (problems β)))), OriginalMovingNativeRegularAt
    hQ W (problems β).first (problems β).second
    (problems β).firstParameter (problems β).secondParameter
    δ (problems β).input (problems β).output (Z β) (charts β) τ c u

include inputs in
/-- The original geometric input packets imply one residual set of
parameters working for all the original graph problems simultaneously. -/
theorem originalMoving_residual_all_problems :
    ∀ᶠ c in residual RelativeParameter,
      AllOriginalMovingProblemsRegular hQ W problems δ Z charts c := by
  have hEach (β : B) : ∀ᶠ c in residual RelativeParameter, ∀ τ, 0 ≤ τ →
      ∀ u : (ContinuationStrip
          (translatedData
            (Family.family (OriginalMovingProblem.first (problems β)))
            (Family.family (OriginalMovingProblem.second (problems β)))
            (OriginalMovingProblem.firstParameter (problems β)) (OriginalMovingProblem.secondParameter (problems β)) τ c)
          (lowerTrack G edge hRef upper hUpper Window a (OriginalMovingProblem.forward (problems β)) τ)
          (fun _ ↦ BraneData.support (upperBrane edge hR (OriginalMovingProblem.stage (problems β))))
          (Subtype.val (OriginalMovingProblem.input (problems β)))
          (Subtype.val (OriginalMovingProblem.output (problems β)))), OriginalMovingNativeRegularAt
        hQ W (problems β).first (problems β).second
        (problems β).firstParameter (problems β).secondParameter
        δ (problems β).input (problems β).output (Z β) (charts β) τ c u :=
    OriginalMovingSelectionInputs.residual_regular hQ W (problems β) δ
      (Z β) (charts β) (selectedChart β) (inputs β)
  exact (JainFirst.dense_residual_forall hEach).1

include inputs in
/-- One common relative parameter can be selected in a prescribed open
set for all retained stages, directions and full chord pairs in the
supplied countable problem family. No member or endpoint is reselected. -/
theorem originalMoving_exists_commonRegularParameter_mem_open
    {Vparam : Set RelativeParameter} (hV : IsOpen Vparam) (hne : Vparam.Nonempty) :
    ∃ c ∈ Vparam, AllOriginalMovingProblemsRegular hQ W problems δ Z charts c := by
  have hResidual := originalMoving_residual_all_problems
    hQ W problems δ Z charts selectedChart inputs
  obtain ⟨c, hc, hmem⟩ := (dense_of_mem_residual hResidual).exists_mem_open hV hne
  exact ⟨c, hmem, hc⟩

include inputs in
/-- The single common parameter lies in one ball fixed before all-neck
curvature estimates and before the simultaneous regularity selection. -/
theorem originalMoving_exists_commonRegularParameter_mem_ball
    (c₀ : RelativeParameter) {r : ℝ} (hr : 0 < r) :
    ∃ c ∈ Metric.ball c₀ r,
      AllOriginalMovingProblemsRegular hQ W problems δ Z charts c :=
  originalMoving_exists_commonRegularParameter_mem_open
    hQ W problems δ Z charts selectedChart inputs
    Metric.isOpen_ball ⟨c₀, Metric.mem_ball_self hr⟩

end CommonSelection

end JainFirst.Unconditional.RelativeHomotopyRegularity
