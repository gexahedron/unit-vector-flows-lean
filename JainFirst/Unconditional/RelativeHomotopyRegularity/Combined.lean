module

public import JainFirst.Unconditional.RelativeHomotopyRegularity.Compact
public import JainFirst.Unconditional.RelativeHomotopyRegularity.Aggregate
import Mathlib.Topology.Baire.BaireMeasurable

/-!
# One choice for the original compact and moving relative homotopies

The compact problems retain their literal single Hilbert parameter; the
moving problems retain their literal pair. We first derive residual
regularity for every compact problem and intersect these conditions. The
continuous open first projection pulls this residual set back to the
moving parameter pair. Only after intersecting it with moving regularity
do we choose one pair in the prescribed open set or ball.

The compact family may vary over original sphere products, embedded
boundary manifolds, full chords, selected comparison members and weights.
All those data are fixed before selection. Its input packet contains
exact Fredholm, total-onto, chart-cover and identity-state statements;
neither residuality nor a previously chosen regular parameter is an input.
The conclusion covers the supplied countable compact and moving families.
Their complete enumeration remains the original chart-cover attachment.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.RelativeHomotopyRegularity

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
  JainFirst.NativeInterface.V2
  JainFirst.Pairwise
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.ContinuationData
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

private local instance combinedTargetManifold (Edge : Type) [Fintype Edge] :
    IsManifold (sphereProductModel (Dart Edge)) ∞ (Dart Edge → UnitSphere) :=
  TauCeti.instIsManifoldPi
    (I := fun _ : Dart Edge ↦ 𝓡 2) (M := fun _ : Dart Edge ↦ UnitSphere)

private local instance combinedStateNormedSpace
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ E) :
    NormedSpace ℝ (StripW1p δ planes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p δ planes 4)

local notation "Λ" => HilbertParameters

section CompactPacket

variable {Edge : Type} [Fintype Edge]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {A B : StripData (sphereProductForm (Dart Edge))}
  (Qfirst : CompactContinuationFamily (E := Edge) A B)
  (Qsecond : CompactContinuationFamily (E := Edge) B A)
  (bfirst bsecond : Λ)
  (j₀ : SmoothEmbedding I₀ (sphereProductModel (Dart Edge)) ∞ N₀ (Dart Edge → UnitSphere))
  (j₁ : SmoothEmbedding I₁ (sphereProductModel (Dart Edge)) ∞ N₁ (Dart Edge → UnitSphere))
  (δ : ℝ) (input output : HamiltonianChord A (range j₀) (range j₁))
  {J I : Type} (Z : J → Type)
  [∀ j, NormedAddCommGroup (Z j)] [∀ j, NormedSpace ℝ (Z j)]
  [∀ j, ProperSpace (Z j)]
  (charts : ∀ j, OriginalCompactChart Qfirst Qsecond bfirst bsecond
    j₀ j₁ δ input output (Z j))
  (selectedChart : I → J)

/-- The precise geometric predecessors for one original compact problem.
The selected positive-neck regularity conclusion is not a field. -/
structure OriginalCompactSelectionInputs where
  fredholm : ∀ i τ c (x : StripW1p δ (charts (selectedChart i)).planes 4),
    x ∈ (charts (selectedChart i)).tube.core →
    (τ, c) ∈ compactNeckNeighborhood (charts (selectedChart i)).centreParameter.1 →
    0 < τ → ∀ u : (ContinuationStrip (selectedCompactRelativeData Qfirst Qsecond bfirst bsecond (τ) (c))
        (fun _ ↦ range j₀) (fun _ ↦ range j₁)
        (Subtype.val input) (Subtype.val output)),
    (charts (selectedChart i)).physicalMap x = u.map →
    (fderiv ℝ (fun q : StripW1p δ (charts (selectedChart i)).planes 4 × ℝ ↦
      (charts (selectedChart i)).sectionMap (q.1, (q.2, c))) (x, τ)).IsFredholm
  totalOnto : ∀ i τ c (x : StripW1p δ (charts (selectedChart i)).planes 4),
    x ∈ (charts (selectedChart i)).tube.core →
    (τ, c) ∈ compactNeckNeighborhood (charts (selectedChart i)).centreParameter.1 →
    0 < τ → ∀ u : (ContinuationStrip (selectedCompactRelativeData Qfirst Qsecond bfirst bsecond (τ) (c))
        (fun _ ↦ range j₀) (fun _ ↦ range j₁)
        (Subtype.val input) (Subtype.val output)),
    (charts (selectedChart i)).physicalMap x = u.map →
    Surjective (fderiv ℝ (charts (selectedChart i)).sectionMap (x, (τ, c)))
  cover : ∀ τ, 0 < τ → ∀ c (u : (ContinuationStrip (selectedCompactRelativeData Qfirst Qsecond bfirst bsecond (τ) (c))
        (fun _ ↦ range j₀) (fun _ ↦ range j₁)
        (Subtype.val input) (Subtype.val output))),
    ∃ (i : I) (x : StripW1p δ (charts (selectedChart i)).planes 4),
      x ∈ (charts (selectedChart i)).tube.core ∧
      (τ, c) ∈ compactNeckNeighborhood (charts (selectedChart i)).centreParameter.1 ∧
      (charts (selectedChart i)).physicalMap x = u.map
  identity : ∀ c (u : (ContinuationStrip (selectedCompactRelativeData Qfirst Qsecond bfirst bsecond (0) (c))
        (fun _ ↦ range j₀) (fun _ ↦ range j₁)
        (Subtype.val input) (Subtype.val output))), OriginalCompactIdentityStateRegular
    Qfirst Qsecond bfirst bsecond j₀ j₁ δ input output Z charts c u

variable [Countable I]

/-- The compact packet implies residual native regularity of its literal
one-component relative family, including the separate identity face. -/
theorem OriginalCompactSelectionInputs.residual_regular
    (H : OriginalCompactSelectionInputs Qfirst Qsecond bfirst bsecond
      j₀ j₁ δ input output Z charts selectedChart) :
    ∀ᶠ c in residual Λ, ∀ τ, 0 ≤ τ → ∀ u : (ContinuationStrip (selectedCompactRelativeData Qfirst Qsecond bfirst bsecond (τ) (c))
        (fun _ ↦ range j₀) (fun _ ↦ range j₁)
        (Subtype.val input) (Subtype.val output)),
      OriginalCompactNativeRegularAt Qfirst Qsecond bfirst bsecond
        j₀ j₁ δ input output Z charts τ c u :=
  originalCompact_residual_regular Qfirst Qsecond bfirst bsecond
    j₀ j₁ δ input output Z charts selectedChart
    H.fredholm H.totalOnto H.cover H.identity

end CompactPacket

section IndexedCompact

variable {CIdx : Type} [Countable CIdx]
  {CEdge : CIdx → Type} [∀ β, Fintype (CEdge β)]
  {CB₀ CB₁ CH₀ CH₁ CN₀ CN₁ : CIdx → Type}
  [∀ β, NormedAddCommGroup (CB₀ β)] [∀ β, NormedSpace ℝ (CB₀ β)]
  [∀ β, FiniteDimensional ℝ (CB₀ β)]
  [∀ β, NormedAddCommGroup (CB₁ β)] [∀ β, NormedSpace ℝ (CB₁ β)]
  [∀ β, FiniteDimensional ℝ (CB₁ β)]
  [∀ β, TopologicalSpace (CH₀ β)]
  {CI₀ : ∀ β, ModelWithCorners ℝ (CB₀ β) (CH₀ β)} [∀ β, (CI₀ β).Boundaryless]
  [∀ β, TopologicalSpace (CH₁ β)]
  {CI₁ : ∀ β, ModelWithCorners ℝ (CB₁ β) (CH₁ β)} [∀ β, (CI₁ β).Boundaryless]
  [∀ β, TopologicalSpace (CN₀ β)] [∀ β, ChartedSpace (CH₀ β) (CN₀ β)]
  [∀ β, IsManifold (CI₀ β) ∞ (CN₀ β)]
  [∀ β, TopologicalSpace (CN₁ β)] [∀ β, ChartedSpace (CH₁ β) (CN₁ β)]
  [∀ β, IsManifold (CI₁ β) ∞ (CN₁ β)]
  {Ac Bc : ∀ β, StripData (sphereProductForm (Dart (CEdge β)))}
  (Qcf : ∀ β, CompactContinuationFamily (E := CEdge β) (Ac β) (Bc β))
  (Qcr : ∀ β, CompactContinuationFamily (E := CEdge β) (Bc β) (Ac β))
  (bcf bcr : CIdx → Λ)
  (cj₀ : ∀ β, SmoothEmbedding (CI₀ β) (sphereProductModel (Dart (CEdge β)))
    ∞ (CN₀ β) (Dart (CEdge β) → UnitSphere))
  (cj₁ : ∀ β, SmoothEmbedding (CI₁ β) (sphereProductModel (Dart (CEdge β)))
    ∞ (CN₁ β) (Dart (CEdge β) → UnitSphere))
  (δc : CIdx → ℝ)
  (cinput coutput : ∀ β, HamiltonianChord (Ac β) (range (cj₀ β)) (range (cj₁ β)))
  {CJ CI : CIdx → Type} [∀ β, Countable (CI β)]
  (CZ : ∀ β, CJ β → Type)
  [∀ β, ∀ j, NormedAddCommGroup (CZ β j)]
  [∀ β, ∀ j, NormedSpace ℝ (CZ β j)] [∀ β, ∀ j, ProperSpace (CZ β j)]
  (ccharts : ∀ β j, OriginalCompactChart (Qcf β) (Qcr β) (bcf β) (bcr β)
    (cj₀ β) (cj₁ β) (δc β) (cinput β) (coutput β) (CZ β j))
  (cselected : ∀ β, CI β → CJ β)
  (cinputs : ∀ β, OriginalCompactSelectionInputs (Qcf β) (Qcr β) (bcf β) (bcr β)
    (cj₀ β) (cj₁ β) (δc β) (cinput β) (coutput β) (CZ β) (ccharts β) (cselected β))

/-- All supplied original compact problems use the same Hilbert
parameter. Sphere products, boundaries and complete endpoints stay fixed. -/
def AllOriginalCompactProblemsRegular (c : Λ) : Prop :=
  ∀ β τ, 0 ≤ τ → ∀ u : (ContinuationStrip
        (selectedCompactRelativeData (Qcf (β)) (Qcr (β)) (bcf (β)) (bcr (β)) (τ) (c))
        (fun _ ↦ range (cj₀ (β))) (fun _ ↦ range (cj₁ (β)))
        (Subtype.val (cinput (β))) (Subtype.val (coutput (β)))),
    OriginalCompactNativeRegularAt (Qcf β) (Qcr β) (bcf β) (bcr β)
      (cj₀ β) (cj₁ β) (δc β) (cinput β) (coutput β) (CZ β) (ccharts β) τ c u

local notation "CompactGood" => AllOriginalCompactProblemsRegular
  Qcf Qcr bcf bcr cj₀ cj₁ δc cinput coutput CZ ccharts

include cinputs in
/-- Derive and intersect every compact problem's residual condition
before making any parameter choice. -/
theorem originalCompact_residual_all_problems :
    ∀ᶠ c in residual Λ, CompactGood c := by
  have hEach (β : CIdx) : ∀ᶠ c in residual Λ, ∀ τ, 0 ≤ τ →
      ∀ u : (ContinuationStrip
        (selectedCompactRelativeData (Qcf (β)) (Qcr (β)) (bcf (β)) (bcr (β)) (τ) (c))
        (fun _ ↦ range (cj₀ (β))) (fun _ ↦ range (cj₁ (β)))
        (Subtype.val (cinput (β))) (Subtype.val (coutput (β)))),
        OriginalCompactNativeRegularAt (Qcf β) (Qcr β) (bcf β) (bcr β)
          (cj₀ β) (cj₁ β) (δc β) (cinput β) (coutput β) (CZ β) (ccharts β) τ c u :=
    OriginalCompactSelectionInputs.residual_regular (Qcf β) (Qcr β) (bcf β) (bcr β)
      (cj₀ β) (cj₁ β) (δc β) (cinput β) (coutput β) (CZ β) (ccharts β)
      (cselected β) (cinputs β)
  exact (JainFirst.dense_residual_forall hEach).1

section WithMoving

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
  (W : NativeCylindricalTestWindow hR) {p : Λ}
  {MIdx : Type} [Countable MIdx]
  (mproblems : MIdx → OriginalMovingProblem hQ W (p := p)) (δm : ℝ)
  {MJ MI : MIdx → Type} [∀ β, Countable (MI β)]
  (MZ : ∀ β, MJ β → Type)
  [∀ β, ∀ j, NormedAddCommGroup (MZ β j)]
  [∀ β, ∀ j, NormedSpace ℝ (MZ β j)] [∀ β, ∀ j, ProperSpace (MZ β j)]
  (mcharts : ∀ β j, OriginalMovingChart hQ W (mproblems β).first (mproblems β).second
    (mproblems β).firstParameter (mproblems β).secondParameter
    δm (mproblems β).input (mproblems β).output (MZ β j))
  (mselected : ∀ β, MI β → MJ β)
  (minputs : ∀ β, OriginalMovingSelectionInputs hQ W (mproblems β)
    δm (MZ β) (mcharts β) (mselected β))

local notation "MovingGood" =>
  AllOriginalMovingProblemsRegular hQ W mproblems δm MZ mcharts

include cinputs minputs in
/-- Pull compact residuality back by the continuous open first projection
and intersect it with the original moving residuality. One pair, not an
independent parameter per problem, will satisfy every required condition. -/
theorem originalRelative_residual_all_problems :
    ∀ᶠ c in residual (Λ × Λ), CompactGood c.1 ∧ MovingGood c := by
  have hc := originalCompact_residual_all_problems
    Qcf Qcr bcf bcr cj₀ cj₁ δc cinput coutput CZ ccharts cselected cinputs
  have hp : Tendsto (Prod.fst : Λ × Λ → Λ) (residual (Λ × Λ)) (residual Λ) :=
    tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst
  have hm := originalMoving_residual_all_problems
    hQ W mproblems δm MZ mcharts mselected minputs
  filter_upwards [hp.eventually hc, hm] with c hCompact hMoving
  exact ⟨hCompact, hMoving⟩

include cinputs minputs in
/-- Choose one common pair in a prescribed nonempty open set after all
compact and moving conditions have been imposed simultaneously. -/
theorem originalRelative_exists_commonRegularParameter_mem_open
    {U : Set (Λ × Λ)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ c ∈ U, CompactGood c.1 ∧ MovingGood c := by
  have hResidual := originalRelative_residual_all_problems
    Qcf Qcr bcf bcr cj₀ cj₁ δc cinput coutput CZ ccharts cselected cinputs
    hQ W mproblems δm MZ mcharts mselected minputs
  obtain ⟨c, hc, hmem⟩ := (dense_of_mem_residual hResidual).exists_mem_open hU hne
  exact ⟨c, hmem, hc⟩

include cinputs minputs in
/-- The single pair lies in the ball prescribed before selection. Every
compact equation uses exactly its first component; both moving components
retain their original interpretation. -/
theorem originalRelative_exists_commonRegularParameter_mem_ball
    (c₀ : Λ × Λ) {r : ℝ} (hr : 0 < r) :
    ∃ c ∈ Metric.ball c₀ r, CompactGood c.1 ∧ MovingGood c :=
  originalRelative_exists_commonRegularParameter_mem_open
    Qcf Qcr bcf bcr cj₀ cj₁ δc cinput coutput CZ ccharts cselected cinputs
    hQ W mproblems δm MZ mcharts mselected minputs
    Metric.isOpen_ball ⟨c₀, Metric.mem_ball_self hr⟩

end WithMoving
end IndexedCompact

end JainFirst.Unconditional.RelativeHomotopyRegularity
