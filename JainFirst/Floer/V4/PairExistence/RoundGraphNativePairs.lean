module

public import JainFirst.Floer.V4.PairExistence.RoundGraphPairs
public import JainFirst.Floer.V4.PairExistence.GraphLagrangians
public import JainFirst.Floer.V4.PairExistence.PairEndpointAdapter
public import JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.V4.PairExistence.PairExistence
import all JainFirst.Floer.V4.Cards.GeneratorsNondegenerate

/-!
# Native nondegeneracy of the chosen round graph pairs

The original native brane presentations and the selected dart-product chords
use the same parameter maps and model spaces. The native tangent-complement
criterion therefore holds for the very pair family that supplies the chord bases.
-/

public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold ENNReal

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V4

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "DartForm" => sphereProductForm (Dart E)
local notation "B" => NativeInterface.V2.graphBranes G φ

private theorem graphBranes_nondegenerate_iff
    (P : StripData DartForm) (X Y : V2.Label) :
    NondegenerateChordEndpoints (I₀ := (B X).model) (I₁ := (B Y).model) P
        (B X).embedding (B Y).embedding ↔
      NondegenerateChordEndpoints
        (I₀ := V5.braneModel V E X) (I₁ := V5.braneModel V E Y) P
        (decoratedBraneParam G φ X) (decoratedBraneParam G φ Y) := by
  cases X <;> cases Y <;> rfl

private theorem graphBranes_half_dimension (X : V2.Label) :
    2 * Module.finrank ℝ (B X).modelSpace =
      Module.finrank ℝ (Dart E → EuclideanSpace ℝ (Fin 2)) := by
  have h := decoratedBraneParam_half_dimension G φ X
  cases X <;> exact h

/-- The chosen round pair has native smooth nondegeneracy on the exact original
graph-brane presentations, including the actual linearized Hamiltonian flow. -/
theorem roundGraphPairData_nativeNondegenerate (X Y : Option V2.Label) :
    NativeInterface.V2.NondegeneratePair
      (I₀ := (B (V2.decoration X)).model)
      (I₁ := (B (V2.decoration Y)).model)
      (roundGraphPairData G φ X Y)
      (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
      (B (V2.decoration X)).embedding (B (V2.decoration Y)).embedding
      (chordFlow (roundGraphPairData G φ X Y) 0) := by
  have hX := graphBranes_half_dimension G φ (V2.decoration X)
  have hY := graphBranes_half_dimension G φ (V2.decoration Y)
  refine nondegeneratePair_chordFlow _ _ _ _
    (graphLagrangianObligation G φ (V2.decoration X))
    (graphLagrangianObligation G φ (V2.decoration Y)) (by omega) ?_
  exact (graphBranes_nondegenerate_iff G φ _ _ _).2 (roundGraphPairData_nondegenerate G φ X Y)

/-- The complete native pair acceptance holds on a disjoint selected pair. Its
actual empty chord bases make every end and strip clause vacuous. -/
theorem roundGraphPairData_disjointPairRegularity (X Y : Option V2.Label)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : NativeInterface.AdmissibleExponent p)
    {δ : ℝ} (hδ : 0 < δ)
    (hdis : ¬ (V2.decoratedLabels G X ∩ V2.decoratedLabels G Y).Nonempty) :
    NativeInterface.V2.PairRegularityAcceptance (roundGraphPairData G φ X Y)
      (L₀ := V2.decoratedLabels G X) (L₁ := V2.decoratedLabels G Y)
      (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
      (B (V2.decoration X)) (B (V2.decoration Y)) p δ
      (chordFlow (roundGraphPairData G φ X Y) 0) (fun _ ↦ 1) := by
  let := roundGraphPairData_isEmpty G φ X Y hdis
  exact ⟨hp, hδ, graphBranes_valid G φ (V2.decoration X),
    graphBranes_valid G φ (V2.decoration Y),
    NativeInterface.V2.graphBranes_support G φ (V2.decoration X),
    NativeInterface.V2.graphBranes_support G φ (V2.decoration Y),
    roundGraphPairData_nativeNondegenerate G φ X Y, fun g ↦ isEmptyElim g,
    fun g ↦ isEmptyElim g, fun g ↦ isEmptyElim g, fun g ↦ isEmptyElim g⟩

end JainFirst.Floer.V4
