module

public import JainFirst.Unconditional.EquationPassage.Upgrade
public import JainFirst.Pairwise.OrdinaryStageSmallEnergy
public import JainFirst.GraphNativeStripConcentration
public import JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Floer.V4.PairExistence.RoundGraphBoundaryAdaptedChart
import all JainFirst.NativeInterface.V2.Application

/-!
# Equation passage for every member of the ordinary-stage class

The actual vertex brane and stage branes are compact Lagrangian embeddings (`graphBranes_valid`,
`nativeStageBrane_valid`), the sphere-product inclusion is an isometric immersion, and the
small-energy estimate (`ordinaryStageFamily_exists_smallEnergy_strip`, node `small-energy`) gives one
threshold `δ₀` and one constant `C` for all stages of the same member. The general theorem
`equationPassageAt_of_smallEnergy` then gives the action with threshold `δ₀ / 2`.

`stageEquationPassageAt` is the same statement for any strip datum of a stage pair, with the branes
given up to equality; the consumer fit uses it for the pair data of a native geometry equal to `P.data s`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.EquationPassage

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.StripCompactness
  JainFirst.Unconditional.OrdinaryStage NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "Mₛ" => Dt → UnitSphere
local notation "σ" => sphereProductForm Dt
local notation "B" => graphBranes G φ Floer.V2.Label.vertex
local notation "Cₛ" s => nativeStageBrane s

include φ in
/-- **Equation passage at one stage pair.** For every strip datum of the pair `(G.vertexConstraint,
edgeStage s)` (branes given up to equality) with the small-energy estimate of threshold `δ₀`, the
statement `EquationPassageAt` holds with threshold `δ₀ / 2`. -/
theorem stageEquationPassageAt (s : Finset E) {A : StripData σ} {L₀ L₁ : Set Mₛ}
    (hL₀ : L₀ = G.vertexConstraint) (hL₁ : L₁ = edgeStage s) {δ₀ C : ℝ} (hδ₀ : 0 < δ₀)
    (hC : 0 ≤ C) (hsmall : SmallEnergyGradient A L₀ L₁ (sphereProductInclusion Dt) δ₀ C) :
    EquationPassageAt A L₀ L₁ (δ₀ / 2) := by
  let : (B).model.Boundaryless := graphBrane_model_boundaryless G φ Floer.V2.Label.vertex
  let : CompactSpace (B).carrier := by dsimp [graphBranes]; infer_instance
  let : IsManifold (B).model ∞ (B).carrier :=
    (JainFirst.Floer.V4.graphBranes_valid G φ Floer.V2.Label.vertex).1
  let : (Cₛ s).model.Boundaryless := by change (nativeStageModel s).Boundaryless; infer_instance
  let : CompactSpace (Cₛ s).carrier := by change CompactSpace (NativeStageCarrier s); infer_instance
  let : IsManifold (Cₛ s).model ∞ (Cₛ s).carrier := (nativeStageBrane_valid s).1
  exact equationPassageAt_of_smallEnergy (sphereProductForm_isSymplectic Dt)
    (sphereProductInclusion_isometry Dt) (sphereProductInclusion_isImmersion Dt)
    (JainFirst.Floer.V4.graphBranes_valid G φ Floer.V2.Label.vertex).2.1
    (nativeStageBrane_valid s).2.1
    (hL₀.trans (range_vertexBraneParam G φ).symm) (hL₁.trans (range_nativeStageParam s).symm)
    hδ₀ hC hsmall

/-- The small-energy estimate of a member, in the shape `SmallEnergyGradient`, with one threshold and
one constant for all stages. -/
theorem member_smallEnergyGradient {a : Dt → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) :
    ∃ δ₀ > 0, ∃ C ≥ 0, ∀ s : Finset E,
      SmallEnergyGradient (P.data s) G.vertexConstraint (edgeStage s) (sphereProductInclusion Dt)
        δ₀ C := by
  obtain ⟨δ₀, hδ₀, C, hC, h⟩ := ordinaryStageFamily_exists_smallEnergy_strip G φ P
  exact ⟨δ₀, hδ₀, C, hC, fun s x y u z r hz hr hr4 hm ↦ (h s x y u hz hr hr4 hm).1⟩

/-- The same, with the threshold made explicit: for every member, `EquationPassageAt` holds at every
stage pair with one common threshold. -/
theorem member_equationPassageAt {a : Dt → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) :
    ∃ δ > 0, ∀ s : Finset E,
      EquationPassageAt (P.data s) G.vertexConstraint (edgeStage s) δ := by
  obtain ⟨δ₀, hδ₀, C, hC, hsmall⟩ := member_smallEnergyGradient G φ P
  exact ⟨δ₀ / 2, half_pos hδ₀, fun s ↦ stageEquationPassageAt G φ s rfl rfl hδ₀ hC (hsmall s)⟩

end JainFirst.Unconditional.EquationPassage
