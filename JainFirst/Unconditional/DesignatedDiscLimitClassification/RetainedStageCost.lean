module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.NativeBubbleMass
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage
public import JainFirst.Pairwise.GraphVertexNativeEnergy
public import JainFirst.Pairwise.GraphStageNativeMaslov
public import JainFirst.Floer.GraphStageDiscEnergy
public import JainFirst.Floer.GraphStageSphereArea
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage
import all JainFirst.Unconditional.NativeRetainedUnaryGeometry.Core

/-! Split exact original selected stage bubble-limit inputs from the final pruning. -/

@[expose] public noncomputable section

open Function Filter Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedStageCost

open Floer Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Pairwise
open JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2850000
set_option synthInstance.maxHeartbeats 200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)
  {s : Finset E}

local notation "D" => geometry G φ P s
local notation "X" => (![none,some s] : Fin 2 → Option (Finset E))
local notation "J" => boundaryStructure (E := E)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Ω" => sphereProductForm (Dart E)

theorem stage_actual_bubble_cost
    {input output : mixedStageChord G (P.data s) s}
    {u : ℕ → (D).Configurations X (unaryInputs D none (some s) input) output}
    {B : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J X (unaryInputs D none (some s) input) output u B)
    (hNoOne : ∀ v, ((B.val.component v).ends D J).length ≠ 1)
    (hBubble : (nativeBubbleVertices B).Nonempty) :
    2 * Real.pi ≤ nativeBubbleMass B ∧
    (nativeBubbleMass B ≤ 2 * Real.pi →
      ∃ (vDisc : Fin (B.val.edges+1)) (k : Option (Finset E))
        (d : HolomorphicDisc Iₛ (mixedStageLabels G k) (J k)),
        B.val.component vDisc = .disc k d ∧
        boundaryMaslov G φ k d.val.relClass = 2 ∧
        (k = none ∨ k = some s) ∧
        ∀ v, v ≠ vDisc → v ∈ nativeBubbleVertices B → NativeConstantComponent (B.val.component v)) := by
  classical
  have hJ (k : Option (Finset E)) : (Ω).Tames (J k) :=
    (Native.Slice.Block.productStructure_compatible (Dart E)).tames
  let μ := boundaryMaslov G φ
  have hDiscGap (k : Option (Finset E)) (hk : k = X 0 ∨ k = X 1)
      (d : HolomorphicDisc Iₛ (mixedStageLabels G k) (J k)) (hn : d.val.Nonconstant) :
      2 * Real.pi ≤ d.val.area Ω := by
    rcases hk with rfl | rfl
    · exact JainFirst.Pairwise.GraphCoefficients.graphVertexDisc_two_pi_le_area_of_tame G φ (hJ _) d hn
    · exact graphStageDisc_two_pi_le_area_of_tame s (hJ _) d hn
  have hSphereGap (Q : SmoothAlmostComplexStructure Iₛ (Dart E → UnitSphere)) (hQ : (Ω).Tames Q)
      (sph : HolomorphicSphere Q) (hn : ∃ p q,sph.val p ≠ sph.val q) :
      2 * Real.pi < sph.area Ω :=
    (by linarith [Real.pi_pos] : 2 * Real.pi < 4 * Real.pi).trans_le
      (graphStageSphere_four_pi_le_area_of_tame hQ sph hn)
  obtain ⟨hCost,hOne⟩ := native_first_bubble_mass_unique_disc h hNoOne hBubble hJ
    (by positivity : 0 < 2 * Real.pi) hDiscGap hSphereGap
  refine ⟨hCost,fun hMass ↦ ?_⟩
  obtain ⟨vDisc,k,d,hd,_,hdArea,hOther⟩ := hOne hMass
  have hLbl := native_disc_bubble_label_is_literal_side h vDisc k d hd
  have hMaslov : μ k d.val.relClass = 2 := by
    rcases hLbl with rfl | rfl
    · exact (JainFirst.Pairwise.GraphCoefficients.graphVertexDisc_area_eq_two_pi_iff G φ d.val).1 hdArea
    · exact (NativeGraphStage.disc_maslov_two_iff_area_two_pi G φ s d.val).2 hdArea
  exact ⟨vDisc,k,d,hd,hMaslov,hLbl,hOther⟩

end JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedStageCost

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedStageCost.stage_actual_bubble_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedStageCost.stage_actual_bubble_cost
