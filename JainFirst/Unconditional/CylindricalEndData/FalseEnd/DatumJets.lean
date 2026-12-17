module

public import JainFirst.Unconditional.CylindricalEndData.FalseEnd.Interfaces
public import JainFirst.Unconditional.SelectedEndJets.Main
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.StageBraneGeometry

/-!
# Package E': end jets of a datum at any stage (agent `fer`)

Copies of `SelectedWeight.stageWeight_endDecay` (`SelectedWeight/ConsumerFit.lean:83`) and
`SelectedEndJets.strip_tail_allOrders`, `pairEndJets_of_heightStage` (`SelectedEndJets/Main.lean:85, :157`) with the
member `P` and its fields `height`, `ends_round`, `axes_generic` replaced by an arbitrary datum `A` with the height
Hamiltonian, round chord ends at every stage and generic axes; no stage restriction. Result:
`datumEndJets : DatumEndJets G φ`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CylindricalEndData.FalseEnd

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Wb" => BoundaryCoordinates (Module.finrank ℝ (V → Fin 3 → ℝ))
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "ι" => sphereProductInclusion D
local notation "Width" => Icc (0 : ℝ) 1
local notation "Sq" => Set.prod (univ : Set ℝ) Width
local notation "tail" b => (ite (b = true) (atBot : Filter ℝ) atTop)
local notation "v" u => stripMap (Strip.map (chordFlowStraightenedStrip hσ u))

/-- Copy of `strip_tail_allOrders` for a datum. -/
theorem datum_strip_tail_allOrders {a : D → Vec3} (ha : GenericHeightAxes G φ a) {A : StripData σ}
    (hH : A.hamiltonian = (mixedStageRoundData a).hamiltonian)
    (hRound : ∀ stage : Finset E, MixedStageCompatibleCoreRoundEnds G A stage) {s : Finset E}
    {i o : mixedStageChord G A s} (u : Strip A i o) (out : Bool)
    {ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Wb) Pt Wb ∞}
    (hx : (if out then o else i).val chordStart ∈ ψ.source)
    (hz : ψ ((if out then o else i).val chordStart) = 0) {rate C : ℝ} (hr : 0 < rate)
    (hC : 0 ≤ C)
    (hC1 : ∀ᶠ x in tail out, ∀ t ∈ Width,
      ‖ψ ((v u) (x, t))‖ + ‖fderivWithin ℝ (ψ ∘ (v u)) Sq (x, t)‖ ≤ C * Real.exp (-rate * |x|))
    (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ x in tail out, ∀ t ∈ Width,
      ‖iteratedFDerivWithin ℝ k (ψ ∘ (v u)) Sq (x, t)‖ ≤ B * Real.exp (-rate * |x|) := by
  have hndA := mixedStageCompatibleCore_nondegenerate G φ a hH s
    (genericHeightAxes_nondegenerate G φ ha s)
  let g : mixedStageChord G A s := if out then o else i
  let j₁' := chordFlow A 1 0 ∘ nativeStageParam s
  have hj₀ := hndA.1
  have hj₁ := chordFlowReverse_lagrangianEmbedding A hσ hndA.2.1 1
  have h₀ : range (vertexBraneParam G φ) = G.vertexConstraint :=
    graphBranes_support G φ JainFirst.Floer.V2.Label.vertex
  have h₁ : range (nativeStageParam s) = edgeStage s := nativeStageBrane_support s
  have hj₁' : range j₁' = chordFlow A 0 1 ⁻¹' edgeStage s := by
    rw [chordFlowReverse_range A hσ, h₁]
  let u' := chordFlowStraightenedStrip hσ u
  have hlow (x : ℝ) : (v u) (x, 0) ∈ range (vertexBraneParam G φ) := by
    rw [h₀]
    simpa [stripMap, chordParameter] using u'.atLower (stripParameter x)
  have hupp (x : ℝ) : (v u) (x, 1) ∈ range j₁' := by
    rw [hj₁']
    simpa [stripMap, chordParameter] using u'.atUpper (stripParameter x)
  have hus : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) Iₛ ∞ (v u) Sq := by
    rw [← closedStrip_eq_stripProduct]
    exact u'.smooth
  have hcr := mixedStageCompatibleCore_round_tail_cr G a hH (hRound s) u out
  obtain ⟨p₀, hp₀⟩ : g.val chordStart ∈ range (vertexBraneParam G φ) := h₀.symm ▸ g.property.1
  obtain ⟨b, hb⟩ : g.val chordFinish ∈ range (nativeStageParam s) := h₁.symm ▸ g.property.2.1
  have hjb : j₁' b = g.val chordStart := by
    change chordFlow A 1 0 (nativeStageParam s b) = _
    rw [hb, ← chord_eq_flow A (hσ).isNondegenerate g chordFinish,
      show (chordFinish : ℝ) = 1 from rfl, chordFlow_trans A (hσ).isNondegenerate,
      chordFlow_self]
  have hlim := chordFlowStraightened_tendsto_end hσ u out
  exact exists_autonomous_tail_allOrders_exp (hσ).isNondegenerate
    (Native.Slice.Block.productStructure_compatible D).tames hj₀ hj₁ hp₀ hjb hx hz hus out hlim hcr
    hlow hupp hr hC hC1 k

/-- Copy of `stageWeight_endDecay` for a datum and an admissible chord pair. -/
theorem datum_endDecay {A : StripData σ} {s : Finset E} (i o : mixedStageChord G A s) {δ : ℝ}
    (hδ : 0 < δ) (hadm : HeightChordPairAdmissible G φ A s i o δ) :
    ∃ rate : ℝ, 0 < rate ∧ δ < rate ∧
      (∃ ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Wb) Pt Wb ∞,
        i.val chordStart ∈ ψ.source ∧ ψ (i.val chordStart) = 0 ∧
        ∀ u : Strip A i o, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in atTop, ∀ t ∈ Width,
          ‖ψ ((v u) (x, t))‖ + ‖fderivWithin ℝ (ψ ∘ (v u)) Sq (x, t)‖ ≤
            C * Real.exp (-rate * |x|)) ∧
      (∃ ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Wb) Pt Wb ∞,
        o.val chordStart ∈ ψ.source ∧ ψ (o.val chordStart) = 0 ∧
        ∀ u : Strip A i o, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in atBot, ∀ t ∈ Width,
          ‖ψ ((v u) (x, t))‖ + ‖fderivWithin ℝ (ψ ∘ (v u)) Sq (x, t)‖ ≤
            C * Real.exp (-rate * |x|)) := by
  obtain ⟨hi, ho⟩ := hadm
  obtain ⟨γi, hγi, hDi⟩ := hi.2.2
  obtain ⟨γo, hγo, hDo⟩ := ho.2.2
  set rate := (δ + min γi γo) / 2 with hrate
  have hlt : δ < min γi γo := lt_min hγi hγo
  have h₁ : δ < rate := by rw [hrate]; linarith
  have h₂ : rate < min γi γo := by rw [hrate]; linarith
  have hri : rate < γi := h₂.trans_le (min_le_left _ _)
  have hro : rate < γo := h₂.trans_le (min_le_right _ _)
  have hr : 0 < rate := hδ.trans h₁
  refine ⟨rate, hr, h₁, ?_, ?_⟩
  · obtain ⟨ψ, hx, hz, hb⟩ := hDi false
    refine ⟨ψ, hx, hz, fun u ↦ ?_⟩
    obtain ⟨C, hC, hev⟩ := hb o u rate hr hri
    exact ⟨C, hC.le, hev.mono fun _ h t ht ↦ (h t ht).2⟩
  · obtain ⟨ψ, hx, hz, hb⟩ := hDo true
    refine ⟨ψ, hx, hz, fun u ↦ ?_⟩
    obtain ⟨C, hC, hev⟩ := hb i u rate hr hro
    exact ⟨C, hC.le, hev.mono fun _ h t ht ↦ (h t ht).2⟩

/-- **Package E'.** -/
theorem datumEndJets : DatumEndJets G φ := by
  intro a ha A hH hRound s i o δ hδ hadm
  obtain ⟨rate, hr, hδr, ⟨ψi, hxi, hzi, hdi⟩, ⟨ψo, hxo, hzo, hdo⟩⟩ := datum_endDecay G φ i o hδ hadm
  have hcoords (u : Strip A i o) (out : Bool) :
      ∃ ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Wb) Pt Wb ∞,
        (if out then o else i).val chordStart ∈ ψ.source ∧
        ψ ((if out then o else i).val chordStart) = 0 ∧
        ∀ k : ℕ, ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ x t, t ∈ Width →
          (if out then x ≤ -R else R ≤ x) →
          ‖iteratedFDerivWithin ℝ k (ψ ∘ (v u)) Sq (x, t)‖ ≤ C * Real.exp (-rate * |x|) := by
    cases out
    · refine ⟨ψi, hxi, hzi, fun k ↦ ?_⟩
      obtain ⟨C, hC, hev⟩ := hdi u
      obtain ⟨B, hB, hjet⟩ := datum_strip_tail_allOrders G φ ha hH hRound u false hxi hzi hr hC hev k
      obtain ⟨R, hR, hray⟩ := exists_ray_of_eventually false hjet
      exact ⟨B, R, hB, hR, fun x t ht hx ↦ hray x hx t ht⟩
    · refine ⟨ψo, hxo, hzo, fun k ↦ ?_⟩
      obtain ⟨C, hC, hev⟩ := hdo u
      obtain ⟨B, hB, hjet⟩ := datum_strip_tail_allOrders G φ ha hH hRound u true hxo hzo hr hC hev k
      obtain ⟨R, hR, hray⟩ := exists_ray_of_eventually true hjet
      exact ⟨B, R, hB, hR, fun x t ht hx ↦ hray x hx t ht⟩
  exact ⟨rate, hδr, fun u ↦ exists_ambientChordJets_of_chordFlow_coordinates (W := Wb) hσ u ι
    (sphereProductInclusion_contMDiff D) rate hr (hcoords u)⟩

end JainFirst.Unconditional.CylindricalEndData.FalseEnd
