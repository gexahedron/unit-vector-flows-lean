module

public import JainFirst.Floer.V4.PairExistence.RoundGraphReferenceAsymptotics
import all JainFirst.Floer.V4.PairExistence.RoundGraphReferenceTailC1
import all JainFirst.Floer.V4.PairExistence.RoundGraphFrozenCollars
import all JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1
import all JainFirst.Floer.V4.PairExistence.ChordFlowTailCR
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
import all JainFirst.Floer.V4.PairExistence.ChordAutonomousTailJets
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Strip

/-!
# All first and higher jets in the actual centered reference charts

Keep the centered autonomous profile before transforming to ambient
chord charts. This is the profile used to estimate the physical
longitudinal derivative.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 120000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Mₛ" => (Dart E → UnitSphere)
local notation "F" => sphereProductForm (Dart E)
local notation "hσ" => (sphereProductForm_isSymplectic (Dart E))
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) Width
local notation "Fend" b:max => ite (b = true) (atBot : Filter ℝ) atTop
local notation "L" X:max => V2.decoratedLabels G X
local notation "Ref" => roundGraphHeightPairData G φ
local notation "C" P:max X:max Y:max => HamiltonianChord (I := Iₛ) (P X Y) (L X) (L Y)
local notation "Wₑ" X:max => BoundaryCoordinates (Module.finrank ℝ (V5.braneModelSpace V E (V2.decoration X)))
local notation "j" X:max => decoratedBraneParam G φ (V2.decoration X)
local notation "Iᴸ" X:max => V5.braneModel V E (V2.decoration X)
local notation "v" u:max => stripMap (Strip.map (chordFlowStraightenedStrip hσ u))

/-- A single positive rate interval of actual centered, within-strip
derivative estimates is available before choosing the relative family. -/
theorem exists_roundGraphReferencePair_uniform_centeredTailJets :
    ∃ γ > (0 : ℝ), ∀ (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) F),
      (∀ X Y, (pair X Y).hamiltonian = (Ref X Y).hamiltonian) →
      RoundGraphChordGraphNeighborhoods G pair →
      ∀ (X Y : Option V2.Label) (input output : C pair X Y)
        (u : Strip (pair X Y) input output) (rate : ℝ), 0 < rate → rate < γ →
      ∀ out : Bool, ∃ ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Wₑ X) Mₛ (Wₑ X) ∞,
        let a := (if out then output else input).val chordStart
        a ∈ ψ.source ∧ ψ a = 0 ∧ ∀ k : ℕ, ∃ K ≥ (0 : ℝ), ∀ᶠ s in Fend out, ∀ t ∈ Width,
          (v u) (s, t) ∈ ψ.source ∧
          ‖iteratedFDerivWithin ℝ k (ψ ∘ (v u)) closedStrip (s, t)‖ ≤ K * Real.exp (-rate * |s|) := by
  obtain ⟨γ, hγ, hC1⟩ := exists_roundGraphReferencePair_uniform_C1 G φ
  refine ⟨γ, hγ, fun pair hH hRound X Y input output u rate hr hrg out ↦ ?_⟩
  let P := pair X Y
  let j₁' := chordFlow P 1 0 ∘ (j Y)
  have hnd := (decorated_nativeNondegenerate_iff G φ P (V2.decoration X) (V2.decoration Y)).1
    (roundGraphRelativePair_nativeNondegenerate G φ pair hH X Y)
  have hj₀ : (hσ).isNondegenerate.IsLagrangianEmbedding (Iᴸ X) (j X) := hnd.1
  have hj₁ : (hσ).isNondegenerate.IsLagrangianEmbedding (Iᴸ Y) j₁' :=
    chordFlowReverse_lagrangianEmbedding P hσ hnd.2.1 1
  have h₀ : range (j X) = L X := range_decoratedBraneParam G φ (V2.decoration X)
  have h₁ : range (j Y) = L Y := range_decoratedBraneParam G φ (V2.decoration Y)
  have hj₁' : range j₁' = chordFlow P 0 1 ⁻¹' L Y := by
    rw [chordFlowReverse_range P hσ, h₁]
  let u' := chordFlowStraightenedStrip hσ u
  have hlow (s : ℝ) : (v u) (s, 0) ∈ range (j X) := by
    rw [h₀]
    simpa [stripMap, chordParameter] using u'.atLower (stripParameter s)
  have hupp (s : ℝ) : (v u) (s, 1) ∈ range j₁' := by
    rw [hj₁']
    simpa [stripMap, chordParameter] using u'.atUpper (stripParameter s)
  have hus : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) Iₛ ∞ (v u) S := by
    rw [← closedStrip_eq_product]
    exact u'.smooth
  let g : C pair X Y := if out then output else input
  let g₀ : C Ref X Y := referenceChord G φ pair hH X Y g
  obtain ⟨U, hU, hg, hJ⟩ := hRound X Y g
  have hcr := chordFlowStraightened_round_tail_cr P (roundGraphHeightAxes G φ X Y)
    (roundGraphRelativePair_vectorField G φ pair hH X Y) u out hU hg hJ
  obtain ⟨ψ, hψ, hψ₀, hdec⟩ := hC1 X Y g₀ out
  obtain ⟨B, hB, hNear⟩ := hdec pair hH hRound input output u rfl rate hr hrg
  obtain ⟨a, ha⟩ : g.val chordStart ∈ range (j X) := h₀.symm ▸ g.property.1
  obtain ⟨b, hb⟩ : g.val chordFinish ∈ range (j Y) := h₁.symm ▸ g.property.2.1
  have hjb : j₁' b = g.val chordStart := by
    change chordFlow P 1 0 ((j Y) b) = _
    rw [hb, ← chord_eq_flow P (hσ).isNondegenerate g chordFinish,
      show (chordFinish : ℝ) = 1 from rfl, chordFlow_trans P (hσ).isNondegenerate, chordFlow_self]
  have hlim := chordFlowStraightened_tendsto_end hσ u out
  refine ⟨ψ, hψ, hψ₀, fun k ↦ ?_⟩
  obtain ⟨K, hK, hJets⟩ := exists_autonomous_tail_allOrders_exp (hσ).isNondegenerate
    (Native.Slice.Block.productStructure_compatible (Dart E)).tames hj₀ hj₁ ha hjb hψ hψ₀ hus out hlim hcr
    hlow hupp hr hB.le (hNear.mono fun _ hs t ht ↦ (hs t ht).2) k
  refine ⟨K, hK, ?_⟩
  rw [closedStrip_eq_product]
  filter_upwards [hJets, hNear] with s hs hn t ht
  exact ⟨(hn t ht).1, hs t ht⟩

end JainFirst.Floer.V4

