module

public import JainFirst.Floer.V4.PairExistence.RoundGraphReferenceTailC1
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeDecay
import all JainFirst.Floer.V4.PairExistence.RoundGraphReferenceTailC1
import all JainFirst.Floer.V4.PairExistence.RoundGraphFrozenCollars
import all JainFirst.Floer.V4.PairExistence.RoundGraphRelativeDecay
import all JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1
import all JainFirst.Floer.V4.PairExistence.ChordFlowTailCR
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
import all JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousC1
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.PairExistence.ChordAutonomousTailJets
import all JainFirst.Floer.V4.PairExistence.ChordNativeDecayTransport
import all JainFirst.Floer.V4.PairExistence.RoundGraphHeightPairs
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Strip

/-! Uniform decay over all Chord-relative compatible height data. -/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Mₛ" => (Dart E → UnitSphere)
local notation "F" => sphereProductForm (Dart E)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "Fend" b:max => ite (b = true) (atBot : Filter ℝ) atTop
local notation "L" X:max => V2.decoratedLabels G X
local notation "R" => roundGraphHeightPairData G φ
local notation "C" P:max X:max Y:max => HamiltonianChord (I := Iₛ) (P X Y) (L X) (L Y)
local notation "Wₑ" X:max => BoundaryCoordinates (Module.finrank ℝ (V5.braneModelSpace V E (V2.decoration X)))
local notation "j" X:max => decoratedBraneParam G φ (V2.decoration X)
local notation "Iᴸ" X:max => V5.braneModel V E (V2.decoration X)
local notation "v" u:max => stripMap (Strip.map (chordFlowStraightenedStrip hσ u))

/-- One rate interval and reference chart at every end work before and after
any allowed compatible perturbation is chosen. -/
theorem exists_roundGraphReferencePair_uniform_C1 :
    ∃ γ > (0 : ℝ), ∀ (X Y : Option V2.Label) (g : C R X Y) (out : Bool),
      ∃ ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Wₑ X) Mₛ (Wₑ X) ∞,
        g.val chordStart ∈ ψ.source ∧ ψ (g.val chordStart) = 0 ∧
        ∀ (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) F),
          (∀ X Y, (pair X Y).hamiltonian = (R X Y).hamiltonian) →
          RoundGraphChordGraphNeighborhoods G pair →
          ∀ (input output : C pair X Y) (u : Strip (pair X Y) input output),
            (if out then output else input).val chordStart = g.val chordStart →
            ∀ rate : ℝ, 0 < rate → rate < γ → ∃ B > 0, ∀ᶠ s : ℝ in Fend out, ∀ t ∈ T,
              (v u) (s, t) ∈ ψ.source ∧ ‖ψ ((v u) (s, t))‖ +
                ‖fderivWithin ℝ (ψ ∘ (v u)) S (s, t)‖ ≤ B * Real.exp (-rate * |s|) := by
  classical
  choose ψ hs hz γ hγ hdec using exists_roundGraphReferencePair_commonEndC1 G φ
  let : ∀ X Y : Option V2.Label, Fintype (C R X Y) := roundGraphHeightPairGenerators G φ
  let Q := Σ X : Option V2.Label, Σ Y : Option V2.Label, (C R X Y) × Bool
  let : Fintype Q := inferInstance
  let α (q : Q) := γ q.1 q.2.1 q.2.2.1 q.2.2.2
  by_cases h : (Finset.univ : Finset Q).Nonempty
  · refine ⟨Finset.univ.inf' h α,
      (Finset.lt_inf'_iff h).2 (fun q _ ↦ hγ q.1 q.2.1 q.2.2.1 q.2.2.2), ?_⟩
    intro X Y g out
    refine ⟨ψ X Y g out, hs X Y g out, hz X Y g out,
      fun pair hH hRound input output u hEnd rate hr hrate ↦ ?_⟩
    exact hdec X Y g out pair hH hRound input output u hEnd rate hr (hrate.trans_le
      (Finset.inf'_le α (Finset.mem_univ (⟨X, Y, g, out⟩ : Q))))
  · refine ⟨1, one_pos, fun X Y g out ↦ (h ⟨⟨X, Y, g, out⟩, Finset.mem_univ _⟩).elim⟩

/-- One all-orders rate interval works over the entire class of smooth
compatible pairs with fixed height Hamiltonians and round chord neighbourhoods. -/
theorem exists_roundGraphReferencePair_uniformChordAsymptotics :
    ∃ γ > (0 : ℝ), ∀ (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) F),
      (∀ X Y, (pair X Y).hamiltonian = (R X Y).hamiltonian) →
      RoundGraphChordGraphNeighborhoods G pair →
      ∀ (X Y : Option V2.Label) (input output : C pair X Y)
        (u : Strip (pair X Y) input output) (rate : ℝ),
        0 < rate → rate < γ → NativeInterface.ExponentialChordAsymptotics (pair X Y) u rate := by
  obtain ⟨γ, hγ, hC1⟩ := exists_roundGraphReferencePair_uniform_C1 G φ
  refine ⟨γ, hγ, fun pair hH hRound X Y input output u rate hr hrg ↦ ?_⟩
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
    exact (chordFlowStraightenedStrip hσ u).smooth
  apply exponentialChordAsymptotics_of_chordFlow_coordinates (W := Wₑ X) hσ u rate hr
  intro out
  let g : C pair X Y := if out then output else input
  let g₀ : C R X Y := referenceChord G φ pair hH X Y g
  obtain ⟨N, hN, hg, hJ⟩ := hRound X Y g
  have hcr := chordFlowStraightened_round_tail_cr P (roundGraphHeightAxes G φ X Y)
    (roundGraphRelativePair_vectorField G φ pair hH X Y) u out hN hg hJ
  obtain ⟨ψ, hx, hz, hdec⟩ := hC1 X Y g₀ out
  obtain ⟨B, hB, hnear⟩ := hdec pair hH hRound input output u rfl rate hr hrg
  obtain ⟨a, ha⟩ : g.val chordStart ∈ range (j X) := h₀.symm ▸ g.property.1
  obtain ⟨b, hb⟩ : g.val chordFinish ∈ range (j Y) := h₁.symm ▸ g.property.2.1
  have hjb : j₁' b = g.val chordStart := by
    change chordFlow P 1 0 ((j Y) b) = _
    rw [hb, ← chord_eq_flow P (hσ).isNondegenerate g chordFinish,
      show (chordFinish : ℝ) = 1 from rfl, chordFlow_trans P (hσ).isNondegenerate, chordFlow_self]
  have hlim := chordFlowStraightened_tendsto_end hσ u out
  refine ⟨ψ, hx, hz, fun k ↦ ?_⟩
  obtain ⟨Mₖ, hMₖ, hjet⟩ := exists_autonomous_tail_allOrders_exp (hσ).isNondegenerate
    (Native.Slice.Block.productStructure_compatible (Dart E)).tames hj₀ hj₁ ha hjb hx hz hus out hlim hcr
    hlow hupp hr hB.le (hnear.mono fun _ hs t ht ↦ (hs t ht).2) k
  obtain ⟨ρ, hρ, hjet'⟩ := tail_eventually_exists out hjet
  exact ⟨Mₖ, ρ, hMₖ, hρ, fun s t ht hs ↦ hjet' s (by cases out <;> exact hs) t ht⟩

end JainFirst.Floer.V4
