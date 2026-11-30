module

public import JainFirst.Floer.V4.PairExistence.RoundGraphFrozenCollars
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1
import all JainFirst.Floer.V4.PairExistence.RoundGraphFrozenCollars
import all JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
import all JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousC1
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.PairExistence.ChordFlowTailCR
import all JainFirst.Floer.V4.PairExistence.StripAutonomousTailC1
import all JainFirst.Floer.V4.PairExistence.RoundGraphHeightPairs
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Strip
import all JainFirst.StripEndsc
import all JainFirst.StripEnergyClass

/-! The C¹ tail charts and rates are chosen before the compatible perturbation. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Mₛ" => (Dart E → UnitSphere)
local notation "F" => sphereProductForm (Dart E)
local notation "J₀" => potentialProductStructure (Dart E)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "Hₛ" => 𝓘(ℝ, ℝ × ℝ)
local notation "Fend" b:max => ite (b = true) (atBot : Filter ℝ) atTop
local notation "L" X:max => V2.decoratedLabels G X
local notation "R" => roundGraphHeightPairData G φ
local notation "C" P:max X:max Y:max => HamiltonianChord (I := Iₛ) (P X Y) (L X) (L Y)
local notation "n" X:max => Module.finrank ℝ (V5.braneModelSpace V E (V2.decoration X))
local notation "W" X:max => BoundaryCoordinates (n X)
local notation "j" X:max => decoratedBraneParam G φ (V2.decoration X)
local notation "v" u:max => stripMap (Strip.map (chordFlowStraightenedStrip hσ u))

private theorem exists_roundGraphReference_tailC1 (X Y : Option V2.Label)
    (g : C R X Y) (out : Bool) :
    ∃ ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, W X) Mₛ (W X) ∞,
      g.val chordStart ∈ ψ.source ∧ ψ (g.val chordStart) = 0 ∧
      ∃ γ > 0, ∀ (u : ℝ × ℝ → Mₛ), ContMDiffOn Hₛ Iₛ 3 u S →
        (∀ᶠ s : ℝ in Fend out, ∀ t ∈ T, mfderivWithin Hₛ Iₛ u S (s, t) (0, 1) =
          (J₀) (u (s, t)) (mfderivWithin Hₛ Iₛ u S (s, t) (1, 0))) →
        (∀ s, u (s, 0) ∈ L X) → (∀ s, u (s, 1) ∈ chordFlow (R X Y) 0 1 ⁻¹' L Y) →
        Tendsto u ((Fend out) ×ˢ 𝓟 T) (𝓝 (g.val chordStart)) →
        IntegrableOn (stripSymplecticAreaDensity F u) S →
        ∀ rate : ℝ, 0 < rate → rate < γ → ∃ B > 0, ∀ᶠ s : ℝ in Fend out, ∀ t ∈ T,
          u (s, t) ∈ ψ.source ∧ ‖ψ (u (s, t))‖ +
            ‖fderivWithin ℝ (ψ ∘ u) S (s, t)‖ ≤ B * Real.exp (-rate * |s|) := by
  let P := R X Y
  let j' := chordFlow P 1 0 ∘ j Y
  have hnd := (decorated_nativeNondegenerate_iff G φ P (V2.decoration X) (V2.decoration Y)).1
    (roundGraphHeightPairData_nativeNondegenerate G φ X Y)
  have h₀ : range (j X) = L X := range_decoratedBraneParam G φ (V2.decoration X)
  have h₁ : range (j Y) = L Y := range_decoratedBraneParam G φ (V2.decoration Y)
  have h₁' : range j' = chordFlow P 0 1 ⁻¹' L Y := by
    rw [chordFlowReverse_range P hσ, h₁]
  obtain ⟨a, ha⟩ : g.val chordStart ∈ range (j X) := h₀.symm ▸ g.property.1
  obtain ⟨b, hb⟩ : g.val chordFinish ∈ range (j Y) := h₁.symm ▸ g.property.2.1
  have hab : chordFlow P 0 1 ((j X) a) = (j Y) b := by
    rw [ha, hb]
    exact chord_eq_flow P (hσ).isNondegenerate g chordFinish
  have hcorner : (j X) a = j' b := by
    change (j X) a = chordFlow P 1 0 ((j Y) b)
    rw [← hab, chordFlow_trans P (hσ).isNondegenerate, chordFlow_self]
  have hcomp := Native.Slice.Block.productStructure_compatible (Dart E)
  have hLag := chordFlowReverse_lagrangianEmbedding P hσ hnd.2.1 1
  have hCompl := chordFlowReverse_tangent_isCompl P hσ hnd a b hab
  cases out
  · obtain ⟨ψ, _, hx, hz, _, _, _, _, _, γ, hγ, _, hdec⟩ :=
      Native.Slice.Block.exists_common_tailC1_chart_atTop hσ hcomp hnd.1 hLag hcorner hCompl
    rw [h₀, h₁', ha] at hdec
    refine ⟨ψ, ha ▸ hx, ha ▸ hz, γ, hγ, fun u hu hcr hlow hup hlim he rate hr hrg ↦ ?_⟩
    obtain ⟨B, hB, hf⟩ := hdec u hu hcr hlow hup hlim he rate hr hrg
    refine ⟨B, hB, ?_⟩
    filter_upwards [hf, eventually_ge_atTop (0 : ℝ)] with s hs hnon t ht
    simpa only [abs_of_nonneg hnon] using hs t ht
  · have hdim : n X = n Y := by
      have hx := decoratedBraneParam_half_dimension G φ (V2.decoration X)
      have hy := decoratedBraneParam_half_dimension G φ (V2.decoration Y)
      change 2 * (n X) = _ at hx
      change 2 * (n Y) = _ at hy
      omega
    have hc := Native.Slice.Block.exists_common_tailC1_chart_atBot hσ hcomp hnd.1 hLag hcorner hCompl
    change ∃ (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, W Y) Mₛ (W Y) ∞), _ at hc
    rw [← hdim] at hc
    obtain ⟨ψ, _, hx, hz, _, _, _, _, _, γ, hγ, _, hdec⟩ := hc
    have hcenter : (chordFlow P 1 0 ∘ j Y) b = g.val chordStart := hcorner.symm.trans ha
    rw [h₀, h₁', hcenter] at hdec
    refine ⟨ψ, hcenter ▸ hx, hcenter ▸ hz, γ, hγ, fun u hu hcr hlow hup hlim he rate hr hrg ↦ ?_⟩
    obtain ⟨B, hB, hf⟩ := hdec u hu hcr hlow hup hlim he rate hr hrg
    refine ⟨B, hB, ?_⟩
    filter_upwards [hf, eventually_le_atBot (0 : ℝ)] with s hs hnon t ht
    simpa only [abs_of_nonpos hnon, neg_mul_neg] using hs t ht

/-- The C¹ profile at one reference chord and sign works for every smooth
compatible family with the same height Hamiltonians and relative round ends. -/
theorem exists_roundGraphReferencePair_commonEndC1 (X Y : Option V2.Label)
    (g : C R X Y) (out : Bool) :
    ∃ ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, W X) Mₛ (W X) ∞,
      g.val chordStart ∈ ψ.source ∧ ψ (g.val chordStart) = 0 ∧
      ∃ γ > 0, ∀ (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) F),
        (∀ X Y, (pair X Y).hamiltonian = (R X Y).hamiltonian) →
        RoundGraphChordGraphNeighborhoods G pair →
        ∀ (input output : C pair X Y) (u : Strip (pair X Y) input output),
          (if out then output else input).val chordStart = g.val chordStart →
          ∀ rate : ℝ, 0 < rate → rate < γ → ∃ B > 0, ∀ᶠ s : ℝ in Fend out, ∀ t ∈ T,
            (v u) (s, t) ∈ ψ.source ∧ ‖ψ ((v u) (s, t))‖ +
              ‖fderivWithin ℝ (ψ ∘ (v u)) S (s, t)‖ ≤ B * Real.exp (-rate * |s|) := by
  obtain ⟨ψ, hx, hz, γ, hγ, hc⟩ := exists_roundGraphReference_tailC1 G φ X Y g out
  refine ⟨ψ, hx, hz, γ, hγ, fun pair hH hRound input output u hEnd rate hr hrg ↦ ?_⟩
  let P := pair X Y
  let e := if out then output else input
  obtain ⟨N, hN, hg, hJ⟩ := hRound X Y e
  have hcr := chordFlowStraightened_round_tail_cr P (roundGraphHeightAxes G φ X Y)
    (roundGraphRelativePair_vectorField G φ pair hH X Y) u out hN hg hJ
  have hs : ContMDiffOn Hₛ Iₛ 3 (v u) S := by
    rw [← closedStrip_eq_product]
    exact ((chordFlowStraightenedStrip hσ u).smooth).of_le (by simp)
  let u' := chordFlowStraightenedStrip hσ u
  have hl (s : ℝ) : (v u) (s, 0) ∈ L X := by
    simpa [stripMap, chordParameter] using u'.atLower (stripParameter s)
  have hu (s : ℝ) : (v u) (s, 1) ∈ chordFlow P 0 1 ⁻¹' L Y := by
    simpa [stripMap, chordParameter] using u'.atUpper (stripParameter s)
  have hflow := reference_flow G φ pair hH X Y
  have hu' (s : ℝ) : (v u) (s, 1) ∈ chordFlow (R X Y) 0 1 ⁻¹' L Y := by
    rw [← hflow]
    exact hu s
  have hlim := chordFlowStraightened_tendsto_end hσ u out
  rw [hEnd] at hlim
  exact hc (v u) hs hcr hl hu' hlim (chordFlowStraightened_area_integrable hσ u) rate hr hrg

end JainFirst.Floer.V4
