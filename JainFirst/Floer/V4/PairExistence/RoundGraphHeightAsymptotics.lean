module

public import JainFirst.Floer.V4.PairExistence.RoundGraphHeightC1
public import JainFirst.Floer.V4.PairExistence.ChordAutonomousEndJets
public import JainFirst.Floer.V4.PairExistence.ChordNativeDecayTransport
import all JainFirst.Floer.Strip
import all JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.PairExistence.ChordEndWindowRates
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Native.SliceBlockGeometry

/-!
# Literal native asymptotics of the selected graph height strips

The common rate interval comes from the actual selected chord bases. The
ordinary-strip estimates transfer through the Hamiltonian flow to the exact
native coordinate difference from the entire moving chord.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace JainFirst.Floer.V4

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Mₛ" => (Dart E → UnitSphere)
local notation "J₀" => potentialProductStructure (Dart E)
local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "F" out => ite (out = true) (atBot : Filter ℝ) atTop

local notation "D" => roundGraphHeightPairData G φ
local notation "L" X => V2.decoratedLabels G X
local notation "j" X => decoratedBraneParam G φ (V2.decoration X)
local notation "C" => (fun X Y : Option V2.Label ↦ HamiltonianChord (D X Y) (L X) (L Y))
local notation "Iᴸ" X => V5.braneModel V E (V2.decoration X)
local notation "n" X => Module.finrank ℝ (V5.braneModelSpace V E (V2.decoration X))
local notation "Wₑ" X => BoundaryCoordinates (n X)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "v" u => stripMap (Strip.map (chordFlowStraightenedStrip hσ u))

/-- Every actual finite-energy strip of the selected height family satisfies
the original native all-orders chord asymptotics at both ends, throughout one
common rate interval. -/
theorem exists_roundGraphHeightPairData_uniformChordAsymptotics :
    ∃ γ > (0 : ℝ), ∀ (X Y : Option V2.Label) (input output : C X Y)
      (u : Strip (D X Y) input output) (rate : ℝ),
      0 < rate → rate < γ → NativeInterface.ExponentialChordAsymptotics (D X Y) u rate := by
  obtain ⟨γ, hγ, hC1⟩ := exists_roundGraphHeightPairData_uniform_C1 G φ
  refine ⟨γ, hγ, fun X Y input output u rate hr hrg ↦ ?_⟩
  let P := D X Y
  let j₁' := chordFlow P 1 0 ∘ (j Y)
  have hnd := (decorated_nativeNondegenerate_iff G φ P (V2.decoration X) (V2.decoration Y)).1
    (roundGraphHeightPairData_nativeNondegenerate G φ X Y)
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
    rw [← closedStrip_eq_stripProduct]
    exact u'.smooth
  have hcr := chordFlowStraightened_cr_closed hσ u
    (roundGraphHeightPairData_pulledStructure G φ X Y)
  apply exponentialChordAsymptotics_of_chordFlow_coordinates (W := Wₑ X) hσ u rate hr
  intro out
  let g : C X Y := if out then output else input
  obtain ⟨ψ, hx, hz, hdec⟩ := hC1 X Y g out
  have hnear : ∃ B > 0, ∀ᶠ s : ℝ in F out, ∀ t ∈ T,
      (v u) (s, t) ∈ ψ.source ∧ ‖ψ ((v u) (s, t))‖ +
        ‖fderivWithin ℝ (ψ ∘ (v u)) S (s, t)‖ ≤ B * Real.exp (-rate * |s|) := by
    cases out
    · exact hdec output u rate hr hrg
    · exact hdec input u rate hr hrg
  obtain ⟨B, hB, hnear⟩ := hnear
  obtain ⟨a, ha⟩ : g.val chordStart ∈ range (j X) := h₀.symm ▸ g.property.1
  obtain ⟨b, hb⟩ : g.val chordFinish ∈ range (j Y) := h₁.symm ▸ g.property.2.1
  have hjb : j₁' b = g.val chordStart := by
    change chordFlow P 1 0 ((j Y) b) = _
    rw [hb, ← chord_eq_flow P (hσ).isNondegenerate g chordFinish,
      show (chordFinish : ℝ) = 1 from rfl, chordFlow_trans P (hσ).isNondegenerate, chordFlow_self]
  have hlim := chordFlowStraightened_tendsto_end hσ u out
  refine ⟨ψ, hx, hz, fun k ↦ ?_⟩
  obtain ⟨Mₖ, hMₖ, hjet⟩ := exists_autonomous_end_allOrders_exp (hσ).isNondegenerate
    (Native.Slice.Block.productStructure_compatible (Dart E)).tames hj₀ hj₁ ha hjb hx hz hus out hlim hcr
    hlow hupp hr hB.le (hnear.mono fun _ hs t ht ↦ (hs t ht).2) k
  obtain ⟨R, hR, hjet'⟩ := tail_eventually_exists out hjet
  exact ⟨Mₖ, R, hMₖ, hR, fun s t ht hs ↦ hjet' s (by cases out <;> exact hs) t ht⟩

end JainFirst.Floer.V4
