module

public import JainFirst.Floer.V4.PairExistence.RoundGraphCenteredTailJets
public import JainFirst.Floer.V4.PairExistence.ChordAmbientJetDecay
public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.Floer.V4.PairExistence.RoundGraphFrozenCollars
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.PairExistence.ChordEndWindowRates
import all JainFirst.Floer.Strip

/-!
# Actual ambient jets of the relative graph strip ends

One rate interval works for the physical sphere-product inclusion of
every actual strip, before choosing the relative pair family.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 120000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "hσ" => (sphereProductForm_isSymplectic D)
local notation "L" X:max => V2.decoratedLabels G X
local notation "Width" => Icc (0 : ℝ) 1
local notation "ι" => sphereProductInclusion D
local notation "Wref" X:max => BoundaryCoordinates (Module.finrank ℝ (V5.braneModelSpace V E (V2.decoration X)))

/-- The original ambient inclusion has the genuine two-sided chord jet
decay at every order and every rate below the common positive threshold. -/
theorem exists_roundGraphReferencePair_uniform_ambientChordJets :
    ∃ γ > (0 : ℝ), ∀ (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) σ),
      (∀ X Y, (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian) →
      RoundGraphChordGraphNeighborhoods G pair →
      ∀ (X Y : Option V2.Label) (input output : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y))
        (u : Strip (pair X Y) input output) (rate : ℝ), 0 < rate → rate < γ →
      ∀ (out : Bool) (k : ℕ), ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ s t, t ∈ Width →
        (if out then s ≤ -R else R ≤ s) →
        ‖iteratedFDerivWithin ℝ k (fun z : ℝ × ℝ ↦ ι (stripMap u.map z) -
          ι ((if out then output else input).val (chordParameter z.2))) closedStrip (s, t)‖ ≤
          C * Real.exp (-rate * |s|) := by
  obtain ⟨γ, hγ, hJet⟩ := exists_roundGraphReferencePair_uniform_centeredTailJets G φ
  refine ⟨γ, hγ, fun pair hH hRound X Y input output u rate hr hrg ↦ ?_⟩
  apply exists_ambientChordJets_of_chordFlow_coordinates (W := Wref X) hσ u ι
    (sphereProductInclusion_contMDiff D) rate hr
  intro out
  obtain ⟨ψ, hψ, hψ₀, hj⟩ := hJet pair hH hRound X Y input output u rate hr hrg out
  refine ⟨ψ, hψ, hψ₀, fun k ↦ ?_⟩
  obtain ⟨C, hC, hK⟩ := hj k
  obtain ⟨R, hR, hProf⟩ := tail_eventually_exists out (hK.mono fun _ hs t ht ↦ (hs t ht).2)
  refine ⟨C, R, hC, hR, fun s t ht hs ↦ ?_⟩
  rw [← closedStrip_eq_product]
  exact hProf s (by cases out <;> exact hs) t ht

end JainFirst.Floer.V4

