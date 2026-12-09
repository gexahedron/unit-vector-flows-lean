module

public import JainFirst.NativeInterface.V2.HarmonicBlockSeedAmbientSlot
public import JainFirst.NativeInterface.V2.HarmonicBlockSeedRetractionSmooth
import all JainFirst.NativeInterface.V2.HarmonicBlockSeedAmbientSlot

/-! Open finite-dimensional coefficient domains for the actual affine
Hamiltonian perturbation with its original Banach parameter norm. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 2500000

variable {D Y : Type} [Fintype D] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
  (κ : ℕ → ℂ → (D → UnitSphere) → Y →L[ℝ] (ℂ →L[ℝ] ℝ))

local notation "G" => harmonicNormalizedSource hn d₀
local notation "B" => (Fin (n - 2) → ℝ)
local notation "P" => (D → UnitSphere)
local notation "Raw" => (D → Vec3)
local notation "Iₛ" => sphereProductModel D
theorem contDiffOn_harmonicBlockSeedAmbientSlot
    (hκ : ∀ r, ContMDiff (𝓘(ℝ,ℂ).prod Iₛ) 𝓘(ℝ,Y →L[ℝ] (ℂ →L[ℝ] ℝ)) ∞
      (fun q : ℂ × P ↦ κ r q.1 q.2))
    {U : Set B} (hU : IsOpen U) (hUA : U ⊆ (G).transportParameters)
    {K : Set ℂ} (hK : IsClosed K) (hKD : K ⊆ openDisc)
    (hOff : ∀ p ∈ U, ∀ z ∈ d₀.val.surface, z ∉ K → ∀ x : P, ∀ v : ℂ,
      blockSeedFamilyParameterCLM κ ((G).domain p) ((G).discTransport p z) x v = 0)
    (partner : Bool) :
    ContDiffOn ℝ ∞ (harmonicBlockSeedAmbientSlot hn d₀ δ κ partner)
      ((U ×ˢ (univ : Set ℂ)) ×ˢ (sphereProductAmbientOpen D : Set Raw)) := by
  exact contDiffOn_harmonicBlockSeedRetractionSlot hn d₀ δ κ hκ
    (sphereProductNormalize D) (sphereProductAmbientOpen D).isOpen (contMDiffOn_sphereProductNormalize D)
    hU hUA hK hKD hOff partner

/-- A genuine neighborhood of the chosen source center has one compact
interior seed support and the two jointly smooth ambient operator fields. -/
theorem exists_harmonicBlockSeedAmbientSlotDomain
    (hκ : ∀ r, ContMDiff (𝓘(ℝ,ℂ).prod Iₛ) 𝓘(ℝ,Y →L[ℝ] (ℂ →L[ℝ] ℝ)) ∞
      (fun q : ℂ × P ↦ κ r q.1 q.2)) :
    ∃ ε > (0 : ℝ), ∃ K : Set ℂ,
      let U := ball (harmonicNormalizedSourceCenter hn d₀) ε
      U ⊆ (G).transportParameters ∧ IsCompact K ∧ K ⊆ openDisc ∧
      (∀ p ∈ U, ∀ z ∈ d₀.val.surface, z ∉ K → ∀ x : P, ∀ v : ℂ,
        blockSeedFamilyParameterCLM κ ((G).domain p) ((G).discTransport p z) x v = 0) ∧
      ∀ partner : Bool, ContDiffOn ℝ ∞ (harmonicBlockSeedAmbientSlot hn d₀ δ κ partner)
        ((U ×ˢ (univ : Set ℂ)) ×ˢ (sphereProductAmbientOpen D : Set Raw)) := by
  obtain ⟨ε,hε,K,hU,hK,hKD,hOff⟩ := exists_harmonicBlockSeedOperatorDomain hn d₀ κ
  exact ⟨ε,hε,K,hU,hK,hKD,hOff,
    contDiffOn_harmonicBlockSeedAmbientSlot hn d₀ δ κ hκ isOpen_ball hU hK.isClosed hKD hOff⟩

end JainFirst.NativeInterface.V2
