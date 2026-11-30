module

public import JainFirst.NativeInterface.V2.HarmonicBlockSeedRetraction
public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure

/-! The actual Hamiltonian seed coefficients in the two harmonic source
directions and the ambient sphere coordinates. -/

public noncomputable section

open Function Manifold Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2450000

variable {D Y : Type} [Fintype D] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)

local notation "B" => (Fin (n - 2) → ℝ)
local notation "P" => (D → UnitSphere)
local notation "Raw" => (D → Vec3)
local notation "Seed" => (ℕ → ℂ → P → Y →L[ℝ] (ℂ →L[ℝ] ℝ))

/-- The coefficient vanishes outside the physical interior. A compact
interior support of the transported seed gives its smooth extension there. -/
@[expose] def harmonicBlockSeedAmbientSlot (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
    (κ : Seed) (partner : Bool) (q : (B × ℂ) × Raw) : Y →L[ℝ] ℝ :=
  harmonicBlockSeedRetractionSlot hn d₀ δ κ (sphereProductNormalize D) partner q

end JainFirst.NativeInterface.V2
