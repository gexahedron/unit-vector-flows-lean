module

public import JainFirst.NativePairedCompletedZeroRegularity
public import JainFirst.Pairwise.TrineSpatialResidualCoefficients
public import JainFirst.Pairwise.TrineHeightStationaryPlanes
import all JainFirst.Pairwise.TrineArcLabels
import all JainFirst.Pairwise.TrineSpatialResidualDomain
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-! Actual ambient geometry and the two physical branes for restored trine corrections. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeRestoredGluing

open Floer Floer.V4 NativeInterface.V2 Pairwise.TrineAmbient
open JainFirst.NativePairedCompletedZero

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Ambient" => Fin 3 → Vec3
local notation "Fibre" => TrineArcFibre

/-- The original Hamiltonian and original time-dependent target structure. -/
def ambientGeometry (D : StripData trineProductForm) :
    AmbientGeometry (A := Ambient) D where
  inclusion := trineSpatialInclusion
  inclusion_smooth := contMDiff_trineSpatialInclusion
  domain := sphereProductAmbientOpen (Fin 3)
  domain_open := (sphereProductAmbientOpen (Fin 3)).isOpen
  inclusion_mem := trineSpatialInclusion_mem_ambientOpen
  normalize := trineSpatialNormalize
  normalize_smooth := contMDiffOn_trineSpatialNormalize
  normalize_inclusion := trineSpatialNormalize_inclusion
  ambientJ := trineSpatialAmbientComplex D
  ambientJ_smooth := contDiffOn_trineSpatialAmbientComplex D
  ambientJ_inclusion := trineSpatialAmbientComplex_inclusion D
  ambientX := trineSpatialAmbientHamiltonian D
  ambientX_smooth := contDiffOn_trineSpatialAmbientHamiltonian D
  ambientX_inclusion := by
    intro t y
    rw [trineSpatialAmbientHamiltonian_inclusion]
    rfl

/-- The literal original trine or equator inclusion, in its existing charts. -/
def boundaryEmbedding (side : Bool) :
    SmoothEmbedding (trineArcBrane side).model I₃ ∞
      (trineArcBrane side).carrier TrineProduct := by
  let : IsManifold (trineArcBrane side).model ∞ (trineArcBrane side).carrier :=
    trineArcBrane_isManifold side
  exact {
    toContMDiffMap := ⟨(trineArcBrane side).embedding,
      (trineArcBrane_isSmoothEmbedding side).contMDiff⟩
    isSmoothEmbedding_toFun := trineArcBrane_isSmoothEmbedding side }

theorem boundaryEmbedding_lagrangian (side : Bool) :
    (SmoothTwoForm.IsSymplectic.isNondegenerate isSymplectic_trineProductForm).IsLagrangianEmbedding
      (trineArcBrane side).model
      (boundaryEmbedding side : (trineArcBrane side).carrier → TrineProduct) := by
  change (SmoothTwoForm.IsSymplectic.isNondegenerate isSymplectic_trineProductForm).IsLagrangianEmbedding
    (trineArcBrane side).model (trineArcBrane side).embedding
  exact trineArcBrane_lagrangian side

theorem boundary_half_dimension (side : Bool) :
    2 * Module.finrank ℝ (trineArcBrane side).modelSpace = Module.finrank ℝ Fibre := by
  simp [trineArcBrane, TrineArcFibre, Module.finrank_prod]

theorem boundaryEmbedding_range (side : Bool) :
    range (boundaryEmbedding side) = stripLabels globalTrine globalEquators side := by
  change (trineArcBrane side).support = stripLabels globalTrine globalEquators side
  exact trineArcBrane_support side

end JainFirst.Pairwise.NativeRestoredGluing
