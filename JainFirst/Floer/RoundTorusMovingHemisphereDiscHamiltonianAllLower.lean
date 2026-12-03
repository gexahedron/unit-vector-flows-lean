module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscHamiltonianAcceptance
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscActiveInversionAllLower
public import JainFirst.HamiltonianBubbleTransport
import all JainFirst.Floer.RoundDiscHamiltonianTransportMarked
import all JainFirst.Floer.RoundDiscHamiltonianTransportBrane
import all JainFirst.Floer.RoundDiscProductClasswiseAcceptance
import all JainFirst.Native.BlockF2Branes
import all TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Basic

/-! Full endpoint acceptance on the prescribed Hamiltonian image of the
original lower Clifford torus, with exactly the pushed complex structure and
the class Maslov pairing transported by the actual integral inverse pair map.
There is no choice of a comparison structure or of a family of Floer data. -/

public noncomputable section

open Function Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Native.Slice.Block
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 130000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "X" => (Fin 3 → UnitSphere)
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "T" => cliffordTorus (Fin 3)
local notation "J₀" => potentialProductStructure (Fin 3)
local notation "B₀" => lowerBrane (0 : ℝ)
local notation "W" => sphereProductForm (Fin 3)

/-- Read the actual target relative class back along the inverse pair map. -/
@[expose] def roundTorusMovingHemisphereDiscHamiltonianPreimageClass
    (φ : X ≃ₘ⟮Iπ, Iπ⟯ X) (γ : DiscClass ((φ : X → X) '' T)) : DiscClass T :=
  roundDiscHamiltonianTransportClass φ.symm
    (roundDisc_ham_inverseMem φ (roundDiscHamiltonianTransport_image_mem φ T)) γ

/-- The transported Maslov index uses the actual inverse diffeomorphism of
pairs, as for the original round pair's Maslov symmetry transports. -/
@[expose] def roundTorusMovingHemisphereDiscHamiltonianMaslov
    (φ : X ≃ₘ⟮Iπ, Iπ⟯ X) (γ : DiscClass ((φ : X → X) '' T)) : ℤ :=
  Torus.maslov (roundTorusMovingHemisphereDiscHamiltonianPreimageClass φ γ)

/-- The image class has exactly the original integer Maslov index. -/
theorem roundTorusMovingHemisphereDiscHamiltonianMaslov_class
    (φ : X ≃ₘ⟮Iπ, Iπ⟯ X) (α : DiscClass T) :
    roundTorusMovingHemisphereDiscHamiltonianMaslov φ
      (roundTorusMovingHemisphereDiscHamiltonianClass φ α) = Torus.maslov α :=
  congrArg Torus.maslov (roundDisc_ham_inverseClass φ (roundDiscHamiltonianTransport_image_mem φ T) α)

/-- Forward relative homology undoes the inverse on every actual target class. -/
theorem roundTorusMovingHemisphereDiscHamiltonianClass_preimage
    (φ : X ≃ₘ⟮Iπ, Iπ⟯ X) (γ : DiscClass ((φ : X → X) '' T)) :
    roundTorusMovingHemisphereDiscHamiltonianClass φ
      (roundTorusMovingHemisphereDiscHamiltonianPreimageClass φ γ) = γ := by
  let h := roundDisc_ham_inverseMem φ (roundDiscHamiltonianTransport_image_mem φ T)
  exact roundDisc_ham_inverseClass φ.symm h γ

/-- Full literal V2 endpoint acceptance at every actual point of the same
prescribed image. Every Maslov-two target class is read back through the
actual pair map; no restriction to a class chosen by the caller is made. -/
theorem roundTorusMovingHemisphereDiscEndpointAcceptance_hamiltonianLower
    (hq : 2 < q) (φ : X ≃ₘ⟮Iπ, Iπ⟯ X) (p : (φ : X → X) '' T) :
    DiscEndpointAcceptance (L := (φ : X → X) '' T)
      (roundDiscHamiltonianTransportBrane φ B₀) (roundDiscHamiltonianPushACS φ J₀)
      (roundTorusMovingHemisphereDiscHamiltonianMaslov φ) p (q : ℝ≥0∞) := by
  let L' := (φ : X → X) '' T
  let B' := roundDiscHamiltonianTransportBrane φ B₀
  let J' := roundDiscHamiltonianPushACS φ J₀
  let μ' := roundTorusMovingHemisphereDiscHamiltonianMaslov φ
  obtain ⟨x, hx, he⟩ := p.property
  let p₀ : T := ⟨x, hx⟩
  have hp : roundDiscHamiltonianTransportPoint φ p₀ = p := Subtype.ext he
  obtain ⟨hS, hE, h₀⟩ := (discEndpointAcceptance_iff_classwise (L := T)
    B₀ J₀ Torus.maslov p₀ (q : ℝ≥0∞)).1 (roundTorusMovingHemisphereDiscEndpointAcceptance_lower hq p₀)
  have hS' : B'.support = L' :=
    (roundDiscHamiltonianTransportBrane_support φ B₀).trans (congrArg (Set.image (φ : X → X)) hS)
  refine (discEndpointAcceptance_iff_classwise (L := L') B' J' μ' p (q : ℝ≥0∞)).2 ⟨hS', hE, ?_⟩
  intro γ hγ
  let α := roundTorusMovingHemisphereDiscHamiltonianPreimageClass φ γ
  have hα : Torus.maslov α = 2 := hγ
  have rg := roundTorusMovingHemisphereDiscHamiltonianClass_preimage φ γ
  have hc := roundTorusMovingHemisphereDiscHamiltonianTransport_classwiseAtImage φ p₀ (h₀ α hα)
  rw [rg, hp] at hc
  exact hc

/-- For the literal smooth Hamiltonian time-one map, the transported V2
brane is an actual compact embedded Lagrangian in the original round form. -/
theorem roundTorusMovingHemisphereDiscHamiltonianTimeOne_braneValid (P : StripData W) :
    let φ := chordFlowDiffeomorph P (sphereProductForm_isSymplectic (Fin 3)) 0 1
    (roundDiscHamiltonianTransportBrane φ B₀).Valid blockNondegenerate := by
  let φ := chordFlowDiffeomorph P (sphereProductForm_isSymplectic (Fin 3)) 0 1
  change (roundDiscHamiltonianTransportBrane φ B₀).Valid blockNondegenerate
  refine ⟨(block_branes_valid 0).1.1, ?_, ?_⟩
  · change blockNondegenerate.IsLagrangianEmbedding LowerModel (φ ∘ lowerParam 0)
    exact (φ.isLagrangianEmbedding_diffeomorph_comp_iff
      (chordFlowDiffeomorph_mpullback P (sphereProductForm_isSymplectic (Fin 3)) 0 1)).2
      (lowerParam_lagrangian 0)
  · rw [roundDiscHamiltonianTransportBrane_support]
    exact (block_branes_valid 0).1.2.2.image φ.continuous

/-- The complete original-lower endpoint transports to the literal actual
Hamiltonian time-one image. The time-dependent datum is prescribed, not
chosen by the proof, and its own interior complex structure is not used. -/
theorem roundTorusMovingHemisphereDiscEndpointAcceptance_hamiltonianTimeOne
    (hq : 2 < q) (P : StripData W) :
    let φ := chordFlowDiffeomorph P (sphereProductForm_isSymplectic (Fin 3)) 0 1
    ∀ p : (φ : X → X) '' T, DiscEndpointAcceptance (L := (φ : X → X) '' T)
      (roundDiscHamiltonianTransportBrane φ B₀) (roundDiscHamiltonianPushACS φ J₀)
      (roundTorusMovingHemisphereDiscHamiltonianMaslov φ) p (q : ℝ≥0∞) := by
  dsimp only
  intro p
  exact roundTorusMovingHemisphereDiscEndpointAcceptance_hamiltonianLower hq _ p

end JainFirst.NativeInterface.V2
