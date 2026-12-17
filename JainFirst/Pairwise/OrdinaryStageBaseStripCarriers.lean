module

public import JainFirst.Pairwise.GraphVertexEndReadEquiv
public import JainFirst.Native.StripAnalysis.StripPiCarrier
public import JainFirst.Native.BlockF2FibreTransport
import all JainFirst.Native.BlockF2FibreTransport

/-! Exact graph weighted-domain and equation-target identifications for
block trace planes, at the same Sobolev exponent and the same weight. -/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ENNReal Manifold

namespace JainFirst.Pairwise.OrdinaryStageBase

open Floer GraphCoefficients JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "U₂" => EuclideanSpace ℝ (Fin 2)
local notation "W" => (Dart E → U₂)
local notation "Z" => (U₂ × (U₂ × U₂))
local notation "μ" => (volume.restrict openStrip : Measure (ℝ × ℝ))

/-- The trace plane on the original dart fibre, defined by reading each
specified local trace in its physical vertex numbering. -/
def baseStripPlanes (P : V → Bool → ℝ → Submodule ℝ Z) (side : Bool) (s : ℝ) :
    Submodule ℝ W :=
  (stripPiPlanes P side s).comap (vertexEndReadEquiv G φ).toLinearMap

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem mem_baseStripPlanes (P : V → Bool → ℝ → Submodule ℝ Z) (side : Bool) (s : ℝ) (w : W) :
    w ∈ baseStripPlanes G φ P side s ↔ ∀ v, vertexEndRead G φ v w ∈ P v side s := by
  change vertexEndReadEquiv G φ w ∈ stripPiPlanes P side s ↔ _
  rw [stripPiPlanes, Submodule.mem_pi]
  simp only [Set.mem_univ, true_implies, vertexEndReadEquiv_apply]

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem baseStripRead_mapsTo (P : V → Bool → ℝ → Submodule ℝ Z) (side : Bool) (s : ℝ) :
    MapsTo (vertexEndReadEquiv G φ) (baseStripPlanes G φ P side s) (stripPiPlanes P side s) :=
  fun _ h ↦ h

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem baseStripRead_symm_mapsTo (P : V → Bool → ℝ → Submodule ℝ Z) (side : Bool) (s : ℝ) :
    MapsTo (vertexEndReadEquiv G φ).symm (stripPiPlanes P side s) (baseStripPlanes G φ P side s) := by
  intro v hv
  change vertexEndReadEquiv G φ ((vertexEndReadEquiv G φ).symm v) ∈ stripPiPlanes P side s
  change v ∈ stripPiPlanes P side s at hv
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact hv

/-- Literal graph raw-jet completion is the product of the original local
raw-jet completions, without retuning the common analysis weight. -/
def baseStripSourceEquiv (δ : ℝ) (P : V → Bool → ℝ → Submodule ℝ Z)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StripW1p δ (baseStripPlanes G φ P) p ≃L[ℝ] (∀ v, StripW1p δ (P v) p) :=
  (stripFibreTransport (vertexEndReadEquiv G φ) δ (baseStripPlanes G φ P) (stripPiPlanes P)
    (baseStripRead_mapsTo G φ P) (baseStripRead_symm_mapsTo G φ P) p).trans
      (stripPiSourceEquiv δ P p)

theorem baseStripSourceEquiv_ae (δ : ℝ) (P : V → Bool → ℝ → Submodule ℝ Z)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : StripW1p δ (baseStripPlanes G φ P) p) (v : V) :
    (baseStripSourceEquiv G φ δ P p x v).val =ᵐ[μ] fun z ↦
      (vertexEndRead G φ v (x.val z).1, vertexEndRead G φ v (x.val z).2.1,
        vertexEndRead G φ v (x.val z).2.2) := by
  let R := vertexEndReadEquiv G φ
  let y := stripFibreTransport R δ (baseStripPlanes G φ P) (stripPiPlanes P)
    (baseStripRead_mapsTo G φ P) (baseStripRead_symm_mapsTo G φ P) p x
  have hy := stripFibreTransport_ae R δ (baseStripPlanes G φ P) (stripPiPlanes P)
    (baseStripRead_mapsTo G φ P) (baseStripRead_symm_mapsTo G φ P) p x
  filter_upwards [stripPiSourceEquiv_ae δ P p y v,hy] with z h₁ h₂
  change (stripPiSourceEquiv δ P p y v).val z = _
  rw [h₁]
  change ((y.val z).1 v,(y.val z).2.1 v,(y.val z).2.2 v) = _
  change y.val z = (R (x.val z).1,R (x.val z).2.1,R (x.val z).2.2) at h₂
  rw [h₂]
  exact Prod.ext (vertexEndReadEquiv_apply G φ _ _) (Prod.ext
    (vertexEndReadEquiv_apply G φ _ _) (vertexEndReadEquiv_apply G φ _ _))

/-- The same finite block reindexing at the actual equation target. -/
def baseStripTargetEquiv (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StripLp (E := W) p ≃L[ℝ] (V → StripLp (E := Z) p) :=
  (stripFibreTargetTransport (vertexEndReadEquiv G φ) p).trans (stripPiTargetEquiv p)

theorem baseStripTargetEquiv_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : StripLp (E := W) p) (v : V) :
    baseStripTargetEquiv G φ p x v =ᵐ[μ] fun z ↦ vertexEndRead G φ v (x z) := by
  let R := vertexEndReadEquiv G φ
  let y := stripFibreTargetTransport R p x
  have hy : y =ᵐ[μ] fun z ↦ R (x z) := R.toContinuousLinearMap.coeFn_compLpL x
  filter_upwards [stripPiTargetEquiv_ae p y v,hy] with z h₁ h₂
  change stripPiTargetEquiv p y v z = _
  rw [h₁,h₂]
  exact vertexEndReadEquiv_apply G φ _ v

end JainFirst.Pairwise.OrdinaryStageBase

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripPlanes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripPlanes

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.mem_baseStripPlanes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.mem_baseStripPlanes

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripRead_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripRead_mapsTo

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripRead_symm_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripRead_symm_mapsTo

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripSourceEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripSourceEquiv

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripSourceEquiv_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripSourceEquiv_ae

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripTargetEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripTargetEquiv

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripTargetEquiv_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripTargetEquiv_ae
