module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscTupleClasswise
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscActiveInversionAllLower
import all JainFirst.Floer.RoundDiscHamiltonianTransportMarked
import all JainFirst.Floer.RoundDiscProductClasswiseAcceptance
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscTupleGeometry

/-! Full native Maslov-two endpoint acceptance on the literal global
Clifford equators of the prescribed-height trine pair: its actual brane,
actual nested target, and actual intrinsic charts. No strip data are chosen. -/

public noncomputable section

open Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Native.Slice.Block
open JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.TrineReindex
open scoped ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 125000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "T" => cliffordTorus (Fin 3)
local notation "T₃" => globalEquators
local notation "B₀" => lowerBrane (0 : ℝ)
local notation "B₁" => trineArcBrane true
local notation "Jπ" => potentialProductStructure (Fin 3)
local notation "J₃" => triangleProductStructure
local notation "φ" => coordinateDiffeomorph
local notation "pt" => roundTorusMovingHemisphereDiscTuplePoint
local notation "μ₃" => roundTorusMovingHemisphereDiscGlobalEquatorMaslov

private theorem tuplePoint_surjective : Function.Surjective pt := by
  intro p
  let x := (φ).symm p.val
  have hx : x ∈ T := (roundTorusMovingHemisphereDiscTuple_mem x).2 (by
    change φ ((φ).symm p.val) ∈ T₃
    rw [(φ).apply_symm_apply]
    exact p.property)
  exact ⟨⟨x, hx⟩, Subtype.ext ((φ).apply_symm_apply p.val)⟩

/-- The six actual reindexed hemisphere classes retain their entire physical
native endpoint charts at every point of the literal upper strip label. -/
theorem roundTorusMovingHemisphereDiscEndpointAcceptance_globalEquatorClass
    (hq : 2 < q) (k : Fin 3 × Bool) (p : T₃) :
    DiscEndpointClasswiseAcceptance (L := T₃) B₁ J₃
      (roundTorusMovingHemisphereDiscTupleClass (Torus.hemisphere k)) p (q : ℝ≥0∞) := by
  obtain ⟨x, rfl⟩ := tuplePoint_surjective p
  exact roundTorusMovingHemisphereDiscTuple_classwise x
    (roundTorusMovingHemisphereDiscEndpointAcceptance_hemisphere hq k x)

/-- Full endpoint acceptance on the actual `globalEquators` target and
`trineArcBrane true`, with its existing intrinsic `extChartAt` atlas and the
round `triangleProductStructure`. This covers every actual Maslov-two
marked fibre, with no supplied regularity, chart or evaluation data. -/
theorem roundTorusMovingHemisphereDiscEndpointAcceptance_globalEquators
    (hq : 2 < q) (p : T₃) :
    DiscEndpointAcceptance (L := T₃) B₁ J₃ μ₃ p (q : ℝ≥0∞) := by
  obtain ⟨x, rfl⟩ := tuplePoint_surjective p
  obtain ⟨_, hE, h₀⟩ := (discEndpointAcceptance_iff_classwise (L := T)
    B₀ Jπ Torus.maslov x (q : ℝ≥0∞)).1 (roundTorusMovingHemisphereDiscEndpointAcceptance_lower hq x)
  refine (discEndpointAcceptance_iff_classwise (L := T₃) B₁ J₃ μ₃ (pt x) (q : ℝ≥0∞)).2
    ⟨trineArcBrane_support true, hE, ?_⟩
  intro γ hγ
  let α := roundTorusMovingHemisphereDiscTuplePreimageClass γ
  have hα : Torus.maslov α = 2 := hγ
  have H := roundTorusMovingHemisphereDiscTuple_classwise x (h₀ α hα)
  rw [roundTorusMovingHemisphereDiscTupleClass_preimage γ] at H
  exact H

end JainFirst.NativeInterface.V2
