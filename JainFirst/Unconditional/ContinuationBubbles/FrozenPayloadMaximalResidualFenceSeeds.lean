module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadMaximalResidualFence
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleRootPacking

/-! Exact seed data from native compact and cylindrical root payloads
certifies the signed source fences required by physical maximality. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "R2" => (ℝ × ℝ)

/-- Either native source in the exact signed physical rescaling
contains the inverse image of the original strip. In the plane
case this is automatic; in the half-plane case it comes from
the actual anchored edge and sign. -/
theorem native_signed_root_source_fence (edge : Option Bool)
    {a : ℕ → ℝ} {c : ℕ → ℂ} {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) :
    NativeAffineSourceFence (fun n ↦ compactRootPhysicalCenter edge (a n) (c n))
      (fun n ↦ compactRootSignedScale edge (ε n)) (compactRootDomain edge) := by
  cases edge with
  | none => exact fun _ _ _ ↦ mem_univ _
  | some t => exact native_boundary_chart_source_fence t hε

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {ι : Type} {D' : ι → ContinuationData form} {p : ι → R2} {lo hi K : ι → Set M}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {δ₀ : ℝ} {N₀ : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}

/-- The exact centre, sign and source-domain equations delivered by
the initial native root packings give true source fences on the same
seed, without choosing another centre, edge or affine scale. -/
theorem native_packing_fences_of_literal_roots
    (edge : Fin N₀ → Option Bool) (a : Fin N₀ → ℕ → ℝ)
    (c : Fin N₀ → ℕ → ℂ) (ε : Fin N₀ → ℕ → ℝ)
    (hε : ∀ i n, 0 < ε i n)
    (hC : ∀ i n, P₀.center i n = compactRootPhysicalCenter (edge i) (a i n) (c i n))
    (hR : ∀ i n, P₀.scale i n = compactRootSignedScale (edge i) (ε i n))
    (hS : ∀ i, P₀.domain i = compactRootDomain (edge i)) :
    ∀ i, NativeAffineSourceFence (P₀.center i) (P₀.scale i) (P₀.domain i) := by
  intro i
  rw [funext (hC i),funext (hR i),hS i]
  exact native_signed_root_source_fence (edge i) (hε i)

/-- An actual fixed-boundary or cylindrical seed and its exact signed
physical data admit a maximal fenced physical enlargement without
replacing any of the initial terminal curves or their marks. -/
theorem exists_maximal_fenced_payload_packing_of_literal_roots
    (Q₀ : FrozenPayloadPackingOn D' p lo hi K P₀) (g : FrozenPayloadRootGap D' p lo hi K)
    (edge : Fin N₀ → Option Bool) (a : Fin N₀ → ℕ → ℝ)
    (c : Fin N₀ → ℕ → ℂ) (ε : Fin N₀ → ℕ → ℝ)
    (hε : ∀ i n, 0 < ε i n)
    (hC : ∀ i n, P₀.center i n = compactRootPhysicalCenter (edge i) (a i n) (c i n))
    (hR : ∀ i n, P₀.scale i n = compactRootSignedScale (edge i) (ε i n))
    (hS : ∀ i, P₀.domain i = compactRootDomain (edge i))
    {B : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ᶠ n in atTop, (u n).energy ≤ B) :
    ∃ (N : ℕ) (P : PhysicalAffinePacking u g.η N) (Q : FrozenPayloadPackingTrimmed D' p lo hi K P),
      Nonempty (FrozenPayloadTrimmedPackingRetains (FrozenPayloadPackingTrimmed.ofFull Q₀) Q) ∧ N₀ ≤ N ∧
      (∀ j, NativeAffineSourceFence (P.center j) (P.scale j) (P.domain j)) ∧
      FrozenPayloadFencedPackingCardMaximal (FrozenPayloadPackingTrimmed.ofFull Q₀) g N := by
  exact exists_maximal_fenced_frozen_payload_packing (FrozenPayloadPackingTrimmed.ofFull Q₀) g
    (native_packing_fences_of_literal_roots edge a c ε hε hC hR hS) hB₀ hB

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_signed_root_source_fence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_signed_root_source_fence

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_packing_fences_of_literal_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_packing_fences_of_literal_roots

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_maximal_fenced_payload_packing_of_literal_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_maximal_fenced_payload_packing_of_literal_roots
