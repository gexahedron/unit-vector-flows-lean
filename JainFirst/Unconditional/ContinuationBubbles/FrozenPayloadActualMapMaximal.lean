module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalReadback

/-! The real maximizer keeps complete native curve convergence on
the same literal chosen physical charts and original subsequence. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8300000

local notation "R2" => (ℝ × ℝ)
local notation "LInv" => Complex.equivRealProdCLM.symm

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {ι : Type} {D' : ι → ContinuationData form} {p : ι → R2} {lo hi K : ι → Set M}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {δ₀ δ : ℝ} {N₀ N L : ℕ}
  {P₀ : PhysicalAffinePacking u δ₀ N₀} {P : PhysicalAffinePacking u δ N}
  {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀}
  {Q : FrozenPayloadPackingTrimmed D' p lo hi K P}



/-- Exact jets are coupled to the same native curve in this packing.
Shape, root data, terminal maps, marks and test areas all remain
on the original selected subsequence. -/
structure FrozenPayloadPackingActualMaps
    (level : ι → Fin L) (a : Fin L → ℕ → ℝ)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q) where
  shapes : FrozenPayloadPackingNativeShapes level a R
  maps : ∀ j, NativePhysicalAffineMapReadback u P.subsequence
    (P.center j) (P.scale j) (P.map j) (P.domain j) (P.attachment j)

def FrozenPayloadPackingActualMaps.refineOriginal
    {level : ι → Fin L} {a : Fin L → ℕ → ℝ} {R : FrozenPayloadTrimmedPackingRetains Q₀ Q}
    (h : FrozenPayloadPackingActualMaps level a R) {ρ : ℕ → ℕ} (hρ : StrictMono ρ) :
    FrozenPayloadPackingActualMaps level a (R.refineOriginal ρ hρ) :=
  ⟨h.shapes.refineOriginal hρ,fun j ↦ (h.maps j).refine hρ⟩

/-- Card maximality retains one literal original index selection
and only admits shifts of the same ordered levels. -/
def FrozenPayloadActualMapPackingCardMaximal
    (Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀) (g : FrozenPayloadRootGap D' p lo hi K)
    (level : ι → Fin L) (a : Fin L → ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ N' (P' : PhysicalAffinePacking u g.η N') (Q' : FrozenPayloadPackingTrimmed D' p lo hi K P')
    (R' : FrozenPayloadTrimmedPackingRetains Q₀ Q'),
    Nonempty (FrozenPayloadPackingActualMaps level a R') → N' ≤ N

theorem exists_maximal_frozen_actual_map_packing
    (Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀) (g : FrozenPayloadRootGap D' p lo hi K)
    (level : ι → Fin L) (a : Fin L → ℕ → ℝ)
    (seedFence : ∀ j, NativeAffineSourceFence (P₀.center j) (P₀.scale j) (P₀.domain j))
    (seedAnchor : ∀ j, NativeAffineRootAnchor (a (level (Q₀.root j)))
      (P₀.center j) (P₀.scale j) (p (Q₀.root j)))
    (seedShape : ∀ j, NativePhysicalChartShape (P₀.center j) (P₀.scale j) (P₀.domain j))
    (seedMaps : ∀ j, NativePhysicalAffineMapReadback u P₀.subsequence
      (P₀.center j) (P₀.scale j) (P₀.map j) (P₀.domain j) (P₀.attachment j))
    {B : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ᶠ n in atTop, (u n).energy ≤ B) :
    ∃ (N : ℕ) (P : PhysicalAffinePacking u g.η N) (Q : FrozenPayloadPackingTrimmed D' p lo hi K P)
      (R : FrozenPayloadTrimmedPackingRetains Q₀ Q),
      N₀ ≤ N ∧ Nonempty (FrozenPayloadPackingActualMaps level a R) ∧
      FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N := by
  let Admissible (N : ℕ) (P : PhysicalAffinePacking u g.η N) :=
    ∃ (Q : FrozenPayloadPackingTrimmed D' p lo hi K P) (R : FrozenPayloadTrimmedPackingRetains Q₀ Q),
      Nonempty (FrozenPayloadPackingActualMaps level a R)
  have hSeed : Admissible N₀ (P₀.rebase (fun j ↦
    (g.universal (Q₀.root j) (Q₀.terminal j).payload (Q₀.terminal j).confined).trans_eq
      (Q₀.terminal j).area)) :=
    ⟨Q₀.rebase g,FrozenPayloadTrimmedPackingRetains.rebaseSeed Q₀ g,⟨⟨⟨⟨seedFence,seedAnchor⟩,seedShape⟩,seedMaps⟩⟩⟩
  obtain ⟨N,P,⟨Q,R,hAnchors⟩,hSize,hMax⟩ :=
    exists_maximal_physical_affine_packing g.positive hB₀ hB Admissible _ hSeed
  exact ⟨N,P,Q,R,hSize,hAnchors,fun N' P' Q' R' hA ↦ hMax N' P' ⟨Q',R',hA⟩⟩

/-- Native seeds provide anchors via the actual signed source charts
and their pre-existing centre and scale limits, not via an omega
or brane equality substituting for those source limits. -/
theorem exists_maximal_actual_map_packing_of_literal_roots
    (Q₀ : FrozenPayloadPackingOn D' p lo hi K P₀) (g : FrozenPayloadRootGap D' p lo hi K)
    (level : ι → Fin L) (a : Fin L → ℕ → ℝ)
    (edge : Fin N₀ → Option Bool) (c : Fin N₀ → ℕ → ℂ) (ε : Fin N₀ → ℕ → ℝ)
    (hε : ∀ i n, 0 < ε i n) (hε₀ : ∀ i, Tendsto (ε i) atTop (𝓝 0))
    (hc : ∀ i, Tendsto (c i) atTop (𝓝 (LInv (p (Q₀.root i)))))
    (hEdge : ∀ i top, edge i = some top → (p (Q₀.root i)).2 = if top then 1 else 0)
    (hC : ∀ i n, P₀.center i n = compactRootPhysicalCenter
      (edge i) (a (level (Q₀.root i)) n) (c i n))
    (hR : ∀ i n, P₀.scale i n = compactRootSignedScale (edge i) (ε i n))
    (hS : ∀ i, P₀.domain i = compactRootDomain (edge i))
    (seedMaps : ∀ j, NativePhysicalAffineMapReadback u P₀.subsequence
      (P₀.center j) (P₀.scale j) (P₀.map j) (P₀.domain j) (P₀.attachment j))
    {B : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ᶠ n in atTop, (u n).energy ≤ B) :
    ∃ (N : ℕ) (P : PhysicalAffinePacking u g.η N) (Q : FrozenPayloadPackingTrimmed D' p lo hi K P)
      (R : FrozenPayloadTrimmedPackingRetains (FrozenPayloadPackingTrimmed.ofFull Q₀) Q),
      N₀ ≤ N ∧ Nonempty (FrozenPayloadPackingActualMaps level a R) ∧
      FrozenPayloadActualMapPackingCardMaximal (FrozenPayloadPackingTrimmed.ofFull Q₀) g level a N := by
  have hA i : NativeAffineRootAnchor (a (level (Q₀.root i)))
      (P₀.center i) (P₀.scale i) (p (Q₀.root i)) := by
    rw [funext (hC i),funext (hR i)]
    exact native_signed_root_anchor (edge i) (hc i) (hε₀ i) (hEdge i)
  exact exists_maximal_frozen_actual_map_packing (FrozenPayloadPackingTrimmed.ofFull Q₀)
    g level a (native_packing_fences_of_literal_roots edge
      (fun i ↦ a (level (Q₀.root i))) c ε hε hC hR hS) hA
    (fun i ↦ native_literal_root_shape Q₀
      (edge i) (a (level (Q₀.root i))) (c i) (ε i) (hε i) (hC i) (hR i) (hS i)) seedMaps hB₀ hB

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_maximal_frozen_actual_map_packing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_maximal_frozen_actual_map_packing

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_maximal_actual_map_packing_of_literal_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_maximal_actual_map_packing_of_literal_roots

