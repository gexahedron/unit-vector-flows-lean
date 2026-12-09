module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadGapPacking
public import JainFirst.Unconditional.ContinuationBubbles.RescalingFootprintMassBranches

/-! Rebase only the lower bound on a physical packing. Its original
sequence, affine parameters, limiting maps and actual sphere/disc
terminal marks remain authoritative. -/

@[expose] public noncomputable section

open Bornology Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "R2" => (ℝ × ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form} {p : R2} {lo hi : Set M}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

/-- Literal affine readback of the original sphere or Cayley disc. -/
def NativeFrozenBubblePayload.affineMap :
    NativeFrozenBubblePayload D p lo hi → ℂ → M
  | .sphere s _ _ => fun z ↦ s.val (z : OnePoint ℂ)
  | .disc _ _ d _ _ => fun z ↦ d.val ((z - Complex.I) / (z + Complex.I))

def NativeFrozenBubblePayload.affineDomain :
    NativeFrozenBubblePayload D p lo hi → Set ℂ
  | .sphere .. => univ
  | .disc .. => boundaryHalfPlane

def NativeFrozenBubblePayload.markFilter :
    NativeFrozenBubblePayload D p lo hi → Filter ℂ
  | .sphere .. => cocompact ℂ
  | .disc .. => cobounded ℂ ⊓ 𝓟 boundaryHalfPlane

/-- The terminal object is read from precisely this actual physical
chart. In particular a different curve with the same area cannot be
substituted for the chart map or the given marked value. -/
structure FrozenPayloadOnChart (D : ContinuationData form) (p : R2)
    (lo hi K : Set M) (v : ℂ → M) (S : Set ℂ) where
  payload : NativeFrozenBubblePayload D p lo hi
  confined : payload.Confined K
  domain : S = payload.affineDomain
  readback : EqOn payload.affineMap v S
  area : payload.area = ∫ z in S, boundaryAreaDensity form v S z
  mark : Tendsto v payload.markFilter (𝓝 payload.attachmentValue)

/-- Change only the numerical lower bound. Every geometric and analytic
field of the previous packing, including both native tests, is reused. -/
def PhysicalAffinePacking.rebase {u : ℕ → ContinuationStrip D lower upper input output}
    {δ₀ δ : ℝ} {N : ℕ} (P : PhysicalAffinePacking u δ₀ N)
    (hδ : ∀ j, δ ≤ ∫ z in P.domain j, boundaryAreaDensity form (P.map j) (P.domain j) z) :
    PhysicalAffinePacking u δ N :=
  { P with area_gap := hδ }

/-- The fixed threshold belongs to the actual finite family of roots,
not to whichever finite set of bubbles has already been chosen. -/
structure FrozenPayloadRootGap {ι : Type} (D : ι → ContinuationData form)
    (p : ι → R2) (lo hi K : ι → Set M) where
  η : ℝ
  positive : 0 < η
  universal : ∀ i (b : NativeFrozenBubblePayload (D i) (p i) (lo i) (hi i)),
    b.Confined (K i) → η ≤ b.area

/-- Payload-bearing packing on the same sequence as the actual physical
charts. Arbitrary compact tests are retained so later genuine attaching
coordinates may trim the old chart without changing its map. -/
structure FrozenPayloadPackingOn {ι : Type} (D' : ι → ContinuationData form)
    (p : ι → R2) (lo hi K : ι → Set M)
    {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}
    (P : PhysicalAffinePacking u δ N) where
  root : Fin N → ι
  terminal : ∀ j, FrozenPayloadOnChart (D' (root j)) (p (root j))
    (lo (root j)) (hi (root j)) (K (root j)) (P.map j) (P.domain j)
  tests : ∀ j, NativeCompactFootprintReadback u P.subsequence
    (P.center j) (P.scale j) (P.map j) (P.domain j)

variable {ι : Type} {D' : ι → ContinuationData form} {q : ι → R2} {L₀ L₁ K : ι → Set M}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ₀ : ℝ} {N : ℕ}
  {P : PhysicalAffinePacking u δ₀ N}

theorem FrozenPayloadPackingOn.universal_area_gap
    (Q : FrozenPayloadPackingOn D' q L₀ L₁ K P) (g : FrozenPayloadRootGap D' q L₀ L₁ K) :
    ∀ j, g.η ≤ ∫ z in P.domain j, boundaryAreaDensity form (P.map j) (P.domain j) z :=
  fun j ↦ (g.universal (Q.root j) (Q.terminal j).payload (Q.terminal j).confined).trans_eq
    (Q.terminal j).area

/-- Rebase an original completed packing on a threshold selected before
any descendant maps, preserving every original chart and terminal object. -/
def FrozenPayloadPackingOn.rebase (Q : FrozenPayloadPackingOn D' q L₀ L₁ K P)
    (g : FrozenPayloadRootGap D' q L₀ L₁ K) :
    FrozenPayloadPackingOn D' q L₀ L₁ K (P.rebase (Q.universal_area_gap g)) :=
  ⟨Q.root,Q.terminal,Q.tests⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingOn.universal_area_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingOn.universal_area_gap

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingOn.rebase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingOn.rebase
