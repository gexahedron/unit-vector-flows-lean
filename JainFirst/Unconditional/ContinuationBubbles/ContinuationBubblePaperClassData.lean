module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestOriginalExtraction
public import JainFirst.Floer.StableDiscs
public import JainFirst.Floer.StripClassCore

/-! Class and area handoff from the actual matched continuation
forest. Each disc supplies the oriented relative class on its
own frozen side. Each sphere supplies its actual oriented sphere
class by the relative projection. This is not a class-conservation
statement, and no moving collar identification is selected here. -/

@[expose] public noncomputable section

open CategoryTheory Complex Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles
open Floer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

variable {E H M ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {δ : ℝ} {N : ℕ} {P : PhysicalAffinePacking u δ N}
  {roots : ι → NativeBubbleRootDatum form}
  {D' : ContinuationData form} {p : ℝ × ℝ} {lo hi : Set M}

/-- The two original boundary labels are not identified even if the
underlying subsets agree. Sphere insertion uses the lower summand
for the relative projection of the closed oriented sphere. -/
def NativeFrozenBubblePayload.frozenLabelledClass
    (b : NativeFrozenBubblePayload D' p lo hi) :
    PolygonClass (TopCat.of M) (stripLabels lo hi) :=
  match b with
  | .sphere s _ _ =>
      PolygonClass.disc (X := TopCat.of M) (stripLabels lo hi) false
        ((StableDiscComponent.sphere s :
          StableDiscComponent lo (D'.complexStructure.freezeSmooth p)).relClass)
  | .disc top _ d _ _ =>
      PolygonClass.disc (X := TopCat.of M) (stripLabels lo hi) top
        (by cases top <;> exact d.val.relClass)

theorem NativeFrozenBubblePayload.frozenLabelledClass_disc (top : Bool)
    (hp : p.2 = if top then 1 else 0)
    (d : HolomorphicDisc I (if top then hi else lo) (D'.complexStructure.freezeSmooth p))
    (hn : d.val.Nonconstant) (hpos : 0 < d.val.area form) :
    (NativeFrozenBubblePayload.disc top hp d hn hpos).frozenLabelledClass =
      PolygonClass.disc (X := TopCat.of M) (stripLabels lo hi) top
        (by cases top <;> exact d.val.relClass) := by
  cases top <;> rfl

/-- At each actual rescaled node this class lives in the node's genuine
frozen labelled pair. In particular it need not already be in the
original moving strip's collared class group. -/
def OriginalRescaledMatchedBubbleTrees.frozenNodeClass
    (T : OriginalRescaledMatchedBubbleTrees P roots) (i : Fin N) :
    PolygonClass (TopCat.of M)
      (stripLabels (roots (T.forest.root i)).lower (roots (T.forest.root i)).upper) :=
  (T.forest.bubble i).frozenLabelledClass

theorem OriginalRescaledMatchedBubbleTrees.nodeArea_pos
    (T : OriginalRescaledMatchedBubbleTrees P roots) (i : Fin N) :
    0 < (T.forest.bubble i).area :=
  (T.forest.bubble i).area_pos

/-- Each native fixed-pair bubble may be inserted directly into the
original two labelled sides. Only literal support equalities are
allowed; a moving collar uses a different transport theorem. -/
def OriginalRescaledMatchedBubbleTrees.fixedPairNodeClass
    (T : OriginalRescaledMatchedBubbleTrees P roots) {lo hi : Set M}
    (hLo : ∀ r, (roots r).lower = lo) (hHi : ∀ r, (roots r).upper = hi)
    (i : Fin N) : PolygonClass (TopCat.of M) (stripLabels lo hi) := by
  rw [← hLo (T.forest.root i),← hHi (T.forest.root i)]
  exact T.frozenNodeClass i

/-- The finite class operand of the actual fixed-pair forest. No
equality to the lost class of a strip is asserted. -/
def OriginalRescaledMatchedBubbleTrees.fixedPairBubbleClasses
    (T : OriginalRescaledMatchedBubbleTrees P roots) {lo hi : Set M}
    (hLo : ∀ r, (roots r).lower = lo) (hHi : ∀ r, (roots r).upper = hi) :
    PolygonClass (TopCat.of M) (stripLabels lo hi) :=
  ∑ i, T.fixedPairNodeClass hLo hHi i

private theorem native_bubble_areas_eq_of_same_indexed_payload
    {D' : ι → ContinuationData form} {p : ι → ℝ × ℝ} {lo hi : ι → Set M}
    {r₁ r₂ : Fin N → ι} (hr : r₁ = r₂)
    (b₁ : ∀ i, NativeFrozenBubblePayload (D' (r₁ i)) (p (r₁ i)) (lo (r₁ i)) (hi (r₁ i)))
    (b₂ : ∀ i, NativeFrozenBubblePayload (D' (r₂ i)) (p (r₂ i)) (lo (r₂ i)) (hi (r₂ i)))
    (hb : HEq b₁ b₂) (i : Fin N) : (b₁ i).area = (b₂ i).area := by
  subst r₂
  exact congrArg NativeFrozenBubblePayload.area (congrFun (eq_of_heq hb) i)

/-- The whole actual terminal's positive area is the original chart's
computed area, not the area of some reparametrized class representative. -/
theorem OriginalRescaledMatchedBubbleTrees.nodeArea_eq_original
    {D' : ι → ContinuationData form} {p : ι → ℝ × ℝ} {lo hi K : ι → Set M}
    (Q : FrozenPayloadPackingTrimmed D' p lo hi K P) (filled : ι → M)
    (T : OriginalRescaledMatchedBubbleTrees P (fun r ↦ ⟨D' r,p r,lo r,hi r,filled r⟩))
    (hRoot : T.forest.root = Q.root)
    (hPayload : HEq T.forest.bubble (fun i ↦ (Q.terminal i).payload))
    (i : Fin N) :
    (T.forest.bubble i).area =
      ∫ z in P.domain i, boundaryAreaDensity form (P.map i) (P.domain i) z := by
  exact (native_bubble_areas_eq_of_same_indexed_payload hRoot T.forest.bubble
    (fun j ↦ (Q.terminal j).payload) hPayload i).trans (Q.terminal i).area

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeFrozenBubblePayload.frozenLabelledClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeFrozenBubblePayload.frozenLabelledClass

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeFrozenBubblePayload.frozenLabelledClass_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeFrozenBubblePayload.frozenLabelledClass_disc

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.OriginalRescaledMatchedBubbleTrees.fixedPairBubbleClasses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.OriginalRescaledMatchedBubbleTrees.fixedPairBubbleClasses

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.OriginalRescaledMatchedBubbleTrees.nodeArea_eq_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.OriginalRescaledMatchedBubbleTrees.nodeArea_eq_original
