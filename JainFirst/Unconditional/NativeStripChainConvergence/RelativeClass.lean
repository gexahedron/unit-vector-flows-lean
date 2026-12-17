module

public import JainFirst.NativeInterface.V2.UnaryConfigurationFill
public import JainFirst.Floer.StripClassCore
import all JainFirst.Floer.StripClassCore
import all JainFirst.StripRelativeClassSquareCore
import all JainFirst.NativeInterface.V2.Milestones

/-! The two labelled strip sides map to the geometry's actual lower and
upper labels. This also covers a self-pair, without identifying the two
strip-side labels before applying the genuine relative-class map. -/

@[expose] public noncomputable section

open CategoryTheory Convexity Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeStripChainConvergence

open JainFirst.Floer JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

variable {M O : Type} [MetricSpace M] (L : O → Set M) (a b : O)

def sideLabel : Bool → O := Bool.rec a b

theorem sideMapsTo (side : Bool) :
    MapsTo (TopCat.ofHom (ContinuousMap.id M)) (stripLabels (L a) (L b) side)
      (L (sideLabel a b side)) := by
  cases side <;> intro x hx <;> exact hx

/-- The ambient identity and the two genuine side labels give an additive
map on relative classes. -/
def stripClassIntoLabels :
    PolygonClass (TopCat.of M) (stripLabels (L a) (L b)) ⟶
      PolygonClass (TopCat.of M) L :=
  PolygonClass.map (stripLabels (L a) (L b)) L
    (X := TopCat.of M) (Y := TopCat.of M) (TopCat.ofHom (ContinuousMap.id M))
    (sideLabel a b) (sideMapsTo L a b)

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (D : NativeInterface.Geometry (form := form) L)
  {i o : D.Generators a b}

theorem stripClassIntoLabels_eq (u : Strip (D.pairData a b) i o) :
    stripClassIntoLabels L a b u.polygonClass = stripClassWithLabels D a b u := by
  unfold stripClassIntoLabels Floer.Strip.polygonClass stripClassWithLabels
  rw [PolygonClass.map_ofChains]
  simp only [map_sub]
  rw [PolygonClass.labelledMap_side, PolygonClass.labelledMap_side]
  have hid₀ : PolygonClass.labelRestriction (stripLabels (L a) (L b)) L
      (X := TopCat.of M) (Y := TopCat.of M) (TopCat.ofHom (ContinuousMap.id M))
      (sideLabel a b) (sideMapsTo L a b) false = 𝟙 (TopCat.of (L a)) := by
    ext z
    rfl
  have hid₁ : PolygonClass.labelRestriction (stripLabels (L a) (L b)) L
      (X := TopCat.of M) (Y := TopCat.of M) (TopCat.ofHom (ContinuousMap.id M))
      (sideLabel a b) (sideMapsTo L a b) true = 𝟙 (TopCat.of (L b)) := by
    ext z
    rfl
  have hsimplex {Z : Type} [TopologicalSpace Z] {n : ℕ}
      (f : C(StdSimplex ℝ (Fin (n + 1)), Z)) :
      Floer.simplexChain f = squareSimplexChain (X := TopCat.of Z) f := rfl
  simp only [hsimplex, hid₀, hid₁, chainComplexMap_squareSimplexChain]
  rfl

end JainFirst.Unconditional.NativeStripChainConvergence

/-- info: 'JainFirst.Unconditional.NativeStripChainConvergence.stripClassIntoLabels_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripChainConvergence.stripClassIntoLabels_eq
