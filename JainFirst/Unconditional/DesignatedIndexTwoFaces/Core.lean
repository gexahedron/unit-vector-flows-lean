module

public import JainFirst.Unconditional.NativeStripConvergence.Carriers
public import JainFirst.Floer.V2.Bubbling
import all JainFirst.Floer.V2.Bubbling

/-! Native face finiteness passes through the actual unary quotient
homeomorphism. The rigid faces are elements of the native polygon
quotients; the stationary faces retain the original one-marked
evaluation fibres and the equality of the two end chords. -/

@[expose] public noncomputable section

open Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedIndexTwoFaces

open Floer Floer.V2 Floer.SplitProduct NativeInterface.V2 Unconditional.NativeStripConvergence

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {a b : O}

/-- A finite collection of original middle chords and finite complete
isolated orbits gives finiteness of the actual native positive faces.
The map uses the chart determined by the given native unary data. -/
theorem finite_native_positive_broken
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a,b] d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
    (d : PolygonDomain 1) (hLa : IsClosed (L a)) (hLb : IsClosed (L b))
    (input output : D.Generators a b)
    (hChord : Finite (D.Generators a b))
    (hRigid : ∀ x y : D.Generators a b, Finite (IsolatedStrip x y)) :
    Finite (PositiveBroken D ![a,b] (unaryInputs D a b input) output) := by
  let : Finite (D.Generators a b) := hChord
  let (x y : D.Generators a b) : Finite (IsolatedStrip x y) := hRigid x y
  let carrier := Σ mid : D.Generators a b, IsolatedStrip mid output × IsolatedStrip input mid
  let f : carrier → PositiveBroken D ![a,b] (unaryInputs D a b input) output :=
    fun q ↦ isolatedFace hData d hLa hLb q.1 q.2.1 q.2.2
  have hf : Function.Surjective f := by
    intro face
    obtain ⟨mid,q₀,q₁,hf⟩ := exists_isolatedFace hData d hLa hLb face
    exact ⟨⟨mid,q₀,q₁⟩,hf.symm⟩
  exact Finite.of_surjective f hf

/-- Finiteness of the actual unary stationary faces is inherited by the
literal equality-of-chords subtype of the two marked evaluation fibres. -/
theorem finite_native_stationary_bubbles
    (J : O → SmoothAlmostComplexStructure I M)
    (μ : ∀ j, DiscClass (L j) → ℤ)
    (input output : D.Generators a b)
    (hLo : Finite (MaslovTwoEvaluationFiber (J a) (μ a) ⟨output.val chordStart,output.property.1⟩))
    (hHi : Finite (MaslovTwoEvaluationFiber (J b) (μ b) ⟨output.val chordFinish,output.property.2.1⟩)) :
    Finite (StationaryBubbles D J μ 1 ![a,b] (unaryInputs D a b input) output) := by
  let := hLo
  let := hHi
  rw [StationaryBubbles]
  change Finite (StationaryBubbleAt D J μ a b input output)
  unfold StationaryBubbleAt
  infer_instance

end JainFirst.Unconditional.DesignatedIndexTwoFaces

/-- info: 'JainFirst.Unconditional.DesignatedIndexTwoFaces.finite_native_positive_broken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedIndexTwoFaces.finite_native_positive_broken

/-- info: 'JainFirst.Unconditional.DesignatedIndexTwoFaces.finite_native_stationary_bubbles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedIndexTwoFaces.finite_native_stationary_bubbles
