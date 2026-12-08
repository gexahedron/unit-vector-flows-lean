module

public import JainFirst.Unconditional.Extraction.FaceAssembly
public import JainFirst.NativeInterface.V2.Rigid
import all JainFirst.Unconditional.Extraction.FaceAssembly
import all JainFirst.Unconditional.Extraction.Interface
import all JainFirst.NativeInterface.V2.Rigid
import all JainFirst.Floer.V2.Bubbling

/-! Exact positive-class and full-map readback, with the stationary branch
left untouched. This contains no analysis or reparametrization. -/

@[expose] public noncomputable section

open TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

open Floer NativeInterface.V2 JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {μ : ∀ a,DiscClass (L a) → ℤ} [Nonempty (FullBuilding D J)]
  {n : ℕ} {X : Fin (n+1) → O}
  {x : ∀ i : Fin n,D.Generators (X i.castSucc) (X i.succ)}
  {z : D.Generators (X 0) (X (Fin.last n))} {B : NativeInterface.RelativeClass L}

/-- Reading a positive tag gives precisely the original summand's class
and the existing positive two-component full building. -/
theorem assembled_positive_actual_face_readback
    (hU : UnaryComponentStable D J)
    (stat : ∀ n (X : Fin (n+1) → O)
      (x : ∀ i : Fin n,D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))),
      Floer.V2.StationaryBubbles D J μ n X x z → FullBuilding D J)
    (f : {e : NativeInterface.CodimensionOneFaces D J μ X x z //
      Floer.V2.stableEndClass D J μ X x z e = B})
    (p : Floer.V2.PositiveBroken D X x z) (hp : f.val = Sum.inl p) :
    Floer.V2.positiveBrokenClass D X x z p = B ∧
      (assembledFaceBuildings D J μ hU stat).toFull n X x z B
        (compactificationFace D J μ X x z B f) = positiveFaceBuilding D J X x z hU p := by
  constructor
  · exact (congrArg (Floer.V2.stableEndClass D J μ X x z) hp).symm.trans f.property
  · exact congrArg (faceMap D J μ hU stat n X x z) hp

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.assembled_positive_actual_face_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.assembled_positive_actual_face_readback
