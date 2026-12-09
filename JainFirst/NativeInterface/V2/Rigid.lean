module

public import JainFirst.NativeInterface.V2.Analysis
public import JainFirst.NativeInterface.Boundary
public import JainFirst.NativeInterface.Weights
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.V2.Bubbling

/-!
# Projection from the unchanged native rigid carrier

`FloerGeometry.Rigid` is unchanged, re-exported. This projection keeps that V1 carrier
opaque to the runtime representation of the V2 boundary inductives. It changes neither
the carrier nor its topology, class, or isolated-point predicate.
-/

@[expose] public noncomputable section

open TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- Re-export the unchanged native quotient topology without unfolding its carrier. -/
instance nativeModuliTopology (D : Geometry (form := form) L) {n : ℕ}
    (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) : TopologicalSpace (D.Moduli X x z) :=
  Floer.FloerGeometry.moduliTopology D X x z

/-- The actual moduli point of an unchanged native rigid point. -/
@[no_expose] def rigidPoint (D : Geometry (form := form) L) {n : ℕ}
    (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (u : D.Rigid X x z) : D.Moduli X x z :=
  u.val

/-- The unchanged retained boundary inclusion, with its opaque V1 carrier preserved. -/
@[no_expose] def compactificationFace (D : Geometry (form := form) L)
    (J : O → SmoothAlmostComplexStructure I M)
    (μ : ∀ a, Floer.DiscClass (L a) → ℤ) {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (B : RelativeClass L)
    (face : {e : CodimensionOneFaces D J μ X x z //
      Floer.V2.stableEndClass D J μ X x z e = B}) :
    Floer.V2.StableCompactification D J μ X x z B := Sum.inr face

end JainFirst.NativeInterface.V2
