module

public import JainFirst.Unconditional.Extraction.InteriorBuildings
public import JainFirst.Unconditional.Extraction.Interface
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Unconditional.Extraction.Interface

/-!
# Gate 3: the assembled face buildings and the remaining Gate 3 clauses

The positive-face buildings (`PositiveFaceBuildings`) and the interior buildings
(`InteriorBuildings`) are combined with a supplied assignment `stat` for the unary
stationary-bubble faces into one `FaceBuildings D J μ`. `gate3Accepted_of_assembled` proves
that `FaceBuildings.Gate3Accepted` then reduces to exactly four open inputs:

* `UnaryComponentStable D J` (G3-F1);
* realization and class of the stationary-bubble faces by `stat` (G3-F, stationary part);
* injectivity of the full-building map (G3-INV);
* exhaustion of limits of admissible sequences by retained faces (G3-X).

All positive-face realization and class clauses, and all interior realization and class
clauses, are discharged by the constructions. Conditional adapter.
-/

public noncomputable section

open Function Set TauCeti JainFirst.Floer
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction

open JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : NativeInterface.Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)
  (μ : ∀ a, DiscClass (L a) → ℤ)

/-- The face map: constructed positive faces and supplied stationary faces. -/
def faceMap (hU : UnaryComponentStable D J)
    (stat : ∀ n (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))),
      Floer.V2.StationaryBubbles D J μ n X x z → FullBuilding D J) :
    ∀ n (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))),
      NativeInterface.CodimensionOneFaces D J μ X x z → FullBuilding D J :=
  fun _ X x z ↦ Sum.elim (positiveFaceBuilding D J X x z hU) (stat _ X x z)

/-- The assembled interior and face buildings. -/
def assembledFaceBuildings [Nonempty (FullBuilding D J)] (hU : UnaryComponentStable D J)
    (stat : ∀ n (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))),
      Floer.V2.StationaryBubbles D J μ n X x z → FullBuilding D J) :
    FaceBuildings D J μ :=
  (interiorMap D J hU, faceMap D J μ hU stat)

/-- Gate 3 acceptance of the assembled buildings from the four remaining inputs. -/
theorem gate3Accepted_of_assembled [Nonempty (FullBuilding D J)]
    (hU : UnaryComponentStable D J)
    (stat : ∀ n (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))),
      Floer.V2.StationaryBubbles D J μ n X x z → FullBuilding D J)
    (hstat : ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))) (f : Floer.V2.StationaryBubbles D J μ n X x z),
      FaceRealization D J μ X x z (Sum.inr f) (stat n X x z f) ∧
        (stat n X x z f).class D J = Floer.V2.stationaryBubbleClass D J μ n X x z f)
    (hinj : ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))) (B : NativeInterface.RelativeClass L),
      Injective ((assembledFaceBuildings D J μ hU stat).toFull n X x z B))
    (hexh : ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))) (B : NativeInterface.RelativeClass L) u b,
      (∀ m, u m ∈ admissible D X x z B) → FullConverges D J X x z u b →
        0 < b.out.val.edges → ∃ f, faceMap D J μ hU stat n X x z f = b) :
    (assembledFaceBuildings D J μ hU stat).Gate3Accepted := by
  unfold FaceBuildings.Gate3Accepted
  intro n hn X x z B
  refine ⟨hinj n hn X x z B, ?_, ?_, ?_, ?_, hexh n hn X x z B⟩
  · rintro (f | f)
    · exact positiveFace_faceRealization D J X x z μ hU f
    · exact (hstat n hn X x z f).1
  · rintro (f | f)
    · exact positiveFace_class D J X x z hU f
    · exact (hstat n hn X x z f).2
  · exact interiorMap_interiorRealization D J hU μ hn B _
  · exact interiorMap_class D J hU hn

end JainFirst.Unconditional.Extraction
