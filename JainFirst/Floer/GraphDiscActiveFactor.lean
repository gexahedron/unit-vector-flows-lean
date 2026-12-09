module

public import JainFirst.Floer.GraphDiscPiSlicedSection
import all JainFirst.Floer.GraphDiscPiSlicedSection

/-!
# Selecting a whole regular family with one retained active factor

The active factor is chosen with its source normalization first. The
other factors are chosen once, and the same family is used for the tube,
physical residual, full derivative and marked-source slice.
-/

public noncomputable section

open Function Manifold Set TauCeti
open JainFirst.Floer
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Choose the active factor once with its actual source normalization,
then construct the original whole product from that same family. -/
theorem exists_graphDiscPiSlicedRegularSection_of_active
    (P : ι → ℂ → Submodule ℝ E)
    (A : ι → SmoothAlmostComplexStructure I M)
    (J : SmoothAlmostComplexStructure (ModelWithCorners.pi fun _ : ι ↦ I) (ι → M))
    (hJ : ∀ (y : ι → M) (v : TangentSpace (ModelWithCorners.pi fun _ : ι ↦ I) y) i,
      J y v i = A i (y i) (v i))
    (centre : ι → ℂ → M) (support : ι → Set M) (k : ι → ℤ) (a : ι)
    (hex : ∀ i, Nonempty (GraphDiscRegularSection (p := p)
      (P i) (A i) (centre i) (support i) (k i)))
    (ha : Nonempty (GraphDiscSlicedRegularSection (p := p)
      (P a) (A a) (centre a) (support a) (k a))) :
    Nonempty (GraphDiscSlicedRegularSection (p := p) (graphDiscPiPlanes P) J
      (fun z i ↦ centre i z) (Set.pi Set.univ support) (∑ i, k i)) := by
  classical
  obtain ⟨da⟩ := ha
  let d : ∀ i, GraphDiscRegularSection (p := p)
      (P i) (A i) (centre i) (support i) (k i) := fun i ↦
    if hi : i = a then hi ▸ da.toGraphDiscRegularSection else Classical.choice (hex i)
  have hda : d a = da.toGraphDiscRegularSection := by
    simp only [d, dite_eq_left rfl]
  have N : GraphDiscSliceNormalization (d a).linearization := by
    rw [hda]
    exact da.normalization
  exact exists_graphDiscPiSlicedRegularSection P A J hJ centre support k d a N

end JainFirst.NativeInterface.V2
