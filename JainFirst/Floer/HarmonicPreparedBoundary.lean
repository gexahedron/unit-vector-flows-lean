module

public import JainFirst.Floer.HarmonicPreparedFloerGeometry
public import JainFirst.NativeInterface.Data
import all JainFirst.Floer.HarmonicPreparedFloerGeometry
import all JainFirst.Floer.OneNodeHamiltonianModel
import all JainFirst.Floer.PolygonDataTransport
import all JainFirst.Floer.SinglePuncturePairStructures
import all JainFirst.Floer.StablePerturbationDescent

/-! The common compatible structure on the labelled sides of the harmonic base. -/

public noncomputable section

open Complex Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice StableEndHamiltonians

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M}
  (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
  (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2)

local notation "G" => harmonicPreparedFloerGeometry P J hJ degree

/-- The base respects the actual constant brane structure when the given
pair paths have that structure at their appropriate endpoints. -/
theorem harmonicPreparedFloerGeometry_boundaryStructures
    (h₀ : ∀ a b x, (P a b).complexStructure.tangentEndomorphism (0,x) = J.toEndomorphism x)
    (h₁ : ∀ a b x, (P a b).complexStructure.tangentEndomorphism (1,x) = J.toEndomorphism x) :
    BoundaryStructures (G) (fun _ ↦ J) := by
  refine ⟨by simpa only [harmonicPreparedFloerGeometry_pairData] using h₀,
    by simpa only [harmonicPreparedFloerGeometry_pairData] using h₁,?_⟩
  intro n X d i z hz
  rcases n with _ | n
  · have hi : i = 0 := Fin.ext (by have h := i.isLt; omega)
    subst i
    have hB : z ∈ discBoundary := by
      obtain ⟨θ, _, rfl⟩ := hz
      exact mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I θ)
    exact (stableRadialEnds d).singleStructure_boundary (P (X 0) (X 0)) hJ
      (h₀ (X 0) (X 0)) (h₁ (X 0) (X 0)) (d.side_subset_surface 0 hz) hB
  · rcases n with _ | n
    · rw [harmonicPreparedFloerGeometry_unary]
      simpa only [ite_self] using UnaryStrip.polygonData_boundaryStructure
        (P (X 0) (X 1)) d J J (h₀ (X 0) (X 1)) (h₁ (X 0) (X 1)) i hz
    · let hn : 2 ≤ n + 1 + 1 := by omega
      rw [harmonicPreparedFloerGeometry_stable P J hJ degree hn, harmonicPreparedStablePolygonData,
        descendStablePolygonData, PolygonData.pullback_complexStructure, harmonicPreparedNormalizedPolygonData]
      let f := stableNormalizer hn d
      have hf : f.toFun z ∈ (stableNormalizedDomain hn d).val.side i := by
        rw [← stableNormalizer_image_side hn d i]
        exact ⟨z,hz,rfl⟩
      exact (harmonicAffineEndRadii (stableNormalizedDomain hn d).val hn).polygonDataWithPairStructures_boundary
        (pathStripData P X) hJ
        (fun j ↦ by cases j using Fin.cases <;> simp [pathStripData,h₀])
        (fun j ↦ by cases j using Fin.cases <;> simp [pathStripData,h₁]) i hf

end JainFirst.NativeInterface.V2
