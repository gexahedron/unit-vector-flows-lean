module

public import JainFirst.Floer.CompatibleStructureGluing
public import JainFirst.Floer.SimplexMaskWeights

/-! Actual compatible structures on signed neighborhoods with overlapping unit-interval masks. -/

open Bundle Set TauCeti
open scoped BigOperators ContDiff Manifold

public noncomputable section

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  [Fintype ι] (h₀ : σ.Compatible J₀)

/-- An actual compatible interpolation for every finite vector of masks. -/
def simplexMaskStructure (J : ι → SmoothAlmostComplexStructure I M) (hJ : ∀ i, σ.Compatible (J i))
    (a : ι → ℝ) (ha : ∀ i, a i ∈ Icc 0 1) : SmoothAlmostComplexStructure I M :=
  compatibleStructureBlend (ι := Option ι) h₀ (fun i ↦ i.elim J₀ J)
    (fun i ↦ by cases i with | none => exact h₀ | some j => exact hJ j)
    (simplexMaskWeight a) (simplexMaskWeight_nonneg a (fun i ↦ (ha i).1) fun i ↦ (ha i).2)
    (simplexMaskWeight_sum a)

theorem simplexMaskStructure_compatible (J : ι → SmoothAlmostComplexStructure I M)
    (hJ : ∀ i, σ.Compatible (J i)) (a : ι → ℝ) (ha : ∀ i, a i ∈ Icc 0 1) :
    σ.Compatible (simplexMaskStructure h₀ J hJ a ha) := by
  unfold simplexMaskStructure
  exact compatibleStructureBlend_compatible _ _ _ _ _ _

/-- On genuine fibres with disjoint support, the signed formula has exactly the original
masked Cayley sum. -/
theorem simplexMaskStructure_cayley_of_disjoint (J : ι → SmoothAlmostComplexStructure I M)
    (hJ : ∀ i, σ.Compatible (J i)) (a : ι → ℝ) (ha : ∀ i, a i ∈ Icc 0 1)
    (hSep : ∀ i j, i ≠ j → a i ≠ 0 → a j = 0) (x : M) :
    (J₀.almostComplexStructureAt x).cayley
      ((simplexMaskStructure h₀ J hJ a ha).almostComplexStructureAt x) =
      ∑ i, a i • (J₀.almostComplexStructureAt x).cayley ((J i).almostComplexStructureAt x) := by
  rw [simplexMaskStructure, compatibleStructureBlend_cayley, Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, AlmostComplexStructure.cayley_self, smul_zero, zero_add,
    simplexMaskWeight_eq_of_disjoint a hSep]

/-- The same signed formula is jointly smooth along the actual prescribed target sections. -/
theorem simplexMaskStructure_family_contMDiffAt
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (J : ι → A → SmoothAlmostComplexStructure I M) (hJ : ∀ i a, σ.Compatible (J i a))
    (a : A → ι → ℝ) (ha : ∀ p i, a p i ∈ Icc 0 1) {p : A × M}
    (haSmooth : ∀ i, ContDiffAt ℝ ∞ (fun q ↦ a q i) p.1)
    (hJSmooth : ∀ i, ContMDiffAt (𝓘(ℝ,A).prod I) (I.prod 𝓘(ℝ,E →L[ℝ] E)) ∞
      (fun q : A × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        ((J i q.1).toEndomorphism q.2)) p) :
    ContMDiffAt (𝓘(ℝ,A).prod I) (I.prod 𝓘(ℝ,E →L[ℝ] E)) ∞
      (fun q : A × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        ((simplexMaskStructure h₀ (fun i ↦ J i q.1) (fun i ↦ hJ i q.1) (a q.1) (ha q.1)).toEndomorphism q.2)) p := by
  unfold simplexMaskStructure
  refine compatibleStructureBlend_contMDiffAt (ι := Option ι) h₀
    (fun i (q : A × M) ↦ i.elim J₀ fun j ↦ J j q.1)
    (fun i q ↦ by cases i with | none => exact h₀ | some j => exact hJ j q.1)
    (fun i q ↦ simplexMaskWeight (a q.1) i)
    (fun i q ↦ simplexMaskWeight_nonneg _ (fun j ↦ (ha q.1 j).1) (fun j ↦ (ha q.1 j).2) i)
    (fun q ↦ simplexMaskWeight_sum (a q.1)) contMDiffAt_snd (fun i ↦ ?_) (fun i ↦ ?_)
  · exact (simplexMaskWeight_contDiffAt a haSmooth i).contMDiffAt.comp p contMDiffAt_fst
  · cases i with
    | none => exact (J₀.toEndomorphism.contMDiff p.2).comp p contMDiffAt_snd
    | some i => exact hJSmooth i

end JainFirst.Floer

