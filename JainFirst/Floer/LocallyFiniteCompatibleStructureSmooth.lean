module

public import JainFirst.Floer.LocallyFiniteCompatibleStructureBlend
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CayleyPath
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-! Smoothness of the actual locally finite Cayley blend in any source chart. -/

open Bundle Filter Function Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false

variable {E H M ι X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace X]
  {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  (h₀ : σ.Compatible J₀) (J : ι → X → SmoothAlmostComplexStructure I M)
  (hJ : ∀ i x, σ.Compatible (J i x)) (a : ι → X → ℝ)
  (ha : ∀ i x, 0 ≤ a i x) (hs : ∀ x, ∑ᶠ i, a i x = 1)
  (hf : ∀ x, (support (fun i ↦ a i x)).Finite)

/-- Smoothness within a chart domain uses only candidates whose closed support meets the point.
The reader into the space of indices needs continuity, so the latter space need not carry a
manifold structure. -/
theorem locallyFiniteCompatibleStructureBlend_contMDiffWithinAt
    {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    {IN : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
    {S : Set N} {q : N} (hq : q ∈ S) {c : N → X} {b : N → M}
    (hLoc : LocallyFinite (fun i ↦ tsupport (a i))) (hc : ContinuousWithinAt c S q)
    (hb : ContMDiffWithinAt IN I ∞ b S q)
    (haSmooth : ∀ i, c q ∈ tsupport (a i) →
      ContMDiffWithinAt IN 𝓘(ℝ) ∞ (fun z ↦ a i (c z)) S q)
    (hJSmooth : ∀ i, c q ∈ tsupport (a i) →
      ContMDiffWithinAt IN (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun z ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (b z)
          ((J i (c z)).toEndomorphism (b z))) S q) :
    ContMDiffWithinAt IN (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun z ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (b z)
        ((locallyFiniteCompatibleStructureBlend h₀ J hJ a ha hs hf (c z)).toEndomorphism (b z)))
      S q := by
  classical
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let t : Finset ι := (hLoc.point_finite (c q)).toFinset
  have ht (i : ι) : i ∈ t ↔ c q ∈ tsupport (a i) := Set.Finite.mem_toFinset _
  have hact : ∀ᶠ z in 𝓝[S] q, ∀ i, a i (c z) ≠ 0 → i ∈ t := by
    filter_upwards [hc.eventually (hLoc.eventually_subset (fun _ ↦ isClosed_closure) (c q))]
      with z hz i hi
    exact (ht i).2 (hz (subset_tsupport (a i) hi))
  rw [contMDiffWithinAt_hom_bundle]
  refine ⟨hb, ?_⟩
  let e := trivializationAt E (TangentSpace I) (b q)
  let coord (x : M) (A : TangentSpace I x →L[ℝ] TangentSpace I x) :=
    ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) (b q) x (b q) x A
  have hconj {x : M} (hx : x ∈ e.baseSet) (A : TangentSpace I x →L[ℝ] TangentSpace I x) :
      coord x A = (e.continuousLinearEquivAt ℝ x hx).conjContinuousAlgEquiv A :=
    ContinuousLinearMap.inCoordinates_eq_conjContinuousAlgEquiv hx A
  have hbq : b q ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) (b q)
  let A (z : N) := coord (b z) (J₀.toEndomorphism (b z))
  let B (i : ι) (z : N) := coord (b z) ((J i (c z)).toEndomorphism (b z))
  let C (z : N) := ∑ i ∈ t, a i (c z) • cayleyFormula (A z) (B i z)
  let Cf (z : N) : TangentSpace I (b z) →L[ℝ] TangentSpace I (b z) :=
    ∑ᶠ i, a i (c z) • cayleyFormula (J₀.toEndomorphism (b z)) ((J i (c z)).toEndomorphism (b z))
  have hA : ContMDiffWithinAt IN 𝓘(ℝ, E →L[ℝ] E) ∞ A S q :=
    ((contMDiffWithinAt_hom_bundle _).1
      ((J₀.toEndomorphism.contMDiff (b q)).comp_contMDiffWithinAt q hb)).2
  have hB (i : ι) (hi : i ∈ t) : ContMDiffWithinAt IN 𝓘(ℝ, E →L[ℝ] E) ∞ (B i) S q :=
    ((contMDiffWithinAt_hom_bundle _).1 (hJSmooth i ((ht i).1 hi))).2
  have hC : ContMDiffWithinAt IN 𝓘(ℝ, E →L[ℝ] E) ∞ C S q := by
    refine contMDiffWithinAt_finsetSum fun i hi ↦ (haSmooth i ((ht i).1 hi)).smul ?_
    have hu : IsUnit (1 - A q * B i q) :=
      h₀.isUnit_one_sub_inCoordinates_mul (hJ i (c q)).tames (b q)
    exact (UREG.contDiffAt_cayleyFormula hu).comp_contMDiffWithinAt
      (f := fun z ↦ (A z, B i z)) (hA.prodMk_space (hB i hi))
  have hcoordC {z : N} (hz : b z ∈ e.baseSet) (h : ∀ i, a i (c z) ≠ 0 → i ∈ t) :
      coord (b z) (Cf z) = C z := by
    have hsupp : support (fun i ↦ a i (c z) •
        cayleyFormula (J₀.toEndomorphism (b z)) ((J i (c z)).toEndomorphism (b z))) ⊆ ↑t := by
      intro i hi
      apply h i
      intro hzero
      exact hi (show a i (c z) • cayleyFormula (J₀.toEndomorphism (b z))
        ((J i (c z)).toEndomorphism (b z)) = 0 by rw [hzero, zero_smul])
    dsimp only [Cf]
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    simp only [hconj hz, map_sum, map_smul, map_cayleyFormula, C, A, B]
  have hFibre (z : N) := locallyFiniteCompatibleStructureBlend_toEndomorphism
    h₀ J hJ a ha hs hf (c z) (b z)
  have hUnit : IsUnit (1 - C q) := by
    let φ := (e.continuousLinearEquivAt ℝ (b q) hbq).conjContinuousAlgEquiv
    rw [← hcoordC hbq (fun i hi ↦ (ht i).2 (subset_tsupport (a i) hi)), hconj hbq,
      ← map_one φ, ← map_sub]
    exact (hFibre q).2.map φ
  have hSmooth := (UREG.contDiffAt_inverseCayleyFormula hUnit).comp_contMDiffWithinAt
    (f := fun z ↦ (A z, C z)) (hA.prodMk_space hC)
  apply hSmooth.congr_of_eventuallyEq_of_mem _ hq
  have hmem : ∀ᶠ z in 𝓝[S] q, b z ∈ e.baseSet :=
    hb.continuousWithinAt.eventually (e.open_baseSet.mem_nhds hbq)
  filter_upwards [hact, hmem] with z hz hbase
  change coord (b z) _ = UREG.inverseCayleyFormula (A z) (C z)
  have hfz := (hFibre z).1
  change _ = UREG.inverseCayleyFormula (J₀.toEndomorphism (b z)) (Cf z) at hfz
  rw [hfz, hconj hbase]
  exact (UREG.map_inverseCayleyFormula
    (e.continuousLinearEquivAt ℝ (b z) hbase).conjContinuousAlgEquiv.toRingEquiv _ _).trans
      (congrArg₂ UREG.inverseCayleyFormula (hconj hbase _).symm
        ((hconj hbase _).symm.trans (hcoordC hbase hz)))

end JainFirst.Floer

