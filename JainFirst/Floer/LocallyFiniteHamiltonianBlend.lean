module

public import JainFirst.Floer.FiniteWeightedJetLimits
public import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-! Actual locally finite Hamiltonian blends and their spatial jet limits. -/

public noncomputable section

open Filter Function Set
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Floer

variable {ι EA HA A : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  [TopologicalSpace HA] [TopologicalSpace A] [ChartedSpace HA A]
  {IA : ModelWithCorners ℝ EA HA} {U : Set A}
  (W : SmoothPartitionOfUnity ι IA A U)

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- A locally finite partition with weights on the parameter alone. -/
def locallyFiniteWeightedBlend {X : Type*} (F : ι → A → X → B) (a : A) (x : X) : B :=
  ∑ᶠ i, W i a • F i a x

private theorem support_weighted_subset {X : Type*} (F : ι → A → X → B) (a : A) (x : X) :
    Function.support (fun i ↦ W i a • F i a x) ⊆ Function.support (fun i ↦ W i a) := by
  intro i hi h0
  exact hi (by simp [h0])

/-- If every active field has the common value, the actual blend has that value. -/
theorem locallyFiniteWeightedBlend_eq {X : Type*} (F : ι → A → X → B)
    {a : A} (ha : a ∈ U) (x : X) (v : B)
    (h : ∀ i, W i a ≠ 0 → F i a x = v) : locallyFiniteWeightedBlend W F a x = v := by
  unfold locallyFiniteWeightedBlend
  have he (i : ι) : W i a • F i a x = W i a • v := by
    by_cases hi : W i a = 0
    · simp [hi]
    · rw [h i hi]
  simp_rw [he, ← finsum_smul, W.sum_eq_one ha, one_smul]

variable {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  [TopologicalSpace HX] [TopologicalSpace X] [ChartedSpace HX X]
  {IX : ModelWithCorners ℝ EX HX}

/-- Relative smoothness on a product, including source boundary points.
The local field need only be smooth where its weight has topological support. -/
theorem locallyFiniteWeightedBlend_contMDiffOn (F : ι → A → X → B) (S : Set (A × X))
    (hF : ∀ i p, p ∈ S → p.1 ∈ tsupport (W i) →
      ContMDiffWithinAt (IA.prod IX) 𝓘(ℝ,B) ∞ (fun q : A × X ↦ F i q.1 q.2) S p) :
    ContMDiffOn (IA.prod IX) 𝓘(ℝ,B) ∞ (fun p : A × X ↦ locallyFiniteWeightedBlend W F p.1 p.2) S := by
  intro p hp
  obtain ⟨s,hs⟩ := W.locallyFinite.exists_finset_support p.1
  have hNear : ∀ᶠ q : A × X in 𝓝[S] p, Function.support (fun i ↦ W i q.1) ⊆ ↑s :=
    (continuous_fst.continuousWithinAt.tendsto).eventually hs
  have he : (fun q : A × X ↦ locallyFiniteWeightedBlend W F q.1 q.2) =ᶠ[𝓝[S] p]
      (fun q : A × X ↦ ∑ i ∈ s, W i q.1 • F i q.1 q.2) := by
    filter_upwards [hNear] with q hq
    exact finsum_eq_sum_of_support_subset _ ((support_weighted_subset W F q.1 q.2).trans hq)
  refine (contMDiffWithinAt_finsetSum (fun i hi ↦ ?_)).congr_of_eventuallyEq_of_mem he hp
  by_cases hts : p.1 ∈ tsupport (W i)
  · have hW : ContMDiff (IA.prod IX) 𝓘(ℝ) ∞ (fun q : A × X ↦ W i q.1) :=
      (W i).contMDiff.comp contMDiff_fst
    exact (hW p).contMDiffWithinAt.smul (hF i p hp hts)
  · have hOpen : ((tsupport (W i))ᶜ : Set A) ∈ 𝓝 p.1 :=
      (isClosed_tsupport (W i)).isOpen_compl.mem_nhds hts
    have hw : ∀ᶠ q : A × X in 𝓝[S] p, q.1 ∉ tsupport (W i) :=
      (continuous_fst.continuousWithinAt.tendsto).eventually hOpen
    refine (contMDiffWithinAt_const (c := (0 : B))).congr_of_eventuallyEq_of_mem ?_ hp
    filter_upwards [hw] with q hq
    have h0 : W i q.1 = 0 := notMem_support.mp (fun h ↦ hq (subset_tsupport _ h))
    rw [h0,zero_smul]

/-- Form the actual locally finite covector before evaluating a source tangent. -/
def locallyFiniteHamiltonianForm (F : ι → A → X → ℂ →L[ℝ] ℝ) (a : A) (x : X) : ℂ →L[ℝ] ℝ :=
  locallyFiniteWeightedBlend W F a x

omit [TopologicalSpace X] in
theorem locallyFiniteHamiltonianForm_apply (F : ι → A → X → ℂ →L[ℝ] ℝ)
    (a : A) (x : X) (v : ℂ) :
    locallyFiniteHamiltonianForm W F a x v =
      locallyFiniteWeightedBlend W (fun i a x ↦ F i a x v) a x := by
  have hF : HasFiniteSupport (fun i ↦ W i a • F i a x) :=
    (W.locallyFinite.point_finite a).subset (support_weighted_subset W F a x)
  let eval : (ℂ →L[ℝ] ℝ) →+ ℝ := (ContinuousLinearMap.apply ℝ ℝ v).toAddMonoidHom
  have hEval (K : ℂ →L[ℝ] ℝ) : eval K = K v := by
    change ContinuousLinearMap.apply ℝ ℝ v K = K v
    exact ContinuousLinearMap.apply_apply v K
  simpa only [locallyFiniteHamiltonianForm,locallyFiniteWeightedBlend,hEval,smul_apply] using
    eval.map_finsum hF

/-- The actual Hamiltonian coefficients have joint relative smoothness. -/
theorem locallyFiniteHamiltonianForm_contMDiffOn (F : ι → A → X → ℂ →L[ℝ] ℝ)
    (S : Set (A × X)) (v : ℂ)
    (hF : ∀ i p, p ∈ S → p.1 ∈ tsupport (W i) →
      ContMDiffWithinAt (IA.prod IX) 𝓘(ℝ) ∞ (fun q : A × X ↦ F i q.1 q.2 v) S p) :
    ContMDiffOn (IA.prod IX) 𝓘(ℝ) ∞ (fun p : A × X ↦ locallyFiniteHamiltonianForm W F p.1 p.2 v) S :=
  (locallyFiniteWeightedBlend_contMDiffOn W (fun i a x ↦ F i a x v) S hF).congr
    (fun p _ ↦ locallyFiniteHamiltonianForm_apply W F p.1 p.2 v)

variable {Y K : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A convergent parameter sequence sees finitely many active weights.
Its actual blended spatial jets have the common active limit. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_locallyFiniteBlend {S L : Set Y} {l : Filter K}
    (as : K → A) (a₀ : A) (ha : Tendsto as l (𝓝 a₀)) (hU : ∀ᶠ k in l, as k ∈ U)
    (hS : UniqueDiffOn ℝ S) (hL : L ⊆ S) (r : ℕ)
    (F : ι → K → Y → B) (g : Y → B)
    (hs : ∀ᶠ k in l, ∀ i, W i (as k) ≠ 0 → ∀ x ∈ L, ContDiffWithinAt ℝ r (F i k) S x)
    (h : ∀ i ε, 0 < ε → ∀ᶠ k in l, W i (as k) ≠ 0 → ∀ x ∈ L,
      dist (iteratedFDerivWithin ℝ r (F i k) S x) (iteratedFDerivWithin ℝ r g S x) < ε) :
    TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r (fun x ↦ ∑ᶠ i, W i (as k) • F i k x) S)
      (iteratedFDerivWithin ℝ r g S) l L := by
  obtain ⟨s,hNear⟩ := W.locallyFinite.exists_finset_support a₀
  have hFinite := ha.eventually hNear
  have hw : ∀ᶠ k in l, (∀ i ∈ s, 0 ≤ W i (as k)) ∧ ∑ i ∈ s, W i (as k) = 1 := by
    filter_upwards [hFinite,hU] with k hk hUk
    refine ⟨fun i _ ↦ W.nonneg i _,?_⟩
    rw [← finsum_eq_sum_of_support_subset _ hk, W.sum_eq_one hUk]
  refine (tendstoUniformlyOn_iteratedFDerivWithin_weightedFinset s (fun k i ↦ W i (as k)) hS hL r F g hw
    (hs.mono (fun _ hk i _ ↦ hk i)) (fun i _ ε hε ↦ h i ε hε)).congr ?_
  filter_upwards [hFinite] with k hk x hx
  have hEq : (fun y ↦ ∑ᶠ i, W i (as k) • F i k y) = fun y ↦ ∑ i ∈ s, W i (as k) • F i k y := by
    funext y
    apply finsum_eq_sum_of_support_subset
    intro i hi
    apply hk
    intro h0
    exact hi (by simp [h0])
  rw [hEq]

end JainFirst.Floer
