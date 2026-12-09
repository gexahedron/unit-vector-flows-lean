module

public import JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryChart
public import JainFirst.Unconditional.Extraction.SmallEnergy.Reflection

/-!
# Small energy, boundary: one-sided data give chart representatives

The boundary estimate (McDuff–Salamon, *J-holomorphic curves*, 2nd ed., Lemma 4.3.1 (ii), §8.1,
Remark 4.3.2; Frauenfelder–Zehmisch, arXiv 1403.6139v2, §2.2) is proved for data with chart
representatives on an open window around the edge (`HalfChartDataConverge`). Native data are
smooth only up to the edge: in every chart, the chart expressions of the structures and of the
Hamiltonian vector fields are `C²` and `C³` *within* `(U ∩ H) × target`, and their derivatives
within that set converge uniformly on compact subsets (`HalfChartDataConvergeWithin`: `C²`/`C³`
convergence up to the boundary).

This file constructs the representatives: the reflection extension of order three
(Hestenes 1941, Seeley 1964) in the height coordinate `t` of `((s, t), y)`,
`Ef((s, t), y) = ∑ₖ aₖ f((s, cₖ t), y)` for `t < 0`, with `a = (10, -20, 15, -4)`,
`c = (-1, -2, -3, -4)` (`∑ₖ aₖ cₖ^j = 1` for `j ≤ 3`, `reflectMoments_three`), defined on the open
window `reflectDomain U ⊇ U ∩ H` with `reflectDomain U ∩ H = U ∩ H`.

* `halfChartDataConverge_reflectDomain`: **one-sided data satisfy `HalfChartDataConverge`** on
  `reflectDomain U`.
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology TauCeti
open scoped Manifold OnePoint

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

section HalfPlane

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The height `t` of a point `((s, t), y)`. -/
def chartHeight : (ℝ × ℝ) × E →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) E)

@[simp] theorem chartHeight_apply (q : (ℝ × ℝ) × E) : chartHeight q = q.1.2 := rfl

/-- The unit vector in the height direction. -/
def chartNormal : (ℝ × ℝ) × E := ((0, 1), 0)

theorem chartHeight_chartNormal : chartHeight (chartNormal (E := E)) = 1 := rfl

theorem heightScale_chart (c : ℝ) (q : (ℝ × ℝ) × E) :
    heightScale chartHeight chartNormal c q = ((q.1.1, c * q.1.2), q.2) := by
  rw [heightScale_apply]
  ext <;> simp [chartNormal]
  ring

/-- The coefficients of the reflection extension of order three. -/
def reflectCoeff : Fin 4 → ℝ := ![10, -20, 15, -4]

/-- The reflection factors of the extension of order three. -/
def reflectScale : Fin 4 → ℝ := ![-1, -2, -3, -4]

theorem reflectScale_nonpos (k : Fin 4) : reflectScale k ≤ 0 := by
  fin_cases k <;> simp [reflectScale]

theorem reflectMoments_three : ReflectMoments reflectCoeff reflectScale 3 := by
  intro j hj
  interval_cases j <;> simp [reflectCoeff, reflectScale, Fin.sum_univ_four] <;> norm_num

/-- The reflection extension of order three across the edge `t = 0`. -/
def halfExt (f : (ℝ × ℝ) × E → F) : (ℝ × ℝ) × E → F :=
  reflectExt chartHeight chartNormal reflectCoeff reflectScale f

theorem halfExt_of_nonneg (f : (ℝ × ℝ) × E → F) {q : (ℝ × ℝ) × E} (hq : 0 ≤ q.1.2) :
    halfExt f q = f q := by
  simp [halfExt, reflectExt, hq]

/-- The open window on which the reflection extension of data on `U ∩ H` is defined. -/
def reflectDomain (U : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {z | ∀ k, (z.1, max z.2 (reflectScale k * z.2)) ∈ U}

theorem max_reflectScale_of_nonneg (k : Fin 4) {t : ℝ} (ht : 0 ≤ t) :
    max t (reflectScale k * t) = t :=
  max_eq_left ((mul_nonpos_of_nonpos_of_nonneg (reflectScale_nonpos k) ht).trans ht)

theorem max_reflectScale_of_nonpos (k : Fin 4) {t : ℝ} (ht : t ≤ 0) :
    max t (reflectScale k * t) = reflectScale k * t :=
  max_eq_right (ht.trans (mul_nonneg_of_nonpos_of_nonpos (reflectScale_nonpos k) ht))

theorem isOpen_reflectDomain {U : Set (ℝ × ℝ)} (hU : IsOpen U) : IsOpen (reflectDomain U) := by
  have : reflectDomain U = ⋂ k, (fun z : ℝ × ℝ ↦ (z.1, max z.2 (reflectScale k * z.2))) ⁻¹' U := by
    ext z
    simp [reflectDomain]
  rw [this]
  exact isOpen_iInter_of_finite fun k ↦ hU.preimage (by fun_prop)

theorem mem_reflectDomain_iff_of_nonneg {U : Set (ℝ × ℝ)} {z : ℝ × ℝ} (hz : 0 ≤ z.2) :
    z ∈ reflectDomain U ↔ z ∈ U := by
  change (∀ k, (z.1, max z.2 (reflectScale k * z.2)) ∈ U) ↔ z ∈ U
  simp only [max_reflectScale_of_nonneg _ hz]
  exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩

theorem reflectDomain_inter_upperHalf (U : Set (ℝ × ℝ)) :
    reflectDomain U ∩ upperHalf = U ∩ upperHalf := by
  ext z
  constructor
  · exact fun h ↦ ⟨(mem_reflectDomain_iff_of_nonneg h.2).1 h.1, h.2⟩
  · exact fun h ↦ ⟨(mem_reflectDomain_iff_of_nonneg h.2).2 h.1, h.2⟩

theorem inter_upperHalf_subset_reflectDomain (U : Set (ℝ × ℝ)) :
    U ∩ upperHalf ⊆ reflectDomain U := by
  rw [← reflectDomain_inter_upperHalf]
  exact inter_subset_left

theorem halfExt_pos {U : Set (ℝ × ℝ)} {T : Set E} {q : (ℝ × ℝ) × E}
    (hq : q ∈ reflectDomain U ×ˢ T) (h0 : 0 ≤ chartHeight q) : q ∈ (U ∩ upperHalf) ×ˢ T :=
  ⟨⟨(mem_reflectDomain_iff_of_nonneg h0).1 hq.1, h0⟩, hq.2⟩

theorem halfExt_neg {U : Set (ℝ × ℝ)} {T : Set E} {q : (ℝ × ℝ) × E}
    (hq : q ∈ reflectDomain U ×ˢ T) (h0 : chartHeight q ≤ 0) (k : Fin 4) :
    heightScale chartHeight chartNormal (reflectScale k) q ∈ (U ∩ upperHalf) ×ˢ T := by
  rw [heightScale_chart]
  have h0' : q.1.2 ≤ 0 := h0
  refine ⟨⟨?_, ?_⟩, hq.2⟩
  · have := hq.1 k
    rwa [max_reflectScale_of_nonpos k h0'] at this
  · exact mul_nonneg_of_nonpos_of_nonpos (reflectScale_nonpos k) h0'

theorem uniqueDiffOn_halfWindow {U : Set (ℝ × ℝ)} (hU : IsOpen U) {T : Set E} (hT : IsOpen T) :
    UniqueDiffOn ℝ ((U ∩ upperHalf) ×ˢ T) := by
  rw [inter_comm]
  exact (uniqueDiffOn_upperHalf.inter hU).prod hT.uniqueDiffOn

/-- Every point of a half window has a compact neighbourhood within the window. -/
theorem exists_isCompact_mem_nhdsWithin_halfWindow [FiniteDimensional ℝ E] {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {T : Set E} (hT : IsOpen T) {x : (ℝ × ℝ) × E}
    (hx : x ∈ (U ∩ upperHalf) ×ˢ T) :
    ∃ K ⊆ (U ∩ upperHalf) ×ˢ T, IsCompact K ∧ K ∈ 𝓝[(U ∩ upperHalf) ×ˢ T] x := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hU.prod hT) x ⟨hx.1.1, hx.2⟩
  have hsub : closedBall x (ε / 2) ⊆ U ×ˢ T :=
    (closedBall_subset_ball (half_lt_self hε)).trans hball
  refine ⟨(U ∩ upperHalf) ×ˢ T ∩ closedBall x (ε / 2), inter_subset_left, ?_,
    inter_mem_nhdsWithin _ (closedBall_mem_nhds x (half_pos hε))⟩
  have heq : (U ∩ upperHalf) ×ˢ T ∩ closedBall x (ε / 2) =
      closedBall x (ε / 2) ∩ {q | 0 ≤ chartHeight q} := by
    ext q
    constructor
    · exact fun h ↦ ⟨h.2, h.1.1.2⟩
    · exact fun h ↦ ⟨⟨⟨(hsub h.1).1, h.2⟩, (hsub h.1).2⟩, h.1⟩
  rw [heq]
  exact (isCompact_closedBall x (ε / 2)).inter_right
    (isClosed_le continuous_const chartHeight.continuous)

/-- **Representatives of one-sided data.** Maps that are `Cⁿ` within the half window
`(U ∩ H) × T`, `n ≤ 3`, with derivatives within the window converging uniformly on its compact
subsets, have reflection extensions that are `Cⁿ` on `reflectDomain U × T`, converge in `Cⁿ` at
every point there, and agree with the maps on `(reflectDomain U ∩ H) × T`. -/
theorem halfExt_converges [FiniteDimensional ℝ E] {n : ℕ} (hn : n ≤ 3) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {T : Set E} (hT : IsOpen T) {f : OnePoint ℕ → (ℝ × ℝ) × E → F}
    (hf : ∀ p, ContDiffOn ℝ n (f p) ((U ∩ upperHalf) ×ˢ T))
    (hconv : ∀ k ≤ n, ∀ K ⊆ (U ∩ upperHalf) ×ˢ T, IsCompact K → TendstoUniformlyOn
      (fun m : ℕ ↦ iteratedFDerivWithin ℝ k (f m) ((U ∩ upperHalf) ×ˢ T))
      (iteratedFDerivWithin ℝ k (f ∞) ((U ∩ upperHalf) ×ˢ T)) atTop K) :
    (∀ p, ContDiffOn ℝ n (halfExt (f p)) (reflectDomain U ×ˢ T)) ∧
    (∀ q ∈ reflectDomain U ×ˢ T,
      TendstoContDiffAt ℝ n (fun m : ℕ ↦ halfExt (f m)) (halfExt (f ∞)) atTop q) ∧
    (∀ p, ∀ q ∈ (reflectDomain U ∩ upperHalf) ×ˢ T, halfExt (f p) q = f p q) := by
  have hm : ReflectMoments reflectCoeff reflectScale n := reflectMoments_three.mono hn
  have hW := uniqueDiffOn_halfWindow hU hT
  have hΩ : IsOpen (reflectDomain U ×ˢ T) := (isOpen_reflectDomain hU).prod hT
  refine ⟨fun p ↦ contDiffOn_reflectExt hm hW (hf p) (fun q hq h0 ↦ halfExt_pos hq h0)
    (fun q hq h0 k ↦ halfExt_neg hq h0 k), fun q hq ↦ ?_, fun p q hq ↦ halfExt_of_nonneg _ hq.1.2⟩
  refine tendstoContDiffAt_reflectExt (f := fun m : ℕ ↦ f m) hm hW hΩ (fun m ↦ hf m) (hf ∞)
    (fun q hq h0 ↦ halfExt_pos hq h0) (fun q hq h0 k ↦ halfExt_neg hq h0 k) ?_ hq
  intro x hx k hk
  obtain ⟨K, hKW, hKc, hKx⟩ := exists_isCompact_mem_nhdsWithin_halfWindow hU hT hx
  exact tendsto_prod_nhdsWithin_of_tendstoUniformlyOn hKx (hconv k hk K hKW hKc)
    ((((hf ∞).continuousOn_iteratedFDerivWithin (by exact_mod_cast hk) hW) x hx))

end HalfPlane

section Data

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

/-- **One-sided data, converging up to the edge.** In every chart at `α`, the chart expressions
of the structures and of the Hamiltonian vector fields are `C²` and `C³` within the half window
`(U ∩ H) × target`, and their derivatives within that window of order at most `2` and `3`
converge uniformly on its compact subsets as `p → ∞` (`C²`/`C³` convergence up to the edge). -/
def HalfChartDataConvergeWithin (ω : SmoothTwoForm I M)
    (J : OnePoint ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (Ks Kt : OnePoint ℕ → ℝ × ℝ → M → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ α : M,
    (∀ p, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (J p))
      ((U ∩ upperHalf) ×ˢ (extChartAt I α).target)) ∧
    (∀ p, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α (Ks p))
      ((U ∩ upperHalf) ×ˢ (extChartAt I α).target)) ∧
    (∀ p, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α (Kt p))
      ((U ∩ upperHalf) ×ˢ (extChartAt I α).target)) ∧
    (∀ k ≤ 2, ∀ K ⊆ (U ∩ upperHalf) ×ˢ (extChartAt I α).target, IsCompact K →
      TendstoUniformlyOn (fun m : ℕ ↦ iteratedFDerivWithin ℝ k
          (Floer.almostComplexInChartAt I α (J m)) ((U ∩ upperHalf) ×ˢ (extChartAt I α).target))
        (iteratedFDerivWithin ℝ k (Floer.almostComplexInChartAt I α (J ∞))
          ((U ∩ upperHalf) ×ˢ (extChartAt I α).target)) atTop K) ∧
    (∀ k ≤ 3, ∀ K ⊆ (U ∩ upperHalf) ×ˢ (extChartAt I α).target, IsCompact K →
      TendstoUniformlyOn (fun m : ℕ ↦ iteratedFDerivWithin ℝ k
          (ω.hamiltonianVectorFieldInChartAt α (Ks m))
          ((U ∩ upperHalf) ×ˢ (extChartAt I α).target))
        (iteratedFDerivWithin ℝ k (ω.hamiltonianVectorFieldInChartAt α (Ks ∞))
          ((U ∩ upperHalf) ×ˢ (extChartAt I α).target)) atTop K) ∧
    (∀ k ≤ 3, ∀ K ⊆ (U ∩ upperHalf) ×ˢ (extChartAt I α).target, IsCompact K →
      TendstoUniformlyOn (fun m : ℕ ↦ iteratedFDerivWithin ℝ k
          (ω.hamiltonianVectorFieldInChartAt α (Kt m))
          ((U ∩ upperHalf) ×ˢ (extChartAt I α).target))
        (iteratedFDerivWithin ℝ k (ω.hamiltonianVectorFieldInChartAt α (Kt ∞))
          ((U ∩ upperHalf) ×ˢ (extChartAt I α).target)) atTop K)

/-- **One-sided data have chart representatives** (R1-b): data that are `C²`/`C³` up to the
edge in every chart, converging up to the edge, satisfy `HalfChartDataConverge` on the open
window `reflectDomain U`, whose part in `H` is `U ∩ H`; the representatives are the reflection
extensions of order three of the chart expressions. -/
theorem halfChartDataConverge_reflectDomain {ω : SmoothTwoForm I M}
    {J : OnePoint ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : OnePoint ℕ → ℝ × ℝ → M → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (h : HalfChartDataConvergeWithin ω J Ks Kt U) :
    HalfChartDataConverge ω J Ks Kt (reflectDomain U) := by
  intro α
  obtain ⟨hJ, hXs, hXt, cJ, cXs, cXt⟩ := h α
  have hT : IsOpen (extChartAt I α).target := isOpen_extChartAt_target α
  obtain ⟨rJ1, rJ2, rJ3⟩ := halfExt_converges (n := 2) (by norm_num) hU hT hJ cJ
  obtain ⟨rs1, rs2, rs3⟩ := halfExt_converges (n := 3) le_rfl hU hT hXs cXs
  obtain ⟨rt1, rt2, rt3⟩ := halfExt_converges (n := 3) le_rfl hU hT hXt cXt
  refine ⟨fun p ↦ halfExt (Floer.almostComplexInChartAt I α (J p)),
    fun p ↦ halfExt (ω.hamiltonianVectorFieldInChartAt α (Ks p)),
    fun p ↦ halfExt (ω.hamiltonianVectorFieldInChartAt α (Kt p)),
    fun p ↦ by exact_mod_cast rJ1 p, fun p ↦ by exact_mod_cast rs1 p,
    fun p ↦ by exact_mod_cast rt1 p, rJ2, rs2, rt2, fun p q hq ↦ ⟨rJ3 p q hq, rs3 p q hq,
    rt3 p q hq⟩⟩

end Data

end JainFirst.Unconditional.Extraction.SmallEnergy
