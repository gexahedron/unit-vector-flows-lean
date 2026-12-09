module

public import JainFirst.Unconditional.Extraction.SmallEnergy.HalfChartReflect
public import JainFirst.StripBubble2Native
import all JainFirst.StripBubble2Native
public import TauCeti.Geometry.Manifold.ExtChartAt
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Small energy, strips: the strip data read in charts

Clause SE-S of the node `small-energy` reads a native strip `u : Floer.Strip P x y` near its lower
edge `t = 0` through the translation `q ↦ (s₀, 0) + q` and near its upper edge `t = 1` through the
half-turn `q ↦ (s₀, 1) - q` (orientation preserving, `TauCeti`'s rescaling with `ε = -1`). The data
of the reparametrized maps are, for a family `P p` of strip data (`StripData`):

* lower: `J(z) = J_{z.2}`, `K_s = 0`, `K_t(z) = H_{z.2}` (`stripLowerJ`, `stripLowerKt`);
* upper: `J(z) = J_{1 - z.2}`, `K_s = 0`, `K_t(z) = -H_{1 - z.2}` (`stripUpperJ`, `stripUpperKt`),

(McDuff–Salamon, *J-holomorphic curves*, 2nd ed., §8.1: the Floer strip equation is the
inhomogeneous Cauchy–Riemann equation for the one-form `H_t dt`).

This file proves that smooth data have smooth chart expressions for any boundaryless model
(`contDiffOn_almostComplexInChartAt_family`, `contDiffOn_hamiltonianVectorFieldInChartAt_of_contMDiff`,
the general-model versions of `JainFirst.UREG.contDiffOn_almostComplexInChartAt` and
`JainFirst.UREG.contDiffOn_hamiltonianVectorFieldInChartAt`), so that a constant family satisfies
the one-sided convergence hypothesis `HalfChartDataConvergeWithin`
(`halfChartDataConvergeWithin_const`, `stripLower_halfChartDataConvergeWithin_const`,
`stripUpper_halfChartDataConvergeWithin_const`).
-/

@[expose] public noncomputable section

open Bundle Filter Function Metric Set Topology TauCeti
open scoped Manifold OnePoint

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

section Charts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M]

omit [FiniteDimensional ℝ E] [IsManifold I (⊤ : ℕ∞) M] in
theorem extChartAt_prod_target_model (a : M) :
    (extChartAt (𝓘(ℝ, ℝ × ℝ).prod I) (((0 : ℝ), (0 : ℝ)), a)).target =
      univ ×ˢ (extChartAt I a).target := by
  rw [extChartAt_prod_target]
  simp

/-- The structures of a jointly `Cⁿ` family over `ℝ × ℝ`, read in a chart, are `Cⁿ` on the chart
window. -/
theorem contDiffOn_almostComplexInChartAt_family {n : ℕ∞}
    (J : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) n) (a : M) :
    ContDiffOn ℝ n
      (Floer.almostComplexInChartAt I a (fun z x ↦ J.almostComplexStructureAt (z, x)))
      (univ ×ˢ (extChartAt I a).target) := by
  rw [Floer.almostComplexInChartAt_eq_inChart J ((0 : ℝ), (0 : ℝ)) a]
  simpa only [extChartAt_prod_target_model] using J.contDiffOn_inChart (((0 : ℝ), (0 : ℝ)), a)

/-- The Hamiltonian vector fields of jointly `Cⁿ⁺¹` Hamiltonians, read in a chart, are `Cⁿ` on
the chart window. -/
theorem contDiffOn_hamiltonianVectorFieldInChartAt_of_contMDiff (σ : SmoothTwoForm I M)
    (hσ : σ.IsNondegenerate) {n : WithTop ℕ∞} (hn : n ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
    {K : ℝ × ℝ → M → ℝ}
    (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (n + 1) (uncurry K)) (a : M) :
    ContDiffOn ℝ n (σ.hamiltonianVectorFieldInChartAt a K) (univ ×ˢ (extChartAt I a).target) := by
  have : IsManifold I n M :=
    IsManifold.of_le (I := I) (M := M) (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) hn
  have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    .of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) hn
  let e := trivializationAt E (TangentSpace I) a
  have hX := hσ.contMDiff_hamiltonianVectorField_uncurry hn hK
  have hG : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, E) n
      (fun q : (ℝ × ℝ) × M ↦ e.continuousLinearMapAt ℝ q.2
        (σ.hamiltonianVectorField (K q.1) q.2)) (Prod.snd ⁻¹' e.baseSet) := by
    have h := (e.contMDiffOn_iff (IM := (𝓘(ℝ, ℝ × ℝ)).prod I) (n := n)
      (f := fun q : (ℝ × ℝ) × M ↦ (⟨q.2,
        σ.hamiltonianVectorField (K q.1) q.2⟩ : TangentBundle I M))
      (s := Prod.snd ⁻¹' e.baseSet) fun q hq ↦ e.mem_source.2 hq).1 hX.contMDiffOn
    exact h.2.congr fun q hq ↦
      e.continuousLinearMapAt_apply_of_mem (R := ℝ) hq _
  have hmaps : MapsTo (extChartAt ((𝓘(ℝ, ℝ × ℝ)).prod I) (((0 : ℝ), (0 : ℝ)), a)).symm
      (extChartAt ((𝓘(ℝ, ℝ × ℝ)).prod I) (((0 : ℝ), (0 : ℝ)), a)).target
      (Prod.snd ⁻¹' e.baseSet) := by
    intro z hz
    rw [extChartAt_prod_target] at hz
    rw [mem_preimage, extChartAt_prod_symm_apply]
    exact TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hz.2
  have hc := (hG.comp (contMDiffOn_extChartAt_symm (((0 : ℝ), (0 : ℝ)), a)) hmaps).contDiffOn
  rw [extChartAt_prod_target_model] at hc
  apply hc.congr
  rintro ⟨z, y⟩ _
  dsimp only [comp_def]
  rw [SmoothTwoForm.hamiltonianVectorFieldInChartAt_apply,
    extChartAt_prod_symm_apply, extChartAt_model_space_eq_id]
  rfl

end Charts

section Const

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

theorem tendstoUniformlyOn_const_self {κ α Y : Type*} [PseudoMetricSpace Y] (l : Filter κ)
    (g : α → Y) (K : Set α) : TendstoUniformlyOn (fun _ : κ ↦ g) g l K :=
  Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ Eventually.of_forall fun _ x _ ↦ by simpa using hε

/-- **A constant family of data smooth in every chart converges up to the edge.** -/
theorem halfChartDataConvergeWithin_const {ω : SmoothTwoForm I M}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {Ks Kt : ℝ × ℝ → M → ℝ}
    (U : Set (ℝ × ℝ))
    (hJ : ∀ α : M, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hXs : ∀ α : M, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (univ ×ˢ (extChartAt I α).target))
    (hXt : ∀ α : M, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (univ ×ˢ (extChartAt I α).target)) :
    HalfChartDataConvergeWithin ω (fun _ ↦ J) (fun _ ↦ Ks) (fun _ ↦ Kt) U := by
  intro α
  have hsub : (U ∩ upperHalf) ×ˢ (extChartAt I α).target ⊆ univ ×ˢ (extChartAt I α).target :=
    prod_mono (subset_univ _) subset_rfl
  exact ⟨fun _ ↦ (hJ α).mono hsub, fun _ ↦ (hXs α).mono hsub, fun _ ↦ (hXt α).mono hsub,
    fun _ _ K _ _ ↦ tendstoUniformlyOn_const_self _ _ K,
    fun _ _ K _ _ ↦ tendstoUniformlyOn_const_self _ _ K,
    fun _ _ K _ _ ↦ tendstoUniformlyOn_const_self _ _ K⟩

end Const

section Strip

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}

/-- The corner `(0, 1)` of the half-turn. -/
abbrev stripTop : ℝ × ℝ := ((0 : ℝ), (1 : ℝ))

/-- The time of the lower reparametrization, `z ↦ z.2`. -/
def lowerTime : ContMDiffMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (ℝ × ℝ) ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  ⟨fun z ↦ z.2, contDiff_snd.contMDiff⟩

/-- The time of the half-turn, `z ↦ ((0, 1) - z).2 = 1 - z.2`. -/
def upperTime : ContMDiffMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (ℝ × ℝ) ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  ⟨fun z ↦ (stripTop + (-1 : ℝ) • z).2, by
    refine ContDiff.contMDiff ?_
    fun_prop⟩

/-- The structures of the lower reading of a family of strip data: `J(z) = J_{z.2}`. -/
def stripLowerJ (P : OnePoint ℕ → Floer.StripData ω) (p : OnePoint ℕ) (z : ℝ × ℝ) (x : M) :
    AlmostComplexStructure (TangentSpace I x) :=
  (P p).domainStructure z x

/-- The structures of the half-turned reading: `J(z) = J_{1 - z.2}`. -/
def stripUpperJ (P : OnePoint ℕ → Floer.StripData ω) (p : OnePoint ℕ) (z : ℝ × ℝ) (x : M) :
    AlmostComplexStructure (TangentSpace I x) :=
  (P p).domainStructure (stripTop + (-1 : ℝ) • z) x

/-- The `dt` Hamiltonian of the lower reading: `K_t(z) = H_{z.2}`. -/
def stripLowerKt (P : OnePoint ℕ → Floer.StripData ω) (p : OnePoint ℕ) (z : ℝ × ℝ) (x : M) :
    ℝ :=
  (P p).hamiltonian (z.2, x)

/-- The `dt` Hamiltonian of the half-turned reading: `K_t(z) = -H_{1 - z.2}`. -/
def stripUpperKt (P : OnePoint ℕ → Floer.StripData ω) (p : OnePoint ℕ) (z : ℝ × ℝ) (x : M) :
    ℝ :=
  (-1 : ℝ) * (P p).hamiltonian ((stripTop + (-1 : ℝ) • z).2, x)

/-- The zero `ds` Hamiltonian. -/
def stripZero : OnePoint ℕ → ℝ × ℝ → M → ℝ := fun _ _ _ ↦ 0

omit [FiniteDimensional ℝ E] in
theorem stripLowerJ_eq (P : OnePoint ℕ → Floer.StripData ω) (p : OnePoint ℕ) :
    stripLowerJ P p = fun z x ↦ ((P p).complexStructure.comp lowerTime).almostComplexStructureAt
      (z, x) := by
  funext z x
  apply AlmostComplexStructure.toLinearMap_injective
  rw [ContMDiffAlmostComplexStructureFamily.almostComplexStructureAt_toLinearMap,
    ContMDiffAlmostComplexStructureFamily.comp_toEndomorphism_apply]
  simp only [stripLowerJ, Floer.StripData.domainStructure,
    ContMDiffAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
    ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
  rfl

omit [FiniteDimensional ℝ E] in
theorem stripUpperJ_eq (P : OnePoint ℕ → Floer.StripData ω) (p : OnePoint ℕ) :
    stripUpperJ P p = fun z x ↦ ((P p).complexStructure.comp upperTime).almostComplexStructureAt
      (z, x) := by
  funext z x
  apply AlmostComplexStructure.toLinearMap_injective
  rw [ContMDiffAlmostComplexStructureFamily.almostComplexStructureAt_toLinearMap,
    ContMDiffAlmostComplexStructureFamily.comp_toEndomorphism_apply]
  simp only [stripUpperJ, Floer.StripData.domainStructure,
    ContMDiffAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
    ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
  rfl

theorem contDiffOn_stripLowerJ (P : OnePoint ℕ → Floer.StripData ω) (p : OnePoint ℕ) (α : M) :
    ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (stripLowerJ P p))
      (univ ×ˢ (extChartAt I α).target) := by
  rw [stripLowerJ_eq]
  exact (contDiffOn_almostComplexInChartAt_family _ α).of_le (by simp)

theorem contDiffOn_stripUpperJ (P : OnePoint ℕ → Floer.StripData ω) (p : OnePoint ℕ) (α : M) :
    ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (stripUpperJ P p))
      (univ ×ˢ (extChartAt I α).target) := by
  rw [stripUpperJ_eq]
  exact (contDiffOn_almostComplexInChartAt_family _ α).of_le (by simp)

variable (hω : ω.IsNondegenerate)
include hω

theorem contDiffOn_stripZero (p : OnePoint ℕ) (α : M) :
    ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α (stripZero p))
      (univ ×ˢ (extChartAt I α).target) :=
  contDiffOn_hamiltonianVectorFieldInChartAt_of_contMDiff ω hω (n := 3) (by simp)
    (contMDiff_const (c := (0 : ℝ))) α

theorem contDiffOn_stripLowerKt (P : OnePoint ℕ → Floer.StripData ω) (p : OnePoint ℕ) (α : M) :
    ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α (stripLowerKt P p))
      (univ ×ˢ (extChartAt I α).target) := by
  refine contDiffOn_hamiltonianVectorFieldInChartAt_of_contMDiff ω hω (n := 3) (by simp) ?_ α
  have h : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) (𝓘(ℝ).prod I) ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : (ℝ × ℝ) × M ↦ (q.1.2, q.2)) :=
    (contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  exact ((P p).hamiltonian.contMDiff.comp h).of_le (by simp)

theorem contDiffOn_stripUpperKt (P : OnePoint ℕ → Floer.StripData ω) (p : OnePoint ℕ) (α : M) :
    ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α (stripUpperKt P p))
      (univ ×ˢ (extChartAt I α).target) := by
  refine contDiffOn_hamiltonianVectorFieldInChartAt_of_contMDiff ω hω (n := 3) (by simp) ?_ α
  have h : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) (𝓘(ℝ).prod I) ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : (ℝ × ℝ) × M ↦ ((stripTop + (-1 : ℝ) • q.1).2, q.2)) :=
    (upperTime.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  exact (contMDiff_const.mul ((P p).hamiltonian.contMDiff.comp h)).of_le (by simp)

/-- **Constant strip data converge up to the lower edge.** -/
theorem stripLower_halfChartDataConvergeWithin_const (P₀ : Floer.StripData ω)
    (U : Set (ℝ × ℝ)) :
    HalfChartDataConvergeWithin ω (stripLowerJ fun _ ↦ P₀) stripZero
      (stripLowerKt fun _ ↦ P₀) U :=
  halfChartDataConvergeWithin_const U (contDiffOn_stripLowerJ (fun _ ↦ P₀) (∞ : OnePoint ℕ))
    (contDiffOn_stripZero hω (∞ : OnePoint ℕ))
    (contDiffOn_stripLowerKt hω (fun _ ↦ P₀) (∞ : OnePoint ℕ))

/-- **Constant strip data converge up to the half-turned upper edge.** -/
theorem stripUpper_halfChartDataConvergeWithin_const (P₀ : Floer.StripData ω)
    (U : Set (ℝ × ℝ)) :
    HalfChartDataConvergeWithin ω (stripUpperJ fun _ ↦ P₀) stripZero
      (stripUpperKt fun _ ↦ P₀) U :=
  halfChartDataConvergeWithin_const U (contDiffOn_stripUpperJ (fun _ ↦ P₀) (∞ : OnePoint ℕ))
    (contDiffOn_stripZero hω (∞ : OnePoint ℕ))
    (contDiffOn_stripUpperKt hω (fun _ ↦ P₀) (∞ : OnePoint ℕ))

end Strip

end JainFirst.Unconditional.Extraction.SmallEnergy
