module

public import JainFirst.StripIntrinsicContinuation
public import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import all TauCeti.Geometry.Symplectic.Floer.Chart

/-!
# Intrinsic strip coefficient regularity

The chart coefficients used by intrinsic unique continuation inherit their regularity
from a genuine jointly regular almost complex structure and from a nondegenerate
smooth two-form with jointly regular Hamiltonians. This discharges the three separate
chart-coefficient premises of `eqOn_of_intrinsic_floer_eq`.
-/

public noncomputable section

open Bundle Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.UREG

set_option backward.isDefEq.respectTransparency false

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [TopologicalSpace M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ, V) ∞ M] [T2Space M]

local notation "Q" => 𝓘(ℝ, V)
local notation "P" => 𝓘(ℝ, ℝ × ℝ)

omit [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ, V) ∞ M] [T2Space M] in
private theorem product_chart_target (a : M) :
    (extChartAt ((P).prod Q) (((0 : ℝ), (0 : ℝ)), a)).target =
      univ ×ˢ (chartAt V a).target := by
  rw [extChartAt_prod_target]
  simp

omit [T2Space M] in
/-- Actual almost complex chart coefficients inherit joint `Cⁿ` regularity. -/
theorem contDiffOn_almostComplexInChartAt {n : ℕ∞}
    (J : ContMDiffAlmostComplexStructureFamily Q M P (ℝ × ℝ) n) (a : M) :
    ContDiffOn ℝ n
      (Floer.almostComplexInChartAt Q a (fun z x ↦ J.almostComplexStructureAt (z, x)))
      (univ ×ˢ (chartAt V a).target) := by
  rw [Floer.almostComplexInChartAt_eq_inChart J ((0 : ℝ), (0 : ℝ)) a]
  simpa only [product_chart_target] using J.contDiffOn_inChart (((0 : ℝ), (0 : ℝ)), a)

omit [T2Space M] in
/-- Actual Hamiltonian chart coefficients are jointly `Cⁿ` for jointly `Cⁿ⁺¹`
Hamiltonians and a nondegenerate smooth two-form. -/
theorem contDiffOn_hamiltonianVectorFieldInChartAt
    (σ : SmoothTwoForm Q M) (hσ : σ.IsNondegenerate) {n : WithTop ℕ∞} (hn : n ≤ ∞)
    {H : ℝ × ℝ → M → ℝ} (hH : ContMDiff ((P).prod Q) 𝓘(ℝ) (n + 1) (uncurry H)) (a : M) :
    ContDiffOn ℝ n (σ.hamiltonianVectorFieldInChartAt a H)
      (univ ×ˢ (chartAt V a).target) := by
  have : IsManifold Q n M := IsManifold.of_le (I := Q) (M := M) (n := ∞) hn
  have : ContMDiffVectorBundle n V (TangentSpace Q : M → Type _) Q := .of_le (n := ∞) hn
  let e := trivializationAt V (TangentSpace Q) a
  have hX := hσ.contMDiff_hamiltonianVectorField_uncurry hn hH
  have hG : ContMDiffOn ((P).prod Q) 𝓘(ℝ, V) n
      (fun q : (ℝ × ℝ) × M ↦ e.continuousLinearMapAt ℝ q.2
        (σ.hamiltonianVectorField (H q.1) q.2)) (Prod.snd ⁻¹' e.baseSet) := by
    have h := (e.contMDiffOn_iff (IM := (P).prod Q) (n := n)
      (f := fun q : (ℝ × ℝ) × M ↦ (⟨q.2,
        σ.hamiltonianVectorField (H q.1) q.2⟩ : TangentBundle Q M))
      (s := Prod.snd ⁻¹' e.baseSet) fun q hq ↦ e.mem_source.2 hq).1 hX.contMDiffOn
    exact h.2.congr fun q hq ↦
      e.continuousLinearMapAt_apply_of_mem (R := ℝ) hq _
  have hmaps : MapsTo (extChartAt ((P).prod Q) (((0 : ℝ), (0 : ℝ)), a)).symm
      (extChartAt ((P).prod Q) (((0 : ℝ), (0 : ℝ)), a)).target (Prod.snd ⁻¹' e.baseSet) := by
    intro z hz
    rw [extChartAt_prod_target] at hz
    rw [mem_preimage, extChartAt_prod_symm_apply]
    exact TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hz.2
  have hc := (hG.comp (contMDiffOn_extChartAt_symm (((0 : ℝ), (0 : ℝ)), a)) hmaps).contDiffOn
  rw [product_chart_target] at hc
  apply hc.congr
  rintro ⟨z, y⟩ _
  dsimp only [comp_def]
  rw [SmoothTwoForm.hamiltonianVectorFieldInChartAt_apply,
    extChartAt_prod_symm_apply, extChartAt_model_space_eq_id]
  rfl

/-- Intrinsic unique continuation with all chart regularity derived from genuine
global geometric data. No separate chart-coefficient hypotheses are assumed. -/
theorem eqOn_of_regular_intrinsic_floer_eq
    (σ : SmoothTwoForm Q M) (hσ : σ.IsNondegenerate)
    (J : ContMDiffAlmostComplexStructureFamily Q M P (ℝ × ℝ) 1)
    (Ks Kt : ℝ × ℝ → M → ℝ)
    (hKs : ContMDiff ((P).prod Q) 𝓘(ℝ) 2 (uncurry Ks))
    (hKt : ContMDiff ((P).prod Q) 𝓘(ℝ) 2 (uncurry Kt))
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    {u v : ℝ × ℝ → M} (hu : ContMDiffOn P Q 1 u Ω) (hv : ContMDiffOn P Q 1 v Ω)
    (hFu : ∀ z ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J.almostComplexStructureAt (z, u z)) (σ.perturbedMFDeriv Ks Kt u z).toLinearMap)
    (hFv : ∀ z ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J.almostComplexStructureAt (z, v z)) (σ.perturbedMFDeriv Ks Kt v z).toLinearMap)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) (hUΩ : U ⊆ Ω)
    (h₀ : EqOn u v U) : EqOn u v Ω := by
  exact eqOn_of_intrinsic_floer_eq σ (fun z x ↦ J.almostComplexStructureAt (z, x)) Ks Kt
    (contDiffOn_almostComplexInChartAt J)
    (contDiffOn_hamiltonianVectorFieldInChartAt σ hσ (n := 1) (by norm_num)
      (by simpa only [one_add_one_eq_two] using hKs))
    (contDiffOn_hamiltonianVectorFieldInChartAt σ hσ (n := 1) (by norm_num)
      (by simpa only [one_add_one_eq_two] using hKt))
    hΩ hΩc hu hv hFu hFv hU hUne hUΩ h₀

end JainFirst.UREG
