module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Topology.Bases
public import Mathlib.Analysis.Complex.ReImTopology
public import JainFirst.Floer.Disc

/-!
# Injective pointwise observation of a separable Banach target

`V4.OperatorChart.Realizes` asks for an injective *linear* observation
`observe : F →ₗ[ℝ] (openDisc → E)` of the target Banach space, which on smooth parameters
returns the actual (continuous) framed residual at every point. For the natural targets,
weighted `Lᵖ` spaces of almost-everywhere classes, there is no pointwise evaluation, so the
observation must be constructed.

`exists_injective_observe`: let `C ≤ F` be a subspace of a separable normed space with an
injective linear reading `ρ : C →ₗ (Ω → W)`, e.g. the classes having a continuous
representative and that representative. Suppose `ρ c` is determined by its values off a
fixed injective sequence of points `p`. Then `ρ` extends to an injective linear observation
of all of `F`. The extension records, at the points `p k`, the values of a countable
separating family of continuous functionals on a complement of `C`.

`continuous_eq_zero_of_im_ne_zero` supplies the hypothesis on `openDisc` for any real
sequence of points: a continuous map vanishing off the real axis vanishes.
-/

public noncomputable section

open Function Set Topology

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon

/-- A separable normed space has a countable family of continuous linear functionals that
separates points. -/
theorem exists_separating_seq_dual {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace.SeparableSpace F] :
    ∃ ℓ : ℕ → StrongDual ℝ F, ∀ y : F, (∀ k, ℓ k y = 0) → y = 0 := by
  obtain ⟨x, hx⟩ := TopologicalSpace.exists_dense_seq F
  choose ℓ hℓ₁ hℓ₂ using fun k ↦ exists_dual_vector'' ℝ (x k)
  refine ⟨ℓ, fun y hy ↦ ?_⟩
  refine norm_le_zero_iff.1 (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
  obtain ⟨k, hk⟩ := hx.exists_dist_lt y (half_pos hε)
  rw [dist_eq_norm] at hk
  have hxk : ‖x k‖ ≤ ‖y - x k‖ := by
    have h1 : ((ℓ k) (x k) : ℝ) = ‖x k‖ := by exact_mod_cast hℓ₂ k
    have h2 : (ℓ k) (x k) = (ℓ k) (x k - y) := by
      rw [map_sub, hy k, sub_zero]
    have h3 : ‖(ℓ k) (x k - y)‖ ≤ ‖x k - y‖ :=
      ((ℓ k).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hℓ₁ k))
    rw [norm_sub_rev] at h3
    rw [← h1, h2]
    exact (Real.le_norm_self _).trans h3
  calc ‖y‖ ≤ ‖y - x k‖ + ‖x k‖ := by
        have := norm_add_le (y - x k) (x k)
        rwa [sub_add_cancel] at this
    _ ≤ ‖y - x k‖ + ‖y - x k‖ := by gcongr
    _ < 0 + ε := by linarith

/-- **Injective observation.** An injective reading of a subspace extends to an injective
linear observation of the whole separable space, provided the reading of each element of the
subspace is determined by its values off a fixed injective sequence of points. -/
theorem exists_injective_observe {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace.SeparableSpace F] {Ω W : Type*} [AddCommGroup W] [Module ℝ W]
    [Nontrivial W] (C : Submodule ℝ F) (ρ : C →ₗ[ℝ] (Ω → W)) (hρ : Injective ρ)
    (p : ℕ → Ω) (hp : Injective p)
    (hco : ∀ c : C, (∀ w, w ∉ range p → ρ c w = 0) → ρ c = 0) :
    ∃ obs : F →ₗ[ℝ] (Ω → W), Injective obs ∧ ∀ c : C, obs c = ρ c := by
  classical
  obtain ⟨ℓ, hℓ⟩ := exists_separating_seq_dual (F := F)
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl C
  obtain ⟨e, he⟩ := exists_ne (0 : W)
  let ψ : Q →ₗ[ℝ] (Ω → W) := LinearMap.pi fun w ↦
    if h : ∃ k, p k = w then
      LinearMap.smulRight (((ℓ h.choose : F →L[ℝ] ℝ) : F →ₗ[ℝ] ℝ).comp Q.subtype) e
    else 0
  have hψ : ∀ (v : Q) (k : ℕ), ψ v (p k) = (ℓ k) (v : F) • e := by
    intro v k
    have hex : ∃ j, p j = p k := ⟨k, rfl⟩
    have hk : hex.choose = k := hp hex.choose_spec
    simp only [ψ, LinearMap.pi_apply, dite_eq_left hex, LinearMap.smulRight_apply,
      LinearMap.coe_comp, comp_apply, Submodule.coe_subtype, ContinuousLinearMap.coe_coe, hk]
  have hψ' : ∀ (v : Q) (w : Ω), w ∉ range p → ψ v w = 0 := by
    intro v w hw
    have hex : ¬ ∃ k, p k = w := fun ⟨k, hk⟩ ↦ hw ⟨k, hk⟩
    simp only [ψ, LinearMap.pi_apply, dite_eq_right hex, LinearMap.zero_apply]
  refine ⟨LinearMap.ofIsCompl hQ ρ ψ, ?_, fun c ↦ LinearMap.ofIsCompl_apply_left hQ c⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro y hy
  rw [LinearMap.mem_ker] at hy
  obtain ⟨⟨c, v⟩, rfl⟩ := (Submodule.prodEquivOfIsCompl C Q hQ).surjective y
  simp only [Submodule.coe_prodEquivOfIsCompl', map_add, LinearMap.ofIsCompl_apply_left,
    LinearMap.ofIsCompl_apply_right] at hy ⊢
  have hc : ρ c = 0 := by
    apply hco
    intro w hw
    have := congrFun hy w
    simpa [hψ' v w hw] using this
  have hc0 : c = 0 := hρ (by rw [hc, map_zero])
  rw [hc, zero_add] at hy
  have hv : (v : F) = 0 := by
    apply hℓ
    intro k
    have := congrFun hy (p k)
    rw [hψ v k, Pi.zero_apply, smul_eq_zero] at this
    exact this.resolve_right he
  rw [hc0, Submodule.coe_zero, hv, zero_add]

/-- A continuous map on the open unit disc that vanishes off the real axis vanishes. -/
theorem continuous_eq_zero_of_im_ne_zero {W : Type*} [TopologicalSpace W] [T2Space W] [Zero W]
    (g : Floer.openDisc → W) (hg : Continuous g)
    (h : ∀ w : Floer.openDisc, (w : ℂ).im ≠ 0 → g w = 0) : g = 0 := by
  have hdense : Dense {w : Floer.openDisc | (w : ℂ).im ≠ 0} := by
    rw [Subtype.dense_iff]
    have hD : Dense (Complex.im ⁻¹' ({0}ᶜ : Set ℝ)) :=
      (dense_compl_singleton (0 : ℝ)).preimage Complex.isOpenMap_im
    refine (hD.open_subset_closure_inter Metric.isOpen_ball).trans (closure_mono ?_)
    rintro z ⟨hz, hzim⟩
    exact ⟨⟨z, hz⟩, hzim, rfl⟩
  exact Continuous.ext_on hdense hg continuous_const fun w hw ↦ h w hw

end JainFirst.Unconditional.Polygon
