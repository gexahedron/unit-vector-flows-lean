module

public import JainFirst.Unconditional.Polygon.Capping.ComplexStructurePath

/-!
# The conjugating frame between two tame complex structures is invertible (global gauge M1)

For complex structures `A, J` tamed by ONE bilinear form `ω` (`ω(v, A v) ≥ 0`, `ω(v, J v) > 0` for
`v ≠ 0`), the frame `complexPathFrame A J β = (1 - β) A + (1 + β) J` is invertible for every
`β ∈ [0, 1]` (`isUnit_complexPathFrame_of_tame`). Consequences:

* the path `complexPath A J β` of Lemma 2 is a path of genuine complex structures between ANY two
  structures tamed by the same form, with no smallness assumption;
* `tame_gauge`: `Φ := A + J` is an explicit invertible gauge with `A Φ = Φ J`, i.e. `Φ⁻¹ A Φ = J`.
  Since every body structure `C w` of the shared chart is compatible with the single constant form
  `GraphPolygonReferenceField.modelSymplecticForm u.toFun` (`centre_endFrameModels`, clause `hC`),
  `Φ(w) = Jc w + J₀` (any fixed compatible `J₀`) is a GLOBAL smooth gauge on `d₀.surface` with
  `Φ⁻¹ Jc Φ = J₀`: this is obligation M1 of the capped-disc route, with no topology.
-/

public noncomputable section

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Capping

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The conjugating frame of two structures tamed by one form is invertible.** -/
theorem isUnit_complexPathFrame_of_tame (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {A J : V →L[ℝ] V}
    (hA : ∀ v, 0 ≤ ω v (A v)) (hJ : ∀ v, v ≠ 0 → 0 < ω v (J v)) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) : IsUnit (complexPathFrame A J β) := by
  have hinj : Function.Injective (complexPathFrame A J β : V →ₗ[ℝ] V) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hne
    have h0 : ω v (complexPathFrame A J β v) = 0 := by
      have : complexPathFrame A J β v = 0 := hv
      rw [this, map_zero]
    have hexp : ω v (complexPathFrame A J β v) = (1 - β) * ω v (A v) + (1 + β) * ω v (J v) := by
      simp only [complexPathFrame, add_apply, smul_apply,
        map_add, map_smul, smul_eq_mul]
    have h1 : 0 ≤ (1 - β) * ω v (A v) := mul_nonneg (by linarith) (hA v)
    have h2 : 0 < (1 + β) * ω v (J v) := mul_pos (by linarith) (hJ v hne)
    linarith
  let e := LinearEquiv.ofInjectiveEndo (complexPathFrame A J β : V →ₗ[ℝ] V) hinj
  refine ⟨⟨complexPathFrame A J β, LinearMap.toContinuousLinearMap (e.symm : V →ₗ[ℝ] V), ?_, ?_⟩,
    rfl⟩
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    change complexPathFrame A J β (e.symm v) = v
    exact e.apply_symm_apply v
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    change e.symm (complexPathFrame A J β v) = v
    exact e.symm_apply_apply v

/-- **Explicit global gauge (M1).** For complex structures tamed by one form, `Φ = A + J` is
invertible and `A Φ = Φ J`. -/
theorem tame_gauge (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {A J : V →L[ℝ] V} (hAsq : A * A = -1)
    (hJsq : J * J = -1) (hA : ∀ v, 0 ≤ ω v (A v)) (hJ : ∀ v, v ≠ 0 → 0 < ω v (J v)) :
    IsUnit (A + J) ∧ A * (A + J) = (A + J) * J := by
  have hu := isUnit_complexPathFrame_of_tame ω hA hJ le_rfl zero_le_one
  have hg : complexPathFrame A J 0 = A + J := by simp [complexPathFrame]
  refine ⟨hg ▸ hu, ?_⟩
  simp only [mul_add, add_mul, hAsq, hJsq]
  abel

/-- The Lemma 2 path between two structures tamed by one form consists of genuine complex
structures for every `β ∈ [0, 1]`, with no smallness assumption. -/
theorem complexPath_mul_self_of_tame (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {A J : V →L[ℝ] V}
    (hJsq : J * J = -1) (hA : ∀ v, 0 ≤ ω v (A v)) (hJ : ∀ v, v ≠ 0 → 0 < ω v (J v)) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) : complexPath A J β * complexPath A J β = -1 :=
  complexPath_mul_self hJsq (isUnit_complexPathFrame_of_tame ω hA hJ hβ0 hβ1)

end JainFirst.Unconditional.Polygon.Capping
