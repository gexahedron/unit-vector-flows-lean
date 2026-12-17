module

public import JainFirst.Unconditional.Gluing.StripBrokenConvergence
public import JainFirst.Unconditional.Gluing.LyapunovSchmidt
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Gate 4, coverage (step 4): the slice right inverse and strip coverage from sliced closeness

Coverage is split (coordinator, 30 Nov 2026) as follows. gate2-close owns physical closeness of a
broken-convergent sequence to the pregluing, weighted coordinates, and achieving the two geometric
slice conditions `ℓ R b = 0` by translation and neck length (`SliceCloseness`). Gate 4 owns:

* **slice = right-inverse range, with uniform bounds** (`sliceRightInverse`,
  `sliceRightInverse_spec`): from any right inverse `Q` of `D`, a slice functional
  `ℓ : W → G` and a kernel frame `e : G → W` (`D e = 0`, `ℓ e = 1`, `e ℓ = 1` on `ker D`), the
  operator `(1 - e ℓ) Q` is a right inverse of `D` whose range is exactly `ker ℓ`, with
  `‖(1 - e ℓ) Q‖ ≤ (1 + ‖e‖ ‖ℓ‖) ‖Q‖`; `eq_of_ker_of_finrank_two` supplies the last frame
  condition from `finrank (ker D) = 2` (index two and surjectivity);
* **strip coverage** (`stripCover_of_sliceCloseness`): if the glued zero `sol R` is the only
  zero of `sec R` in the tube region and in `range Q R` with continuous values below a uniform
  threshold (`Polygon.Close.exists_spatialOffsetSection_zero_unique_of_value_le` gives exactly
  this for the actual offset section), and `ker (ℓ R) ⊆ range (Q R)`, then `SliceCloseness`
  makes every broken-convergent sequence eventually a translate of a glued strip with `R`
  arbitrarily large.

Intermediate results: the kernel frame `e R` with uniform bounds and `SliceCloseness` remain
inputs.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.Gluing

open JainFirst.Floer JainFirst.NativeInterface.V2

set_option autoImplicit false

section Slice

variable {W Y G : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The right inverse adapted to a slice: `(1 - e ℓ) Q`. -/
def sliceRightInverse (Q : Y →L[ℝ] W) (ℓ : W →L[ℝ] G) (e : G →L[ℝ] W) : Y →L[ℝ] W :=
  (ContinuousLinearMap.id ℝ W - e.comp ℓ).comp Q

/-- **Slice = right-inverse range.** If `D Q = 1`, `D e = 0`, `ℓ e = 1` and `e ℓ = 1` on `ker D`,
then `(1 - e ℓ) Q` is a right inverse of `D`, its range is exactly `ker ℓ`, and its norm is at
most `(1 + ‖e‖ ‖ℓ‖) ‖Q‖`. -/
theorem sliceRightInverse_spec (D : W →L[ℝ] Y) (Q : Y →L[ℝ] W) (ℓ : W →L[ℝ] G)
    (e : G →L[ℝ] W) (hDQ : D.comp Q = ContinuousLinearMap.id ℝ Y) (hDe : D.comp e = 0)
    (hℓe : ℓ.comp e = ContinuousLinearMap.id ℝ G) (hker : ∀ k, D k = 0 → e (ℓ k) = k) :
    D.comp (sliceRightInverse Q ℓ e) = ContinuousLinearMap.id ℝ Y ∧
      (∀ x, x ∈ (sliceRightInverse Q ℓ e).range ↔ ℓ x = 0) ∧
      ‖sliceRightInverse Q ℓ e‖ ≤ (1 + ‖e‖ * ‖ℓ‖) * ‖Q‖ := by
  have hDQy : ∀ y, D (Q y) = y := fun y ↦ DFunLike.congr_fun hDQ y
  have hDey : ∀ g, D (e g) = 0 := fun g ↦ by
    simpa using DFunLike.congr_fun hDe g
  have hℓey : ∀ g, ℓ (e g) = g := fun g ↦ by
    simpa using DFunLike.congr_fun hℓe g
  have happ : ∀ y, sliceRightInverse Q ℓ e y = Q y - e (ℓ (Q y)) := fun y ↦ rfl
  refine ⟨?_, fun x ↦ ⟨?_, fun hx ↦ ?_⟩, ?_⟩
  · ext y
    simp only [ContinuousLinearMap.comp_apply, happ, map_sub, hDQy, hDey, sub_zero,
      ContinuousLinearMap.id_apply]
  · rintro ⟨y, rfl⟩
    change ℓ (sliceRightInverse Q ℓ e y) = 0
    rw [happ, map_sub, hℓey, sub_self]
  · refine ⟨D x, ?_⟩
    change sliceRightInverse Q ℓ e (D x) = x
    have hk : D (x - Q (D x)) = 0 := by rw [map_sub, hDQy, sub_self]
    have hek := hker _ hk
    rw [map_sub, hx, zero_sub, map_neg] at hek
    rw [happ]
    -- `e (ℓ (Q (D x))) = Q (D x) - x`
    have h2 : e (ℓ (Q (D x))) = Q (D x) - x := by
      rw [← neg_sub x (Q (D x)), ← hek, neg_neg]
    rw [h2, sub_sub_cancel]
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg Q)
    refine (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le ?_)
    exact ContinuousLinearMap.opNorm_comp_le _ _

/-- **The kernel frame from index two.** If `ker D` has dimension two, `e : ℝ² → W` maps into
`ker D` and `ℓ e = 1`, then `e ℓ = 1` on `ker D`. -/
theorem eq_of_ker_of_finrank_two (D : W →L[ℝ] Y) (ℓ : W →L[ℝ] (Fin 2 → ℝ))
    (e : (Fin 2 → ℝ) →L[ℝ] W) (hDe : D.comp e = 0)
    (hℓe : ℓ.comp e = ContinuousLinearMap.id ℝ (Fin 2 → ℝ))
    (hdim : Module.finrank ℝ (LinearMap.ker D.toLinearMap) = 2) :
    ∀ k, D k = 0 → e (ℓ k) = k := by
  have hℓey : ∀ g, ℓ (e g) = g := fun g ↦ by
    simpa using DFunLike.congr_fun hℓe g
  have hDey : ∀ g, D (e g) = 0 := fun g ↦ by
    simpa using DFunLike.congr_fun hDe g
  have hinj : Function.Injective e := fun g g' h ↦ by
    rw [← hℓey g, ← hℓey g', h]
  have hle : LinearMap.range e.toLinearMap ≤ LinearMap.ker D.toLinearMap := by
    rintro _ ⟨g, rfl⟩
    exact hDey g
  have hfin : FiniteDimensional ℝ (LinearMap.ker D.toLinearMap) :=
    Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  have hrank : Module.finrank ℝ (LinearMap.range e.toLinearMap) = 2 := by
    rw [LinearMap.finrank_range_of_inj (f := e.toLinearMap) hinj]
    simp
  have heq : LinearMap.range e.toLinearMap = LinearMap.ker D.toLinearMap :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [hrank, hdim])
  intro k hk
  have hk' : k ∈ LinearMap.range e.toLinearMap := by
    rw [heq]
    exact hk
  obtain ⟨g, rfl⟩ := hk'
  change e (ℓ (e g)) = e g
  rw [hℓey]

end Slice

section Strip

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (A : StripData form) {L₀ L₁ : Set M}
  {input middle output : HamiltonianChord A L₀ L₁}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Strip coverage from sliced closeness.** Suppose that for every `R > R₀` the glued zero
`sol R` is the only zero of `sec R` in the region of `C R` and in `range (Q R)` whose continuous
values have sup norm at most `ν₀ > 0`, and that the geometric slice `ker (ℓ R)` lies in
`range (Q R)` (e.g. `Q R = sliceRightInverse …`). Then, under `SliceCloseness`, every sequence of
strips converging to the broken pair `(v, u)` is eventually a translate of a glued strip
`(C R).map (sol R)` with `R` arbitrarily large. -/
theorem stripCover_of_sliceCloseness {δ : ℝ} {planes : ℝ → Bool → ℝ → Submodule ℝ E}
    {C : ∀ R : ℝ, SpatialStripTube I (M := M) δ (planes R)}
    {sec : ∀ R : ℝ, StripW1p δ (planes R) 4 → StripLp (E := E) 4}
    {ℓ : ∀ R : ℝ, StripW1p δ (planes R) 4 →L[ℝ] (Fin 2 → ℝ)}
    {Q : ∀ R : ℝ, StripLp (E := E) 4 →L[ℝ] StripW1p δ (planes R) 4}
    {sol : ∀ R : ℝ, StripW1p δ (planes R) 4} {u : Strip A middle output}
    {v : Strip A input middle} {R₀ ν₀ : ℝ} (hν₀ : 0 < ν₀)
    (hslice : ∀ R, R₀ < R → ∀ b, ℓ R b = 0 → b ∈ (Q R).range)
    (huniq : ∀ R, R₀ < R → ∀ b ∈ (C R).region, b ∈ (Q R).range → sec R b = 0 →
      ‖(C R).fullBoundedValue b‖ ≤ ν₀ → b = sol R)
    (hclose : SliceCloseness A C sec ℓ u v) :
    ∀ w : ℕ → Strip A input output, StripBrokenConverges A w u v → ∀ R₁ : ℝ,
      ∀ᶠ m in atTop, ∃ R, R₀ < R ∧ R₁ < R ∧ ∃ a : ℝ, ∀ z ∈ closedStrip,
        stripMap ((C R).map (sol R)) z = stripMap (w m).map (z + (a, 0)) := by
  intro w hw R₁
  filter_upwards [hclose w hw ν₀ hν₀ (max R₀ R₁)] with m hm
  obtain ⟨R, hR, a, b, hbreg, hbℓ, hbval, hbz, hmap⟩ := hm
  have hR₀ : R₀ < R := lt_of_le_of_lt (le_max_left _ _) hR
  have hb : b = sol R := huniq R hR₀ b hbreg (hslice R hR₀ b hbℓ) hbz hbval
  subst hb
  exact ⟨R, hR₀, lt_of_le_of_lt (le_max_right _ _) hR, a, hmap⟩

end Strip

end JainFirst.Unconditional.Gluing
