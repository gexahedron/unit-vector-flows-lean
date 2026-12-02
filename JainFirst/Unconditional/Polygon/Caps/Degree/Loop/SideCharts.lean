module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Loop.SideFrames

/-!
# Oriented side charts of the glued loop (CD-5, step C, side members)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11h: along the polygon sides the glued loop is oriented by the
brane orientation. Locally on the circle this is a continuous family of brane frames on a short open arc.

* `loop_exists_arc`: every point `w₀` of the circle has an open arc `U ∋ w₀` that is the image of a path
  `cA : C(ChordInterval, ℂ)` inside a given open set `V ∋ w₀` and the circle, with a local inverse `τ` continuous on
  `U` (`Complex.arg` of `w / w₀`);
* **`exists_loopSideChart`**: for every circle point `w₀` an open set `U` with a continuous family of brane frames on
  `U` of one side `i`, all points of `U` lying on side `i` with `dep_k < ρ_k + 1` for every end; `U` contains `w₀`
  whenever `w₀` is a surface point with `dep_k ≤ ρ_k` for every end.
-/

public noncomputable section

open Complex Filter Function Manifold Module Set TauCeti
open scoped ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Caps.Excision JainFirst.NativeInterface.V2.MarkedAffineSplice

/-- **Short arcs of the circle**: a path through `w₀` inside `V` and the circle whose image contains an open arc around
`w₀`, with a continuous local inverse on the arc. -/
theorem loop_exists_arc (w₀ : Circle) {V : Set ℂ} (hV : IsOpen V) (hw₀ : (w₀ : ℂ) ∈ V) :
    ∃ (U : Set Circle) (cA : C(ChordInterval, ℂ)) (τ : Circle → ChordInterval),
      IsOpen U ∧ w₀ ∈ U ∧ (∀ t, cA t ∈ V ∩ Metric.sphere (0 : ℂ) 1) ∧ (∀ w ∈ U, ContinuousAt τ w) ∧
      ∀ w ∈ U, cA (τ w) = w := by
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 hV _ hw₀
  set ε : ℝ := min (ε₀ / 2) 1 with hε
  have hε0 : 0 < ε := lt_min (by linarith) one_pos
  have hεε₀ : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hεπ : ε < Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_gt_three])
  let ζ : Circle → ℂ := fun w ↦ (w : ℂ) / (w₀ : ℂ)
  have hζc : Continuous ζ := continuous_subtype_val.div_const _
  have hw₀0 : (w₀ : ℂ) ≠ 0 := Circle.coe_ne_zero w₀
  have hζnorm : ∀ w, ‖ζ w‖ = 1 := fun w ↦ by simp [ζ]
  let θ : Circle → ℝ := fun w ↦ Complex.arg (ζ w)
  let U : Set Circle := {w | |θ w| < ε}
  have hslit : ∀ w ∈ U, ζ w ∈ slitPlane := by
    intro w hw
    rw [mem_slitPlane_iff_arg]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hw' : |θ w| < ε := hw
      have h' : |θ w| = Real.pi := by
        change |Complex.arg (ζ w)| = Real.pi
        rw [h, abs_of_pos Real.pi_pos]
      linarith
    · have h' := hζnorm w
      rw [h, norm_zero] at h'
      exact zero_ne_one h'
  have hθc : ∀ w ∈ U, ContinuousAt θ w := fun w hw ↦
    (continuousAt_arg (hslit w hw)).comp hζc.continuousAt
  have hUo : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    exact (continuous_abs.continuousAt.comp (hθc w hw)).eventually (Iio_mem_nhds hw)
  let τr : Circle → ℝ := fun w ↦ (θ w / ε + 1) / 2
  let τ : Circle → ChordInterval := fun w ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (τr w)
  let cA : C(ChordInterval, ℂ) :=
    ⟨fun t ↦ (w₀ : ℂ) * Complex.exp (((ε * (2 * (t : ℝ) - 1) : ℝ) : ℂ) * Complex.I), by fun_prop⟩
  refine ⟨U, cA, τ, hUo, ?_, fun t ↦ ⟨?_, ?_⟩, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · change |Complex.arg ((w₀ : ℂ) / w₀)| < ε
    rw [div_self hw₀0, arg_one, abs_zero]
    exact hε0
  · apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : cA t - w₀ = (w₀ : ℂ) * (Complex.exp (Complex.I * ((ε * (2 * (t : ℝ) - 1) : ℝ) : ℂ)) - 1) := by
      change (w₀ : ℂ) * Complex.exp (((ε * (2 * (t : ℝ) - 1) : ℝ) : ℂ) * Complex.I) - w₀ = _
      rw [mul_comm Complex.I]
      ring
    rw [h1, norm_mul, Circle.norm_coe, one_mul]
    refine lt_of_le_of_lt Real.norm_exp_I_mul_ofReal_sub_one_le ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hε0]
    have h2 : |2 * (t : ℝ) - 1| ≤ 1 := abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    nlinarith [abs_nonneg (2 * (t : ℝ) - 1)]
  · rw [mem_sphere_zero_iff_norm]
    change ‖(w₀ : ℂ) * Complex.exp (((ε * (2 * (t : ℝ) - 1) : ℝ) : ℂ) * Complex.I)‖ = 1
    rw [norm_mul, Circle.norm_coe, Complex.norm_exp_ofReal_mul_I, one_mul]
  · exact continuous_projIcc.continuousAt.comp
      ((((hθc w hw).div_const ε).add continuousAt_const).div_const 2)
  · have hw' : |θ w| < ε := hw
    obtain ⟨h1, h2⟩ := abs_lt.1 hw'
    have hm : τr w ∈ Icc (0 : ℝ) 1 := by
      have h3 : -1 < θ w / ε := by rw [lt_div_iff₀ hε0]; linarith
      have h4 : θ w / ε < 1 := by rw [div_lt_one hε0]; linarith
      constructor
      · change 0 ≤ (θ w / ε + 1) / 2
        linarith
      · change (θ w / ε + 1) / 2 ≤ 1
        linarith
    have hτ : (τ w : ℝ) = τr w := congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hm)
    have harg : ε * (2 * (τ w : ℝ) - 1) = θ w := by
      rw [hτ]
      change ε * (2 * ((θ w / ε + 1) / 2) - 1) = θ w
      field_simp
      ring
    change (w₀ : ℂ) * Complex.exp (((ε * (2 * (τ w : ℝ) - 1) : ℝ) : ℂ) * Complex.I) = w
    rw [harg]
    have he : Complex.exp ((θ w : ℂ) * Complex.I) = ζ w := by
      have h5 := Complex.norm_mul_exp_arg_mul_I (ζ w)
      rwa [hζnorm w, Complex.ofReal_one, one_mul] at h5
    rw [he]
    change (w₀ : ℂ) * ((w : ℂ) / (w₀ : ℂ)) = w
    field_simp

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "rk" => Fintype.card Dt

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Rh" => harmonicAffineEndRadii d₀.val hn

variable (M : SelectedLocalModel G φ a hn X d₀ x z u)

/-- **Oriented side charts**: around every circle point an open set carrying a continuous family of brane frames of
one side, inside that side and inside `dep_k < ρ_k + 1`; it contains the point when the point is a surface point with
`dep_k ≤ ρ_k` for every end. -/
theorem exists_loopSideChart [Nonempty Dt] {L : ℝ} (c : ExcisionCut M L) (w₀ : Circle) :
    ∃ (U : Set Circle) (sf : Circle → (Fin rk → ℝ) →L[ℝ] Fibre),
      IsOpen U ∧ ContinuousOn sf U ∧
      (∃ i, ∀ w ∈ U, (w : ℂ) ∈ d₀.val.side i ∧ (∀ k, (Rh).endDepth k w < c.ρ k + 1) ∧
        LoopBraneFrame M i w (sf w)) ∧
      ((w₀ : ℂ) ∈ d₀.val.surface → (∀ k, (Rh).endDepth k w₀ ≤ c.ρ k) → w₀ ∈ U) := by
  by_cases h : (w₀ : ℂ) ∈ d₀.val.surface ∧ ∀ k, (Rh).endDepth k w₀ ≤ c.ρ k
  · obtain ⟨hwS, hdeep⟩ := h
    obtain ⟨i, hi⟩ := exists_side_of_mem d₀.val hwS (circle_mem_discBoundary w₀)
    have hcont : ∀ k, ContinuousAt ((Rh).endDepth k) w₀ := fun k ↦
      ((Rh).endDepth_contDiffAt k hwS).continuousAt
    have hev : ∀ᶠ y in 𝓝 (w₀ : ℂ), ∀ k, (Rh).endDepth k y < c.ρ k + 1 :=
      Filter.eventually_all.2 fun k ↦ (hcont k).eventually (Iio_mem_nhds (by linarith [hdeep k]))
    obtain ⟨V₁, hV₁sub, hV₁, hw₀V₁⟩ := _root_.mem_nhds_iff.1 hev
    obtain ⟨V₂, hV₂, hw₀V₂, hV₂side⟩ := exists_open_side d₀.val i hi
    obtain ⟨U, cA, τ, hU, hw₀U, hcA, hτ, hcAτ⟩ := loop_exists_arc w₀ (hV₁.inter hV₂) ⟨hw₀V₁, hw₀V₂⟩
    have hcAi : ∀ t, cA t ∈ d₀.val.side i := fun t ↦ hV₂side ⟨(hcA t).1.2, (hcA t).2⟩
    obtain ⟨F, hFc, hF⟩ := exists_continuous_loopBraneFrame M cA hcAi
    refine ⟨U, fun w ↦ F (τ w), hU, fun w hw ↦ (hFc.continuousAt.comp (hτ w hw)).continuousWithinAt,
      ⟨i, fun w hw ↦ ⟨?_, fun k ↦ ?_, ?_⟩⟩, fun _ _ ↦ hw₀U⟩
    · rw [← hcAτ w hw]
      exact hcAi _
    · rw [← hcAτ w hw]
      exact hV₁sub (hcA _).1.1 k
    · have h1 := hF (τ w)
      rw [hcAτ w hw] at h1
      exact h1
  · refine ⟨∅, fun _ ↦ 0, isOpen_empty, continuousOn_empty _, ⟨0, fun w hw ↦ absurd hw (notMem_empty w)⟩,
      fun hwS hdeep ↦ absurd ⟨hwS, hdeep⟩ h⟩

end JainFirst.Unconditional.Polygon.Caps.Degree
