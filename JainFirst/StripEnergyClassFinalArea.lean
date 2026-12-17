module

public import JainFirst.StripCapsSquare
public import JainFirst.StripEnergyClass
public import Mathlib.MeasureTheory.Function.Jacobian
import all JainFirst.StripCapsSquare
import all JainFirst.StripEnergyClass

/-!
# The area of a capped strip square

The area of the join of a left cap, a strip window over `[a, b] × [0, 1]`, and a reversed right
cap is exactly the area of the left cap, plus the symplectic area of the strip window, minus
the area of the right cap. The square is split into five vertical bands: the two caps, two bands
on which the joined map is constant in the first variable, and the window. On each band the
joined map is locally a composition of a fixed map with a product of two real functions, and the
change-of-variables formula applies.
-/

public noncomputable section

open Filter Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst

local notation "χ" => Real.smoothTransition
local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "P" => 𝓘(ℝ, ℝ × ℝ)

section Transition

theorem expNegInvGlue_lt_of_lt {x y : ℝ} (hxy : x < y) (hy : 0 < y) :
    expNegInvGlue x < expNegInvGlue y := by
  by_cases hx : x ≤ 0
  · rw [expNegInvGlue.zero_of_nonpos hx]
    exact expNegInvGlue.pos_of_pos hy
  · push Not at hx
    simp only [expNegInvGlue, not_le.mpr hx, not_le.mpr hy, ite_false]
    exact Real.exp_lt_exp.mpr (neg_lt_neg (inv_strictAnti₀ hx hxy))

/-- The smooth transition is strictly increasing on the unit interval. -/
theorem smoothTransition_strictMonoOn : StrictMonoOn χ T := by
  intro x hx y hy hxy
  have hdx := Real.smoothTransition.pos_denom x
  have hdy := Real.smoothTransition.pos_denom y
  change expNegInvGlue x / (expNegInvGlue x + expNegInvGlue (1 - x)) <
    expNegInvGlue y / (expNegInvGlue y + expNegInvGlue (1 - y))
  rw [div_lt_div_iff₀ hdx hdy]
  have h₁ : expNegInvGlue x < expNegInvGlue y :=
    expNegInvGlue_lt_of_lt hxy (hx.1.trans_lt hxy)
  have h₂ : expNegInvGlue (1 - y) ≤ expNegInvGlue (1 - x) :=
    expNegInvGlue.monotone (by linarith)
  have h₃ : 0 < expNegInvGlue (1 - x) :=
    expNegInvGlue.pos_of_pos (by linarith [hy.2])
  have h₄ := expNegInvGlue.nonneg x
  nlinarith [mul_le_mul_of_nonneg_left h₂ h₄, mul_lt_mul_of_pos_right h₁ h₃]

theorem hasDerivAt_smoothTransition (x : ℝ) :
    HasDerivAt χ (deriv χ x) x :=
  (Real.smoothTransition.contDiff.differentiable (n := 1) one_ne_zero x).hasDerivAt

theorem deriv_smoothTransition_nonneg (x : ℝ) : 0 ≤ deriv χ x :=
  Real.smoothTransition.monotone.deriv_nonneg

end Transition

section ChangeOfVariables

/-- The image of a closed interval under a continuous monotone function. -/
theorem image_Icc_of_monotoneOn {f : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q)
    (hf : ContinuousOn f (Icc p q)) (hmono : MonotoneOn f (Icc p q)) :
    f '' Icc p q = Icc (f p) (f q) :=
  Subset.antisymm
    (image_subset_iff.mpr fun _ hx ↦
      ⟨hmono ⟨le_rfl, hpq⟩ hx hx.1, hmono hx ⟨hpq, le_rfl⟩ hx.2⟩)
    (intermediate_value_Icc hpq hf)

/-- The image of a closed interval under a continuous antitone function. -/
theorem image_Icc_of_antitoneOn {f : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q)
    (hf : ContinuousOn f (Icc p q)) (hanti : AntitoneOn f (Icc p q)) :
    f '' Icc p q = Icc (f q) (f p) :=
  Subset.antisymm
    (image_subset_iff.mpr fun _ hx ↦
      ⟨hanti hx ⟨hpq, le_rfl⟩ hx.2, hanti ⟨le_rfl, hpq⟩ hx hx.1⟩)
    (intermediate_value_Icc' hpq hf)

private theorem det_prodMap_smulRight (c d : ℝ) :
    ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c).prodMap
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d)).det = c * d := by
  rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap]
  simp

/-- Change of variables for a product of two injective real functions. -/
theorem setIntegral_image_prod {f h f' h' : ℝ → ℝ} {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hf : ∀ x ∈ A, HasDerivWithinAt f (f' x) A x) (hh : ∀ t ∈ B, HasDerivWithinAt h (h' t) B t)
    (hfi : InjOn f A) (hhi : InjOn h B) (G : ℝ × ℝ → ℝ) :
    (∫ z in (f '' A) ×ˢ (h '' B), G z) =
      ∫ z in A ×ˢ B, |f' z.1 * h' z.2| * G (f z.1, h z.2) := by
  have hd : ∀ z ∈ A ×ˢ B, HasFDerivWithinAt (Prod.map f h)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' z.1)).prodMap
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (h' z.2))) (A ×ˢ B) z := by
    intro z hz
    apply HasFDerivWithinAt.prodMap
    · exact ((hf z.1 hz.1).hasFDerivWithinAt).mono (fun x ⟨w, hw, hwx⟩ ↦ hwx ▸ hw.1)
    · exact ((hh z.2 hz.2).hasFDerivWithinAt).mono (fun x ⟨w, hw, hwx⟩ ↦ hwx ▸ hw.2)
  have := integral_image_eq_integral_abs_det_fderiv_smul volume (hA.prod hB) hd
    (hfi.prodMap hhi) G
  rw [prodMap_image_prod] at this
  rw [this]
  refine setIntegral_congr_fun (hA.prod hB) fun z _ ↦ ?_
  rw [det_prodMap_smulRight, smul_eq_mul]
  rfl

end ChangeOfVariables

section Density

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Near a point where a plane map is a fixed map composed with a product of two real
functions, its area density is the product of their derivatives times the density of the
fixed map, computed within any set containing the image of the product. -/
theorem planeAreaDensity_eq_of_eventuallyEq_prod {φ : RoughForm I M ℝ 2}
    {W k : ℝ × ℝ → M} {Ω : Set (ℝ × ℝ)} {f h : ℝ → ℝ} {f' h' : ℝ} {z : ℝ × ℝ}
    (hW : W =ᶠ[𝓝 z] fun w ↦ k (f w.1, h w.2))
    (hk : MDifferentiableWithinAt P I k Ω (f z.1, h z.2))
    (hΩ : ∀ w : ℝ × ℝ, (f w.1, h w.2) ∈ Ω)
    (hf : HasDerivAt f f' z.1) (hh : HasDerivAt h h' z.2) :
    planeAreaDensity φ W z = f' * h' * φ (k (f z.1, h z.2))
      ![mfderivWithin P I k Ω (f z.1, h z.2) (1, 0),
        mfderivWithin P I k Ω (f z.1, h z.2) (0, 1)] := by
  let Φ : ℝ × ℝ → ℝ × ℝ := fun w ↦ (f w.1, h w.2)
  have hΦ := (hf.hasFDerivAt.comp z hasFDerivAt_fst).prodMk
    (hh.hasFDerivAt.comp z hasFDerivAt_snd)
  set D := ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) f').comp
    (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) h').comp
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) with hDdef
  have hD₁ : D (1, 0) = f' • ((1, 0) : ℝ × ℝ) := by simp [hDdef]
  have hD₂ : D (0, 1) = h' • ((0, 1) : ℝ × ℝ) := by simp [hDdef]
  have hcomp : HasMFDerivAt P I (k ∘ Φ) z ((mfderivWithin P I k Ω (Φ z)).comp D) := by
    have h₁ := hk.hasMFDerivWithinAt.comp z
      (hasMFDerivAt_iff_hasFDerivAt.mpr hΦ).hasMFDerivWithinAt (s := univ)
      (fun w _ ↦ hΩ w)
    exact hasMFDerivWithinAt_univ.mp h₁
  have hWd := hcomp.congr_of_eventuallyEq_abuse hW
  have hWz : W z = k (Φ z) := hW.eq_of_nhds
  rw [planeAreaDensity, hWd.mfderiv]
  change φ (W z) ![(mfderivWithin P I k Ω (Φ z)) (D (1, 0)),
    (mfderivWithin P I k Ω (Φ z)) (D (0, 1))] = _
  have e₁ : (mfderivWithin P I k Ω (Φ z)) (D (1, 0)) =
      f' • (mfderivWithin P I k Ω (Φ z)) (1, 0) := by
    rw [hD₁]
    exact (mfderivWithin P I k Ω (Φ z)).map_smul f' _
  have e₂ : (mfderivWithin P I k Ω (Φ z)) (D (0, 1)) =
      h' • (mfderivWithin P I k Ω (Φ z)) (0, 1) := by
    rw [hD₂]
    exact (mfderivWithin P I k Ω (Φ z)).map_smul h' _
  rw [e₁, e₂, hWz]
  have hv : ![f' • mfderivWithin P I k Ω (Φ z) (1, 0), h' • mfderivWithin P I k Ω (Φ z) (0, 1)] =
      fun i ↦ (![f', h'] i) • (![mfderivWithin P I k Ω (Φ z) (1, 0),
        mfderivWithin P I k Ω (Φ z) (0, 1)] i) := by
    ext i
    fin_cases i <;> rfl
  rw [hv, ContinuousAlternatingMap.map_smul_univ, Fin.prod_univ_two, smul_eq_mul]
  rfl

end Density

section Join

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem integrableOn_prod_split {f : ℝ × ℝ → ℝ} {X Y : Set ℝ}
    (hXY : Disjoint X Y) (hY : MeasurableSet Y) (hf : IntegrableOn f ((X ∪ Y) ×ˢ T)) :
    (∫ z in (X ∪ Y) ×ˢ T, f z) = (∫ z in X ×ˢ T, f z) + ∫ z in Y ×ˢ T, f z := by
  rw [union_prod] at hf ⊢
  exact setIntegral_union (disjoint_prod.mpr (Or.inl hXY)) (hY.prod measurableSet_Icc)
    (hf.mono_set subset_union_left) (hf.mono_set subset_union_right)

private theorem disjoint_Icc_Ioc {p q r : ℝ} : Disjoint (Icc p q) (Ioc q r) :=
  disjoint_left.mpr fun _ h₁ h₂ ↦ (not_le.mpr h₂.1) h₁.2

private theorem disjoint_Ioo_Icc {p q r : ℝ} : Disjoint (Ioo p q) (Icc q r) :=
  disjoint_left.mpr fun _ h₁ h₂ ↦ (not_le.mpr h₁.2) h₂.1

/-- The window parameter of a capped strip square, as a function of the first coordinate. -/
def stripCapsWindowParam (a b x : ℝ) : ℝ := a + (b - a) * χ (6 * x - 5 / 2)

theorem hasDerivAt_stripCapsWindowParam (a b x : ℝ) :
    HasDerivAt (stripCapsWindowParam a b) ((b - a) * (deriv χ (6 * x - 5 / 2) * 6)) x := by
  have h := (hasDerivAt_smoothTransition (6 * x - 5 / 2)).comp x
    (((hasDerivAt_id x).const_mul 6).sub_const (5 / 2))
  simp only [mul_one] at h
  exact (h.const_mul (b - a)).const_add a

/-- **Exact area of a capped strip square.** For a strip smooth on the closed band and two
smooth caps with radially constant plateaus beyond their attaching sides, the area of the joined
square is the area of the left cap plus the symplectic area of the window minus the area of the
right cap. -/
theorem integral_planeAreaDensity_stripCapsJoin {form : SmoothTwoForm I M}
    {u cm cp : ℝ × ℝ → M} {a b : ℝ} (hab : a < b)
    (hu : ContMDiffOn P I ∞ u S) (hm : ContMDiff P I ∞ cm) (hp : ContMDiff P I ∞ cp)
    (hm₁ : ∀ r, 1 ≤ r → ∀ t, cm (r, t) = u (a, χ t))
    (hp₁ : ∀ r, 1 ≤ r → ∀ t, cp (r, t) = u (b, χ t)) :
    (∫ z in unitSquare, planeAreaDensity form.val (stripCapsJoin u cm cp a b) z) =
      (∫ z in unitSquare, planeAreaDensity form.val cm z) +
        (∫ z in Icc a b ×ˢ T, stripSymplecticAreaDensity form u z) -
          ∫ z in unitSquare, planeAreaDensity form.val cp z := by
  set W := stripCapsJoin u cm cp a b with hWdef
  set ρ := planeAreaDensity form.val W
  have hW := contMDiff_stripCapsJoin hu hm hp hm₁ hp₁
  have hcont : Continuous ρ := continuousOn_univ.mp <|
    (form.isSmoothForm.of_le (by simp)).continuousOn_apply_mfderiv isOpen_univ
      (hW.contMDiffOn.of_le (by simp)) (1, 0) (0, 1)
  have hint : IntegrableOn ρ unitSquare :=
    hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have huχ (c : ℝ) (t : ℝ) : MDifferentiableWithinAt P I u S (c, χ t) :=
    (hu.mdifferentiableOn (by simp)) _
      ⟨mem_univ _, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hΩ (f : ℝ → ℝ) (w : ℝ × ℝ) : (f w.1, χ w.2) ∈ S :=
    ⟨mem_univ _, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  -- the five eventual descriptions of the joined map
  have hEm {z : ℝ × ℝ} (hz : z.1 < 1 / 3) :
      W =ᶠ[𝓝 z] fun w ↦ cm ((fun x ↦ 6 * x) w.1, id w.2) := by
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hz] with w hw
    simp only [hWdef, stripCapsJoin, id, le_of_lt (show w.1 < 1 / 3 from hw), ↓reduceIte]
  have hEp {z : ℝ × ℝ} (hz : 2 / 3 < z.1) :
      W =ᶠ[𝓝 z] fun w ↦ cp ((fun x ↦ 6 * (1 - x)) w.1, id w.2) := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hz] with w hw
    have hw' : (2 / 3 : ℝ) < w.1 := hw
    simp only [hWdef, stripCapsJoin, id, not_le.mpr hw', not_le.mpr ((by norm_num : (1 / 3 : ℝ) <
      2 / 3).trans hw'), ↓reduceIte]
  have hEw {z : ℝ × ℝ} (hz₁ : 1 / 3 < z.1) (hz₂ : z.1 < 2 / 3) :
      W =ᶠ[𝓝 z] fun w ↦ u (stripCapsWindowParam a b w.1, χ w.2) := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hz₁,
      (isOpen_lt continuous_fst continuous_const).mem_nhds hz₂] with w hw₁ hw₂
    have h₁ : ¬ w.1 ≤ 1 / 3 := not_le.mpr hw₁
    have h₂ : w.1 ≤ 2 / 3 := le_of_lt hw₂
    simp only [hWdef, stripCapsJoin, h₁, h₂, ↓reduceIte]
    rfl
  have hEa {z : ℝ × ℝ} (hz₁ : 1 / 6 < z.1) (hz₂ : z.1 < 5 / 12) :
      W =ᶠ[𝓝 z] fun w ↦ u ((fun _ ↦ a) w.1, χ w.2) := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hz₁,
      (isOpen_lt continuous_fst continuous_const).mem_nhds hz₂] with w hw₁ hw₂
    have hw₁' : (1 / 6 : ℝ) < w.1 := hw₁
    have hw₂' : w.1 < (5 / 12 : ℝ) := hw₂
    simp only [hWdef, stripCapsJoin]
    split_ifs with h₁ h₂
    · exact hm₁ _ (by linarith) _
    · simp only [stripCapsWindow]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]
    · exact absurd h₂ (by push Not; linarith)
  have hEb {z : ℝ × ℝ} (hz₁ : 7 / 12 < z.1) (hz₂ : z.1 < 5 / 6) :
      W =ᶠ[𝓝 z] fun w ↦ u ((fun _ ↦ b) w.1, χ w.2) := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hz₁,
      (isOpen_lt continuous_fst continuous_const).mem_nhds hz₂] with w hw₁ hw₂
    have hw₁' : (7 / 12 : ℝ) < w.1 := hw₁
    have hw₂' : w.1 < (5 / 6 : ℝ) := hw₂
    simp only [hWdef, stripCapsJoin]
    split_ifs with h₁ h₂
    · exact absurd h₁ (by push Not; linarith)
    · simp only [stripCapsWindow]
      rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
      ring_nf
    · exact hp₁ _ (by linarith) _
  -- the zero bands
  have hzero {X : Set ℝ} {c : ℝ} (hX : ∀ z : ℝ × ℝ, z.1 ∈ X →
      W =ᶠ[𝓝 z] fun w ↦ u ((fun _ ↦ c) w.1, χ w.2)) (hXm : MeasurableSet X) :
      (∫ z in X ×ˢ T, ρ z) = 0 := by
    calc (∫ z in X ×ˢ T, ρ z) = ∫ z in X ×ˢ T, (0 : ℝ) :=
          setIntegral_congr_fun (hXm.prod measurableSet_Icc) fun z hz ↦ by
            change planeAreaDensity form.val W z = 0
            rw [planeAreaDensity_eq_of_eventuallyEq_prod (hX z hz.1) (huχ c z.2) (hΩ _)
              (hasDerivAt_const z.1 c) (hasDerivAt_smoothTransition z.2)]
            simp
      _ = 0 := by simp
  have hsub {X : Set ℝ} (hX : X ⊆ Icc 0 1) : IntegrableOn ρ (X ×ˢ T) :=
    hint.mono_set (prod_mono hX subset_rfl)
  -- the left cap band
  have hLeft : (∫ z in Icc 0 (1 / 6) ×ˢ T, ρ z) =
      ∫ z in unitSquare, planeAreaDensity form.val cm z := by
    have hc := setIntegral_image_prod (f := fun x ↦ 6 * x) (h := id) (f' := fun _ ↦ 6 * 1)
      (h' := fun _ ↦ 1) (A := Icc 0 (1 / 6)) (B := T) measurableSet_Icc measurableSet_Icc
      (fun x _ ↦ ((hasDerivAt_id' x).const_mul 6).hasDerivWithinAt)
      (fun t _ ↦ (hasDerivAt_id t).hasDerivWithinAt)
      (fun x _ y _ hxy ↦ by simpa using hxy) (injOn_id _) (planeAreaDensity form.val cm)
    rw [image_Icc_of_monotoneOn (by norm_num) (by fun_prop)
      (fun x _ y _ hxy ↦ by linarith), image_id,
      show (6 : ℝ) * 0 = 0 by norm_num,
      show (6 : ℝ) * (1 / 6) = 1 by norm_num] at hc
    rw [unitSquare, hc]
    refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦ ?_
    change planeAreaDensity form.val W z = _
    rw [planeAreaDensity_eq_of_eventuallyEq_prod (hEm (by linarith [hz.1.2]))
      ((hm.mdifferentiableAt (by simp)).mdifferentiableWithinAt (s := univ))
      (fun _ ↦ mem_univ _) ((hasDerivAt_id' z.1).const_mul 6) (hasDerivAt_id z.2)]
    simp only [planeAreaDensity, mfderivWithin_univ, id]
    norm_num
  -- the right cap band
  have hRight : (∫ z in Icc (5 / 6) 1 ×ˢ T, ρ z) =
      -∫ z in unitSquare, planeAreaDensity form.val cp z := by
    have hc := setIntegral_image_prod (f := fun x ↦ 6 * (1 - x)) (h := id)
      (f' := fun _ ↦ 6 * -1) (h' := fun _ ↦ 1) (A := Icc (5 / 6) 1) (B := T)
      measurableSet_Icc measurableSet_Icc
      (fun x _ ↦ (((hasDerivAt_id' x).const_sub 1).const_mul 6).hasDerivWithinAt)
      (fun t _ ↦ (hasDerivAt_id t).hasDerivWithinAt)
      (fun x _ y _ hxy ↦ by dsimp only at hxy; linarith) (injOn_id _)
      (planeAreaDensity form.val cp)
    rw [image_Icc_of_antitoneOn (by norm_num) (by fun_prop)
      (fun x _ y _ hxy ↦ by linarith), image_id,
      show (6 : ℝ) * (1 - 1) = 0 by norm_num,
      show (6 : ℝ) * (1 - 5 / 6) = 1 by norm_num] at hc
    rw [unitSquare, hc, ← integral_neg]
    refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦ ?_
    change planeAreaDensity form.val W z = _
    rw [planeAreaDensity_eq_of_eventuallyEq_prod (hEp (by linarith [hz.1.1]))
      ((hp.mdifferentiableAt (by simp)).mdifferentiableWithinAt (s := univ))
      (fun _ ↦ mem_univ _) (((hasDerivAt_id' z.1).const_sub 1).const_mul 6)
      (hasDerivAt_id z.2)]
    simp only [planeAreaDensity, mfderivWithin_univ, id]
    norm_num
  -- the window band
  have hWindow : (∫ z in Icc (5 / 12) (7 / 12) ×ˢ T, ρ z) =
      ∫ z in Icc a b ×ˢ T, stripSymplecticAreaDensity form u z := by
    have hmono : StrictMonoOn (stripCapsWindowParam a b) (Icc (5 / 12) (7 / 12)) := by
      intro x hx y hy hxy
      have := smoothTransition_strictMonoOn
        (show 6 * x - 5 / 2 ∈ T from ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        (show 6 * y - 5 / 2 ∈ T from ⟨by linarith [hy.1], by linarith [hy.2]⟩)
        (by linarith)
      unfold stripCapsWindowParam
      nlinarith
    have hc := setIntegral_image_prod (f := stripCapsWindowParam a b) (h := χ)
      (f' := fun x ↦ (b - a) * (deriv χ (6 * x - 5 / 2) * 6)) (h' := deriv χ)
      (A := Icc (5 / 12) (7 / 12)) (B := T) measurableSet_Icc measurableSet_Icc
      (fun x _ ↦ (hasDerivAt_stripCapsWindowParam a b x).hasDerivWithinAt)
      (fun t _ ↦ (hasDerivAt_smoothTransition t).hasDerivWithinAt)
      hmono.injOn smoothTransition_strictMonoOn.injOn (stripSymplecticAreaDensity form u)
    rw [image_Icc_of_monotoneOn (by norm_num)
        (by unfold stripCapsWindowParam; fun_prop) hmono.monotoneOn,
      image_Icc_of_monotoneOn zero_le_one Real.smoothTransition.continuous.continuousOn
        smoothTransition_strictMonoOn.monotoneOn] at hc
    have h₁ : stripCapsWindowParam a b (5 / 12) = a := by
      simp [stripCapsWindowParam, show (6 : ℝ) * (5 / 12) - 5 / 2 = 0 by norm_num]
    have h₂ : stripCapsWindowParam a b (7 / 12) = b := by
      simp [stripCapsWindowParam, show (6 : ℝ) * (7 / 12) - 5 / 2 = 1 by norm_num]
    rw [h₁, h₂, Real.smoothTransition.zero, Real.smoothTransition.one] at hc
    rw [hc]
    refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦ ?_
    change planeAreaDensity form.val W z = _
    rw [planeAreaDensity_eq_of_eventuallyEq_prod
      (hEw (by linarith [hz.1.1]) (by linarith [hz.1.2])) (huχ _ z.2) (hΩ _)
      (hasDerivAt_stripCapsWindowParam a b z.1) (hasDerivAt_smoothTransition z.2),
      abs_of_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hab.le)
        (mul_nonneg (deriv_smoothTransition_nonneg _) (by norm_num)))
        (deriv_smoothTransition_nonneg _))]
    rfl
  -- the two constant bands
  have hZa : (∫ z in Ioo (1 / 6) (5 / 12) ×ˢ T, ρ z) = 0 :=
    hzero (fun z hz ↦ hEa hz.1 hz.2) measurableSet_Ioo
  have hZb : (∫ z in Ioo (7 / 12) (5 / 6) ×ˢ T, ρ z) = 0 :=
    hzero (fun z hz ↦ hEb hz.1 hz.2) measurableSet_Ioo
  -- splitting the square
  have s₁ : unitSquare = (Icc 0 (1 / 6) ∪ Ioc (1 / 6) 1) ×ˢ T := by
    rw [Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num)]
    rfl
  have s₂ : Ioc (1 / 6 : ℝ) 1 = Ioo (1 / 6) (5 / 12) ∪ Icc (5 / 12) 1 :=
    (Ioo_union_Icc_eq_Ioc (by norm_num) (by norm_num)).symm
  have s₃ : Icc (5 / 12 : ℝ) 1 = Icc (5 / 12) (7 / 12) ∪ Ioc (7 / 12) 1 :=
    (Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num)).symm
  have s₄ : Ioc (7 / 12 : ℝ) 1 = Ioo (7 / 12) (5 / 6) ∪ Icc (5 / 6) 1 :=
    (Ioo_union_Icc_eq_Ioc (by norm_num) (by norm_num)).symm
  have hsplit : (∫ z in unitSquare, ρ z) =
      (∫ z in Icc 0 (1 / 6) ×ˢ T, ρ z) + ((∫ z in Ioo (1 / 6) (5 / 12) ×ˢ T, ρ z) +
        ((∫ z in Icc (5 / 12) (7 / 12) ×ˢ T, ρ z) + ((∫ z in Ioo (7 / 12) (5 / 6) ×ˢ T, ρ z) +
          ∫ z in Icc (5 / 6) 1 ×ˢ T, ρ z))) := by
    have i₁ : IntegrableOn ρ ((Icc 0 (1 / 6) ∪ Ioc (1 / 6) 1) ×ˢ T) := by
      rw [← s₁]
      exact hint
    rw [s₁, integrableOn_prod_split disjoint_Icc_Ioc measurableSet_Ioc i₁, s₂,
      integrableOn_prod_split disjoint_Ioo_Icc measurableSet_Icc
        (by rw [← s₂]; exact hsub (Ioc_subset_Icc_self.trans
          (Icc_subset_Icc_left (by norm_num)))),
      s₃, integrableOn_prod_split disjoint_Icc_Ioc measurableSet_Ioc
        (by rw [← s₃]; exact hsub (Icc_subset_Icc_left (by norm_num))),
      s₄, integrableOn_prod_split disjoint_Ioo_Icc measurableSet_Icc
        (by rw [← s₄]; exact hsub (Ioc_subset_Icc_self.trans
          (Icc_subset_Icc_left (by norm_num))))]
  rw [hsplit, hLeft, hZa, hWindow, hZb, hRight]
  ring

end Join

end JainFirst
