module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Elementary area correction for the moving planar test graph

Both test curves in the two-ended argument are global graphs with the same
horizontal tails. Their affine interpolation has an explicit vertical shear
and an explicit primitive. The swept collar has an area correction controlled
by the variation of the interpolation parameter, not by the variation of the
strip boundary. This replaces a general moving-Lagrangian flux calculation.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped Interval Topology

namespace JainFirst.Floer.PlanarGraphContinuation

/-- The interpolation between the two actual planar graph functions. -/
def height (σ₀ σ₁ : ℝ → ℝ) (r x : ℝ) : ℝ := σ₀ x + r * (σ₁ x - σ₀ x)

/-- A constructed primitive of the difference of the graph functions. -/
def primitive (σ₀ σ₁ : ℝ → ℝ) (x : ℝ) : ℝ := ∫ q in (0 : ℝ)..x, σ₁ q - σ₀ q

theorem hasDerivAt_primitive {σ₀ σ₁ : ℝ → ℝ}
    (h₀ : Continuous σ₀) (h₁ : Continuous σ₁) (x : ℝ) :
    HasDerivAt (primitive σ₀ σ₁) (σ₁ x - σ₀ x) x :=
  ((h₁.sub h₀).integral_hasStrictDerivAt 0 x).hasDerivAt

theorem continuous_primitive {σ₀ σ₁ : ℝ → ℝ}
    (h₀ : Continuous σ₀) (h₁ : Continuous σ₁) : Continuous (primitive σ₀ σ₁) :=
  continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_primitive h₀ h₁ x).continuousAt

/-- The graph motion is an explicit vertical shear. -/
def shear (σ₀ σ₁ : ℝ → ℝ) (r : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1, z.2 + r * (σ₁ z.1 - σ₀ z.1))

@[simp] theorem shear_zero (σ₀ σ₁ : ℝ → ℝ) (z : ℝ × ℝ) : shear σ₀ σ₁ 0 z = z := by
  simp [shear]

theorem shear_add (σ₀ σ₁ : ℝ → ℝ) (r t : ℝ) (z : ℝ × ℝ) :
    shear σ₀ σ₁ r (shear σ₀ σ₁ t z) = shear σ₀ σ₁ (r + t) z := by
  ext <;> simp [shear]; ring

@[simp] theorem shear_graph (σ₀ σ₁ : ℝ → ℝ) (r x : ℝ) :
    shear σ₀ σ₁ r (x, σ₀ x) = (x, height σ₀ σ₁ r x) := rfl

theorem shear_eq_self_of_eq {σ₀ σ₁ : ℝ → ℝ} {z : ℝ × ℝ}
    (h : σ₀ z.1 = σ₁ z.1) (r : ℝ) : shear σ₀ σ₁ r z = z := by
  simp [shear, h]

/-- The explicit shear solves its actual time-dependent motion equation. -/
theorem hasDerivAt_shear (σ₀ σ₁ : ℝ → ℝ) (r : ℝ) (z : ℝ × ℝ) :
    HasDerivAt (fun t ↦ shear σ₀ σ₁ t z) (0, σ₁ z.1 - σ₀ z.1) r := by
  simpa [shear] using (hasDerivAt_const r z.1).prodMk
    (((hasDerivAt_id r).mul_const (σ₁ z.1 - σ₀ z.1)).const_add z.2)

/-- The shear velocity satisfies the literal Hamiltonian identity for
`dx ∧ dy` and Hamiltonian `-primitive`. -/
theorem hamiltonian_directional_derivative {σ₀ σ₁ : ℝ → ℝ}
    (h₀ : Continuous σ₀) (h₁ : Continuous σ₁) (z v : ℝ × ℝ) :
    fderiv ℝ (fun w : ℝ × ℝ ↦ -primitive σ₀ σ₁ w.1) z v =
      (0 : ℝ) * v.2 - (σ₁ z.1 - σ₀ z.1) * v.1 := by
  have h := (hasDerivAt_primitive h₀ h₁ z.1).neg.hasFDerivAt.comp z hasFDerivAt_fst
  change HasFDerivAt (fun w : ℝ × ℝ ↦ -primitive σ₀ σ₁ w.1) _ z at h
  rw [h.fderiv]
  simp [ContinuousLinearMap.comp_apply, mul_comm]
  ring

/-- A literal collar joining the stationary graph to the moving lower boundary. -/
def collar (σ₀ σ₁ ρ x : ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (x z.1, height σ₀ σ₁ (z.2 * ρ z.1) (x z.1))

@[simp] theorem collar_lower (σ₀ σ₁ ρ x : ℝ → ℝ) (s : ℝ) :
    collar σ₀ σ₁ ρ x (s, 0) = (x s, σ₀ (x s)) := by simp [collar, height]

@[simp] theorem collar_upper (σ₀ σ₁ ρ x : ℝ → ℝ) (s : ℝ) :
    collar σ₀ σ₁ ρ x (s, 1) = (x s, height σ₀ σ₁ (ρ s) (x s)) := by
  simp [collar]

/-- The pullback coefficient of `dx ∧ dy`, evaluated on actual derivatives. -/
def areaDensity (f : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : ℝ :=
  (fderiv ℝ f z (1, 0)).1 * (fderiv ℝ f z (0, 1)).2 -
    (fderiv ℝ f z (1, 0)).2 * (fderiv ℝ f z (0, 1)).1

/-- The oriented area of the explicit collar on a finite parameter rectangle. -/
def collarArea (σ₀ σ₁ ρ x : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ s in a..b, ∫ t in (0 : ℝ)..1, areaDensity (collar σ₀ σ₁ ρ x) (s, t)

/-- The remaining area correction uses only the derivative of the chosen cutoff. -/
def correction (σ₀ σ₁ ρ x : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ s in a..b, deriv ρ s * primitive σ₀ σ₁ (x s)

set_option backward.isDefEq.respectTransparency false in
theorem collar_areaDensity {σ₀ σ₁ ρ x : ℝ → ℝ}
    (h₀ : ContDiff ℝ 1 σ₀) (h₁ : ContDiff ℝ 1 σ₁)
    (hρ : ContDiff ℝ 1 ρ) (hx : ContDiff ℝ 1 x) (z : ℝ × ℝ) :
    areaDensity (collar σ₀ σ₁ ρ x) z =
      deriv x z.1 * (ρ z.1 * (σ₁ (x z.1) - σ₀ (x z.1))) := by
  let X (w : ℝ × ℝ) := x w.1
  let Y (w : ℝ × ℝ) := σ₀ (x w.1) + w.2 * ρ w.1 * (σ₁ (x w.1) - σ₀ (x w.1))
  have hX : DifferentiableAt ℝ X z :=
    ((hx.differentiable (by norm_num)).differentiableAt).comp z differentiableAt_fst
  have hY : DifferentiableAt ℝ Y z := by
    have h₀x := (h₀.differentiable (by norm_num) (x z.1)).comp z hX
    have h₁x := (h₁.differentiable (by norm_num) (x z.1)).comp z hX
    have hρx := (hρ.differentiable (by norm_num) z.1).comp z differentiableAt_fst
    exact h₀x.add ((differentiableAt_snd.mul hρx).mul (h₁x.sub h₀x))
  have hXd := ((hx.differentiable (by norm_num) z.1).hasDerivAt.hasFDerivAt).comp z hasFDerivAt_fst
  change HasFDerivAt X _ z at hXd
  have hYt : HasDerivAt (fun t ↦ Y (z.1, t))
      (ρ z.1 * (σ₁ (x z.1) - σ₀ (x z.1))) z.2 := by
    simpa [Y] using ((((hasDerivAt_id z.2).mul_const (ρ z.1)).mul_const
      (σ₁ (x z.1) - σ₀ (x z.1))).const_add (σ₀ (x z.1)))
  have hYright := congrArg (fun A : ℝ →L[ℝ] ℝ ↦ A 1) (fderiv_slice_right hY)
  rw [hYt.hasFDerivAt.fderiv] at hYright
  have hYeq : fderiv ℝ Y z (0, 1) = ρ z.1 * (σ₁ (x z.1) - σ₀ (x z.1)) := by
    simpa using hYright.symm
  change areaDensity (fun w ↦ (X w, Y w)) z = _
  rw [areaDensity, (hX.hasFDerivAt.prodMk hY.hasFDerivAt).fderiv, hXd.fderiv]
  simp [ContinuousLinearMap.comp_apply, hYeq]

/-- The area of the actual collar is an endpoint term minus the explicit scalar
correction. The proof uses the fundamental theorem of calculus once. -/
theorem collarArea_eq {σ₀ σ₁ ρ x : ℝ → ℝ}
    (h₀ : ContDiff ℝ 1 σ₀) (h₁ : ContDiff ℝ 1 σ₁)
    (hρ : ContDiff ℝ 1 ρ) (hx : ContDiff ℝ 1 x) (a b : ℝ) :
    collarArea σ₀ σ₁ ρ x a b =
      ρ b * primitive σ₀ σ₁ (x b) - ρ a * primitive σ₀ σ₁ (x a) -
        correction σ₀ σ₁ ρ x a b := by
  have hprim := continuous_primitive h₀.continuous h₁.continuous
  have hder (s : ℝ) : HasDerivAt (fun s ↦ ρ s * primitive σ₀ σ₁ (x s))
      (deriv ρ s * primitive σ₀ σ₁ (x s) +
        ρ s * ((σ₁ (x s) - σ₀ (x s)) * deriv x s)) s :=
    (hρ.differentiable (by norm_num) s).hasDerivAt.mul
      ((hasDerivAt_primitive h₀.continuous h₁.continuous (x s)).comp s
        (hx.differentiable (by norm_num) s).hasDerivAt)
  have hf : Continuous (fun s ↦ deriv ρ s * primitive σ₀ σ₁ (x s)) :=
    (hρ.continuous_deriv le_rfl).mul (hprim.comp hx.continuous)
  have hg : Continuous (fun s ↦ ρ s * ((σ₁ (x s) - σ₀ (x s)) * deriv x s)) :=
    hρ.continuous.mul (((h₁.continuous.comp hx.continuous).sub
      (h₀.continuous.comp hx.continuous)).mul (hx.continuous_deriv le_rfl))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hder s)
    ((hf.add hg).intervalIntegrable a b)
  rw [intervalIntegral.integral_add (hf.intervalIntegrable a b) (hg.intervalIntegrable a b)] at hFTC
  have harea : collarArea σ₀ σ₁ ρ x a b =
      ∫ s in a..b, ρ s * ((σ₁ (x s) - σ₀ (x s)) * deriv x s) := by
    simp only [collarArea, collar_areaDensity h₀ h₁ hρ hx, intervalIntegral.integral_const,
      sub_zero, one_smul]
    apply intervalIntegral.integral_congr
    intro s _
    ring
  rw [harea, correction]
  linarith

/-- Compact confinement of the horizontal boundary coordinate provides one
primitive bound, independent of all strip derivatives. -/
theorem exists_primitive_bound {σ₀ σ₁ : ℝ → ℝ}
    (h₀ : Continuous σ₀) (h₁ : Continuous σ₁) (R : ℝ) :
    ∃ B > (0 : ℝ), ∀ q ∈ Icc (-R) R, |primitive σ₀ σ₁ q| ≤ B := by
  obtain ⟨A, hA⟩ := (isCompact_Icc : IsCompact (Icc (-R) R)).exists_bound_of_continuousOn
    (continuous_primitive h₀ h₁).continuousOn
  refine ⟨max A 0 + 1, by positivity, fun q hq ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using
    (hA q hq).trans ((le_max_left A 0).trans (le_add_of_nonneg_right zero_le_one))

/-- The explicit correction is bounded by the primitive bound times the cutoff's
actual total variation. It never involves the variation of the strip boundary. -/
theorem abs_correction_le {σ₀ σ₁ ρ x : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ)
    {a b B : ℝ} (hab : a ≤ b)
    (hbound : ∀ s ∈ Icc a b, |primitive σ₀ σ₁ (x s)| ≤ B) :
    |correction σ₀ σ₁ ρ x a b| ≤ B * (∫ s in a..b, |deriv ρ s|) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := (volume : Measure ℝ)) (f := fun s ↦
      deriv ρ s * primitive σ₀ σ₁ (x s)) hab
    (Filter.Eventually.of_forall fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      calc
        |deriv ρ s| * |primitive σ₀ σ₁ (x s)| ≤ |deriv ρ s| * B :=
          mul_le_mul_of_nonneg_left (hbound s ⟨hs.1.le, hs.2⟩) (abs_nonneg _)
        _ = B * |deriv ρ s| := mul_comm _ _)
    (((hρ.continuous_deriv le_rfl).abs.const_mul B).intervalIntegrable a b)
  simpa only [Real.norm_eq_abs, correction, intervalIntegral.integral_const_mul] using h

/-- A monotone cutoff taking values in `[0,1]` has variation at most one on
every finite interval. No length-dependent energy constant is introduced. -/
theorem integral_abs_deriv_le_one {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ)
    (hmono : Monotone ρ) (hrange : ∀ s, ρ s ∈ Icc (0 : ℝ) 1) (a b : ℝ) :
    (∫ s in a..b, |deriv ρ s|) ≤ 1 := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s (_ : s ∈ uIcc a b) ↦ (hρ.differentiable (by norm_num) s).hasDerivAt)
    ((hρ.continuous_deriv le_rfl).intervalIntegrable a b)
  have heq : (fun s ↦ |deriv ρ s|) = deriv ρ := by
    funext s
    exact abs_of_nonneg (hmono.deriv_nonneg)
  rw [heq, hFTC]
  linarith [(hrange b).2, (hrange a).1]

/-- The swept collar is uniformly bounded by endpoint values and cutoff
variation. No bound on the derivative of the strip boundary is present. -/
theorem abs_collarArea_le {σ₀ σ₁ ρ x : ℝ → ℝ}
    (h₀ : ContDiff ℝ 1 σ₀) (h₁ : ContDiff ℝ 1 σ₁)
    (hρ : ContDiff ℝ 1 ρ) (hx : ContDiff ℝ 1 x)
    {a b B T : ℝ} (hab : a ≤ b) (hB : 0 ≤ B)
    (hrange : ∀ s ∈ Icc a b, |ρ s| ≤ 1)
    (hbound : ∀ s ∈ Icc a b, |primitive σ₀ σ₁ (x s)| ≤ B)
    (hTV : (∫ s in a..b, |deriv ρ s|) ≤ T) :
    |collarArea σ₀ σ₁ ρ x a b| ≤ (2 + T) * B := by
  have hend (s : ℝ) (hs : s ∈ Icc a b) : |ρ s * primitive σ₀ σ₁ (x s)| ≤ B := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hrange s hs) (abs_nonneg _)).trans
      (by simpa using hbound s hs)
  have hc := (abs_correction_le hρ hab hbound).trans (mul_le_mul_of_nonneg_left hTV hB)
  rw [collarArea_eq h₀ h₁ hρ hx]
  calc
    |ρ b * primitive σ₀ σ₁ (x b) - ρ a * primitive σ₀ σ₁ (x a) -
        correction σ₀ σ₁ ρ x a b| ≤
        |ρ b * primitive σ₀ σ₁ (x b) - ρ a * primitive σ₀ σ₁ (x a)| +
          |correction σ₀ σ₁ ρ x a b| := abs_sub _ _
    _ ≤ |ρ b * primitive σ₀ σ₁ (x b)| + |ρ a * primitive σ₀ σ₁ (x a)| +
          |correction σ₀ σ₁ ρ x a b| := by
      linarith [abs_sub (ρ b * primitive σ₀ σ₁ (x b)) (ρ a * primitive σ₀ σ₁ (x a))]
    _ ≤ (2 + T) * B := by nlinarith [hend a ⟨le_rfl, hab⟩, hend b ⟨hab, le_rfl⟩]

/-- The forward-then-backward cutoff with arbitrary neck length. -/
def roundTrip (η : ℝ → ℝ) (T s : ℝ) : ℝ := η (s + T) - η (s - T)

theorem contDiff_roundTrip {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (T : ℝ) :
    ContDiff ℝ 1 (roundTrip η T) :=
  (hη.comp (contDiff_id.add contDiff_const)).sub
    (hη.comp (contDiff_id.sub contDiff_const))

theorem deriv_roundTrip {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (T s : ℝ) :
    deriv (roundTrip η T) s = deriv η (s + T) - deriv η (s - T) := by
  have hp := (hη.differentiable (by norm_num) (s + T)).hasDerivAt.comp s
    ((hasDerivAt_id s).add_const T)
  have hm := (hη.differentiable (by norm_num) (s - T)).hasDerivAt.comp s
    ((hasDerivAt_id s).sub_const T)
  have hfun : ((η ∘ fun q => id q + T) - η ∘ fun q => id q - T) = roundTrip η T := by
    funext q
    rfl
  have h := (hp.sub hm).deriv
  rw [hfun] at h
  simpa only [mul_one] using h

theorem roundTrip_mem_Icc {η : ℝ → ℝ} (hmono : Monotone η)
    (hrange : ∀ s, η s ∈ Icc (0 : ℝ) 1) {T : ℝ} (hT : 0 ≤ T) (s : ℝ) :
    roundTrip η T s ∈ Icc (0 : ℝ) 1 := by
  dsimp [roundTrip]
  constructor
  · exact sub_nonneg.mpr (hmono (by linarith))
  · linarith [(hrange (s + T)).2, (hrange (s - T)).1]

/-- The round trip has variation at most two, uniformly in the neck length.
Consequently gluing-length limits need no growing area allowance. -/
theorem integral_abs_deriv_roundTrip_le_two {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η)
    (hmono : Monotone η) (hrange : ∀ s, η s ∈ Icc (0 : ℝ) 1)
    (T : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ s in a..b, |deriv (roundTrip η T) s|) ≤ 2 := by
  have hplus : Continuous (fun s ↦ deriv η (s + T)) :=
    (hη.continuous_deriv le_rfl).comp (continuous_id.add continuous_const)
  have hminus : Continuous (fun s ↦ deriv η (s - T)) :=
    (hη.continuous_deriv le_rfl).comp (continuous_id.sub continuous_const)
  have hp : (∫ s in a..b, deriv η (s + T)) = η (b + T) - η (a + T) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ by
      simpa only [mul_one] using
        (hη.differentiable (by norm_num) (s + T)).hasDerivAt.comp s
          ((hasDerivAt_id s).add_const T)) (hplus.intervalIntegrable a b)
  have hm : (∫ s in a..b, deriv η (s - T)) = η (b - T) - η (a - T) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ by
      simpa only [mul_one] using
        (hη.differentiable (by norm_num) (s - T)).hasDerivAt.comp s
          ((hasDerivAt_id s).sub_const T)) (hminus.intervalIntegrable a b)
  have hpoint (s : ℝ) : |deriv (roundTrip η T) s| ≤
      deriv η (s + T) + deriv η (s - T) := by
    rw [deriv_roundTrip hη]
    simpa only [abs_of_nonneg (hmono.deriv_nonneg)] using
      abs_sub (deriv η (s + T)) (deriv η (s - T))
  have hle := intervalIntegral.integral_mono_on (μ := (volume : Measure ℝ)) hab
    (((contDiff_roundTrip hη T).continuous_deriv le_rfl).abs.intervalIntegrable a b)
    ((hplus.add hminus).intervalIntegrable a b) (fun s _ ↦ hpoint s)
  simp only [Pi.add_apply] at hle
  rw [intervalIntegral.integral_add (hplus.intervalIntegrable a b)
    (hminus.intervalIntegrable a b), hp, hm] at hle
  linarith [(hrange (b + T)).2, (hrange (a + T)).1,
    (hrange (b - T)).2, (hrange (a - T)).1]

/-- One finite collar allowance applies to all continuation neck lengths and
all actual boundary paths confined to the same horizontal window. -/
theorem exists_uniform_roundTrip_collar_bound {σ₀ σ₁ η : ℝ → ℝ}
    (h₀ : ContDiff ℝ 1 σ₀) (h₁ : ContDiff ℝ 1 σ₁) (hη : ContDiff ℝ 1 η)
    (hmono : Monotone η) (hrange : ∀ s, η s ∈ Icc (0 : ℝ) 1) (R : ℝ) :
    ∃ B > (0 : ℝ), ∀ T ≥ 0, ∀ {x : ℝ → ℝ}, ContDiff ℝ 1 x →
      ∀ {a b : ℝ}, a ≤ b → (∀ s ∈ Icc a b, x s ∈ Icc (-R) R) →
        |collarArea σ₀ σ₁ (roundTrip η T) x a b| ≤ B := by
  obtain ⟨B, hB, hbound⟩ := exists_primitive_bound h₀.continuous h₁.continuous R
  refine ⟨4 * B, by positivity, fun T hT x hx a b hab hwindow ↦ ?_⟩
  apply (abs_collarArea_le h₀ h₁ (contDiff_roundTrip hη T) hx hab hB.le
    (fun s _ ↦ ?_) (fun s hs ↦ hbound (x s) (hwindow s hs))
    (integral_abs_deriv_roundTrip_le_two hη hmono hrange T hab)).trans_eq
  · ring
  · have hs := roundTrip_mem_Icc hmono hrange hT s
    rw [abs_of_nonneg hs.1]
    exact hs.2

end JainFirst.Floer.PlanarGraphContinuation
