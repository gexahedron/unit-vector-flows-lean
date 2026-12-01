module

public import JainFirst.Native.CompactnessEnergy
public import JainFirst.Floer.PolygonDataTransport
import all JainFirst.Native.CompactnessEnergy

/-!
# Curvature calculus for neck terms and seed terms

Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, §8g: the curvature of a perturbation
one-form `K` is `R = (∂_s K(∂_t) − ∂_t K(∂_s) + {K(∂_s), K(∂_t)}) ds∧dt` (McDuff–Salamon,
*J-holomorphic Curves and Symplectic Topology*, §8.1). This file computes the two parts of the
literal curvature `NativeCompactness.curvature` for one-forms that are sums of

* **neck terms** `β · H(τ, ·) dτ` (a cutoff times a strip datum in a transverse time `τ`): the
  exterior derivative is `H(τ, ·) dβ ∧ dτ` (`neckTerm_hasFDerivAt`), since `dτ ∧ dτ = 0` and `d²τ = 0`;
* **seed terms** `φ · ζ^*η` (a cutoff times the pullback of a covector field under a coordinate
  `ζ`): the exterior derivative is `dφ ∧ ζ^*η + φ ζ^*(dη)` (`seedTerm_hasFDerivAt`, as a bound).

The Poisson part is bilinear on differentiable Hamiltonians (`abs_poissonBracket_neck_add_sum_le`),
and vanishes on a single neck term (`poissonBracket_neck_self`).
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open JainFirst.Floer

/-- The value `dK(∂_s, ∂_t)` read from the derivative `T` of a covector field
`K : ℂ → (ℂ →L[ℝ] ℝ)`. -/
def alt (T : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) : ℝ := T 1 Complex.I - T Complex.I 1

theorem alt_add (S T : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) : alt (S + T) = alt S + alt T := by
  simp only [alt, add_apply]
  ring

theorem alt_zero : alt 0 = 0 := by simp [alt]

theorem alt_sum {ι : Type*} (s : Finset ι) (T : ι → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :
    alt (∑ i ∈ s, T i) = ∑ i ∈ s, alt (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [alt_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, alt_add, ih]

theorem abs_alt_le (T : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) : |alt T| ≤ 2 * ‖T‖ := by
  have h (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : |T u v| ≤ ‖T‖ := by
    rw [← Real.norm_eq_abs]
    calc ‖T u v‖ ≤ ‖T u‖ * ‖v‖ := (T u).le_opNorm v
      _ ≤ ‖T‖ * ‖u‖ * ‖v‖ := by gcongr; exact T.le_opNorm u
      _ = ‖T‖ := by rw [hu, hv, mul_one, mul_one]
  have h1 := h 1 Complex.I (by simp) (by simp)
  have h2 := h Complex.I 1 (by simp) (by simp)
  unfold alt
  calc |T 1 Complex.I - T Complex.I 1| ≤ |T 1 Complex.I| + |T Complex.I 1| := abs_sub _ _
    _ ≤ 2 * ‖T‖ := by linarith

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}

/-- **The two parts of the curvature.** If near `z` the one-form of a polygon datum is `K`, and
`w ↦ K w p` has derivative `T` at `z`, then the curvature at `(z, p)` is `alt T` (the exterior
derivative) minus the Poisson bracket of `K(∂_s)` and `K(∂_t)`. -/
theorem curvature_eq_alt_sub_poissonBracket {n : ℕ} {d : PolygonDomain n}
    (P : PolygonData d form) {K : ℂ → M → ℂ →L[ℝ] ℝ} {z : ℂ}
    (hK : ∀ᶠ w in 𝓝 z, ∀ x, P.hamiltonianForm w x = K w x) {p : M}
    {T : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (hT : HasFDerivAt (fun w ↦ K w p) T z) :
    NativeCompactness.curvature P z p =
      alt T - form.poissonBracket (fun x ↦ K z x 1) (fun x ↦ K z x Complex.I) p := by
  have hre (w : ℂ) (x : M) : P.hamiltonianReal w x = P.hamiltonianForm w x 1 := by
    rw [PolygonData.hamiltonianForm_apply]; simp
  have him (w : ℂ) (x : M) : P.hamiltonianImag w x = P.hamiltonianForm w x Complex.I := by
    rw [PolygonData.hamiltonianForm_apply]; simp
  have hR : (fun w ↦ P.hamiltonianReal w p) =ᶠ[𝓝 z] fun w ↦ K w p 1 :=
    hK.mono fun w hw ↦ by
      change P.hamiltonianReal w p = K w p 1
      rw [hre, hw p]
  have hI : (fun w ↦ P.hamiltonianImag w p) =ᶠ[𝓝 z] fun w ↦ K w p Complex.I :=
    hK.mono fun w hw ↦ by
      change P.hamiltonianImag w p = K w p Complex.I
      rw [him, hw p]
  have hR0 : P.hamiltonianReal z = fun x ↦ K z x 1 :=
    funext fun x ↦ by rw [hre, hK.self_of_nhds x]
  have hI0 : P.hamiltonianImag z = fun x ↦ K z x Complex.I :=
    funext fun x ↦ by rw [him, hK.self_of_nhds x]
  have hd (v : ℂ) : HasFDerivAt (fun w ↦ K w p v) ((K z p).comp (0 : ℂ →L[ℝ] ℂ) + T.flip v) z :=
    hT.clm_apply (hasFDerivAt_const v z)
  change fderiv ℝ (fun w ↦ P.hamiltonianImag w p) z 1 -
      fderiv ℝ (fun w ↦ P.hamiltonianReal w p) z Complex.I -
      form.eval₂ p (form.hamiltonianVectorField (P.hamiltonianReal z) p)
        (form.hamiltonianVectorField (P.hamiltonianImag z) p) = _
  rw [hR.fderiv_eq, hI.fderiv_eq, (hd _).fderiv, (hd _).fderiv, hR0, hI0,
    ← SmoothTwoForm.poissonBracket_def]
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply, alt]

/-- **Neck terms.** The derivative of `β · H(τ, ·) dτ` at a point where `τ` is `C²`: its
alternating part is `H(τ z) (dβ ∧ dτ)(∂_s, ∂_t)`; the terms `dH ∧ dτ` and `d²τ` drop out. -/
theorem neckTerm_hasFDerivAt {β τ : ℂ → ℝ} {h : ℝ → ℝ} {z : ℂ} {β' : ℂ →L[ℝ] ℝ}
    (hβ : HasFDerivAt β β' z) (hτ : ContDiffAt ℝ 2 τ z) (hh : DifferentiableAt ℝ h (τ z)) :
    ∃ T, HasFDerivAt (fun w ↦ β w • (h (τ w) • fderiv ℝ τ w)) T z ∧
      alt T = h (τ z) * (β' 1 * fderiv ℝ τ z Complex.I - β' Complex.I * fderiv ℝ τ z 1) := by
  have hτ1 : DifferentiableAt ℝ τ z := hτ.differentiableAt (by norm_num)
  have hτ2 : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) z) z :=
    ((hτ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hhτ : HasFDerivAt (fun w ↦ h (τ w)) (deriv h (τ z) • fderiv ℝ τ z) z :=
    hh.hasDerivAt.comp_hasFDerivAt z hτ1.hasFDerivAt
  refine ⟨_, hβ.smul (hhτ.smul hτ2), ?_⟩
  have hsymm := (hτ.isSymmSndFDerivAt (by simp)) (1 : ℂ) Complex.I
  have hv : ((fun w ↦ h (τ w)) • fderiv ℝ τ) z = h (τ z) • fderiv ℝ τ z := rfl
  simp only [alt, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, hv]
  rw [hsymm]
  ring

/-- **Seed terms.** The derivative of `φ · ζ^*η = φ(w) · η(ζ w) ∘ dζ_w` at a point where `ζ` is
`C²` and `η` is differentiable at `ζ z`: its alternating part is bounded by
`2‖dφ‖ ‖η‖ ‖dζ‖ + 2 |φ| ‖dη‖ ‖dζ‖²` (the second derivative of `ζ` drops out). -/
theorem seedTerm_hasFDerivAt {φ : ℂ → ℝ} {ζ : ℂ → ℂ} {η : ℂ → ℂ →L[ℝ] ℝ} {z : ℂ}
    {φ' : ℂ →L[ℝ] ℝ} (hφ : HasFDerivAt φ φ' z) (hζ : ContDiffAt ℝ 2 ζ z)
    (hη : DifferentiableAt ℝ η (ζ z)) :
    ∃ T, HasFDerivAt (fun w ↦ φ w • (η (ζ w)).comp (fderiv ℝ ζ w)) T z ∧
      |alt T| ≤ 2 * ‖φ'‖ * ‖η (ζ z)‖ * ‖fderiv ℝ ζ z‖ +
        2 * |φ z| * ‖fderiv ℝ η (ζ z)‖ * ‖fderiv ℝ ζ z‖ ^ 2 := by
  have hζ1 : DifferentiableAt ℝ ζ z := hζ.differentiableAt (by norm_num)
  have hζ2 : HasFDerivAt (fderiv ℝ ζ) (fderiv ℝ (fderiv ℝ ζ) z) z :=
    ((hζ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hc : HasFDerivAt (fun w ↦ η (ζ w)) ((fderiv ℝ η (ζ z)).comp (fderiv ℝ ζ z)) z :=
    hη.hasFDerivAt.comp z hζ1.hasFDerivAt
  have hQ := hc.clm_comp hζ2
  refine ⟨_, hφ.smul hQ, ?_⟩
  have hsymm := (hζ.isSymmSndFDerivAt (by simp)) (1 : ℂ) Complex.I
  set A := fderiv ℝ ζ z
  set D := fderiv ℝ η (ζ z)
  have hQalt : alt ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ (η (ζ z))).comp
      (fderiv ℝ (fderiv ℝ ζ) z) +
      ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ).flip A).comp (D.comp A)) =
      D (A 1) (A Complex.I) - D (A Complex.I) (A 1) := by
    simp only [alt, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
    rw [hsymm]
    ring
  have hD (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : |D (A u) (A v)| ≤ ‖D‖ * ‖A‖ ^ 2 := by
    rw [← Real.norm_eq_abs]
    calc ‖D (A u) (A v)‖ ≤ ‖D (A u)‖ * ‖A v‖ := (D (A u)).le_opNorm _
      _ ≤ (‖D‖ * ‖A u‖) * ‖A v‖ := by gcongr; exact D.le_opNorm _
      _ ≤ (‖D‖ * (‖A‖ * ‖u‖)) * (‖A‖ * ‖v‖) := by
          gcongr
          · exact A.le_opNorm _
          · exact A.le_opNorm _
      _ = ‖D‖ * ‖A‖ ^ 2 := by rw [hu, hv]; ring
  have hQ1 (u : ℂ) (hu : ‖u‖ = 1) : |(η (ζ z)).comp A u| ≤ ‖η (ζ z)‖ * ‖A‖ := by
    rw [← Real.norm_eq_abs]
    calc ‖(η (ζ z)).comp A u‖ ≤ ‖(η (ζ z)).comp A‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖η (ζ z)‖ * ‖A‖ := by rw [hu, mul_one]; exact ContinuousLinearMap.opNorm_comp_le _ _
  have hφ1 (u : ℂ) (hu : ‖u‖ = 1) : |φ' u| ≤ ‖φ'‖ := by
    rw [← Real.norm_eq_abs]
    simpa [hu] using φ'.le_opNorm u
  have e1 : ‖(1 : ℂ)‖ = 1 := by simp
  have eI : ‖Complex.I‖ = 1 := by simp
  have halt : alt (φ z • ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ (η (ζ z))).comp
      (fderiv ℝ (fderiv ℝ ζ) z) +
      ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ).flip A).comp (D.comp A)) +
      φ'.smulRight ((η (ζ z)).comp A)) =
      φ z * (D (A 1) (A Complex.I) - D (A Complex.I) (A 1)) +
        (φ' 1 * (η (ζ z)).comp A Complex.I - φ' Complex.I * (η (ζ z)).comp A 1) := by
    rw [alt_add, ← hQalt]
    simp only [alt, smul_apply, ContinuousLinearMap.smulRight_apply,
      smul_eq_mul]
    ring
  rw [halt]
  have a1 := hD 1 Complex.I e1 eI
  have a2 := hD Complex.I 1 eI e1
  have b1 := hQ1 Complex.I eI
  have b2 := hQ1 1 e1
  have c1 := hφ1 1 e1
  have c2 := hφ1 Complex.I eI
  have hφa : 0 ≤ |φ z| := abs_nonneg _
  calc |φ z * (D (A 1) (A Complex.I) - D (A Complex.I) (A 1)) +
        (φ' 1 * (η (ζ z)).comp A Complex.I - φ' Complex.I * (η (ζ z)).comp A 1)|
      ≤ |φ z| * (|D (A 1) (A Complex.I)| + |D (A Complex.I) (A 1)|) +
        (|φ' 1| * |(η (ζ z)).comp A Complex.I| + |φ' Complex.I| * |(η (ζ z)).comp A 1|) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; gcongr; exact abs_sub _ _
        · refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul]
    _ ≤ |φ z| * (‖D‖ * ‖A‖ ^ 2 + ‖D‖ * ‖A‖ ^ 2) +
        (‖φ'‖ * (‖η (ζ z)‖ * ‖A‖) + ‖φ'‖ * (‖η (ζ z)‖ * ‖A‖)) := by
        gcongr
    _ = _ := by ring

/-! ### Poisson part -/


/-- A single neck term has no Poisson part: `{a H, a' H} = 0`. -/
theorem poissonBracket_neck_self (h : M → ℝ) (a a' : ℝ) (x : M) :
    form.poissonBracket (fun y ↦ a * h y) (fun y ↦ a' * h y) x = 0 := by
  have e (c : ℝ) : (fun y ↦ c * h y) = c • h := rfl
  rw [e, e, SmoothTwoForm.poissonBracket_const_smul_left,
    SmoothTwoForm.poissonBracket_const_smul_right, SmoothTwoForm.poissonBracket_self,
    smul_zero, smul_zero]


/-- **Bilinear expansion of the Poisson part.** For `f = a H + Σ_j g_j` and `f' = a' H + Σ_k g'_k`
with differentiable summands, the `H`–`H` term drops out and the rest is bounded termwise. -/
theorem abs_poissonBracket_neck_add_sum_le {ι : Type*} (s : Finset ι) {h : M → ℝ}
    {g g' : ι → M → ℝ} (a a' : ℝ) {x : M} (hh : MDifferentiableAt I 𝓘(ℝ) h x)
    (hg : ∀ j ∈ s, MDifferentiableAt I 𝓘(ℝ) (g j) x)
    (hg' : ∀ j ∈ s, MDifferentiableAt I 𝓘(ℝ) (g' j) x) :
    |form.poissonBracket (fun y ↦ a * h y + ∑ j ∈ s, g j y)
        (fun y ↦ a' * h y + ∑ k ∈ s, g' k y) x| ≤
      |a| * ∑ k ∈ s, |form.poissonBracket h (g' k) x| +
        |a'| * ∑ j ∈ s, |form.poissonBracket (g j) h x| +
          ∑ j ∈ s, ∑ k ∈ s, |form.poissonBracket (g j) (g' k) x| := by
  have hah (c : ℝ) : MDifferentiableAt I 𝓘(ℝ) (c • h) x := hh.const_smul c
  have hs : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ∑ j ∈ s, g j y) x := by
    have := MDifferentiableAt.sum (fun j hj ↦ hg j hj)
    rwa [Finset.sum_fn] at this
  have hs' : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ∑ k ∈ s, g' k y) x := by
    have := MDifferentiableAt.sum (fun j hj ↦ hg' j hj)
    rwa [Finset.sum_fn] at this
  have e1 : (fun y ↦ a * h y + ∑ j ∈ s, g j y) = a • h + fun y ↦ ∑ j ∈ s, g j y := rfl
  have e2 : (fun y ↦ a' * h y + ∑ k ∈ s, g' k y) = a' • h + fun y ↦ ∑ k ∈ s, g' k y := rfl
  rw [e1, e2, SmoothTwoForm.poissonBracket_add_left (hah a) hs,
    SmoothTwoForm.poissonBracket_add_right (hah a') hs',
    SmoothTwoForm.poissonBracket_add_right (hah a') hs',
    SmoothTwoForm.poissonBracket_const_smul_left, SmoothTwoForm.poissonBracket_const_smul_right,
    SmoothTwoForm.poissonBracket_self, smul_zero, smul_zero, zero_add,
    SmoothTwoForm.poissonBracket_const_smul_left,
    SmoothTwoForm.poissonBracket_fun_sum_right hg',
    SmoothTwoForm.poissonBracket_const_smul_right,
    SmoothTwoForm.poissonBracket_fun_sum_left hg,
    SmoothTwoForm.poissonBracket_fun_sum_left hg]
  simp_rw [SmoothTwoForm.poissonBracket_fun_sum_right hg', smul_eq_mul]
  refine (abs_add_le _ _).trans ((add_le_add le_rfl (abs_add_le _ _)).trans ?_)
  have h1 : |a * ∑ k ∈ s, form.poissonBracket h (g' k) x| ≤
      |a| * ∑ k ∈ s, |form.poissonBracket h (g' k) x| := by
    rw [abs_mul]; gcongr; exact Finset.abs_sum_le_sum_abs _ _
  have h2 : |a' * ∑ j ∈ s, form.poissonBracket (g j) h x| ≤
      |a'| * ∑ j ∈ s, |form.poissonBracket (g j) h x| := by
    rw [abs_mul]; gcongr; exact Finset.abs_sum_le_sum_abs _ _
  have h3 : |∑ j ∈ s, ∑ k ∈ s, form.poissonBracket (g j) (g' k) x| ≤
      ∑ j ∈ s, ∑ k ∈ s, |form.poissonBracket (g j) (g' k) x| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _)
  linarith

end JainFirst.Unconditional.Extraction.EnergyArea
