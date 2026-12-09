module

public import JainFirst.DiscGaugedRiemannRoch
public import TauCeti.LinearAlgebra.TotallyReal.Maslov.Map
public import TauCeti.Topology.Circle.Loop

/-!
# Maslov index and parity of a loop read from any base point of the circle

McDuff–Salamon, *J-holomorphic curves and symplectic topology*, Appendix C.3 (the Maslov index of a loop of totally real
subspaces, its homotopy invariance and normalization). A loop `Λ : TotallyRealLoop E` is read on the unit circle through
`circlePlanes Λ` (`circlePlanes Λ (e^{2πit}) = Λ t`). The glued loops of node `cap-degree` are described by explicit
planes on the circle, and a continuous frame of them exists only after cutting the circle at a point `c` other than `1`
(the output puncture). This module computes the Maslov index from such a cut:

* `maslovIndex_eq_of_circlePlanes_mul`: the loop `t ↦ circlePlanes Λ (c · e^{2πit})` (any base point `c`) has the Maslov
  index of `Λ` (the phase map of `Λ` on the circle is homotopic to its rotation by `c`);
* `sub_eq_maslovIndex_mul_pi_of_rotatedFrame`: if `circlePlanes Λ (c · e^{2πit}) = A t L₀` for a continuous family of
  complex-linear automorphisms `A t`, then every continuous angle `φ` of `det A t` changes by `π μ(Λ)`;
* `maslovIndex_even_iff_of_rotatedFrame`: if moreover `A 1 = A 0 ∘ P` with `P` preserving `L₀`, then `μ(Λ)` is even
  **if and only if** the real determinant of `P` on `L₀` is positive (the converse direction "negative return ⇒ odd"
  is new; the direct one is `Capping.maslovIndex_even_of_real_positive_return` for base point `1`);
* `complexOfCommute`, `conjComplexEquiv`: the complex-linear automorphism `A ∘ T ∘ A⁻¹` of `E` defined by a real frame `T`
  of a space with complex structure `J` and a complex-linear gauge `A` (`A ∘ J = i • A`), with continuity in `T`.
-/

public noncomputable section

open Complex Module TauCeti JainFirst.DiscSobolev
open scoped unitInterval

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Caps.Degree

section Rotation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The circle family recovers the loop at `e^{2πit}` (`unitToCircle` form of `circlePlanes_expLoop`). -/
theorem circlePlanes_unitToCircle (Λ : TotallyRealLoop E) (t : I) :
    circlePlanes Λ (unitToCircle t) = Λ t := by
  have h : Circle.expLoop t = unitToCircle t := by rw [Circle.expLoop_apply, unitToCircle_apply]
  rw [← h, circlePlanes_expLoop]

/-- Every plane of the circle family of a loop is maximal totally real. -/
theorem circlePlanes_isMaximalTotallyReal (Λ : TotallyRealLoop E) (w : Circle) :
    IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) (circlePlanes Λ w) := by
  obtain ⟨t, rfl⟩ := unitToCircle_surjective w
  rw [circlePlanes_unitToCircle]
  exact Λ.isMaximalTotallyReal t

/-- **Rotation invariance of the Maslov index.** A loop whose planes are those of `Λ` read from the base point `c` of the
circle, `Λ' t = circlePlanes Λ (c · e^{2πit})`, has the Maslov index of `Λ`. -/
theorem maslovIndex_eq_of_circlePlanes_mul (Λ Λ' : TotallyRealLoop E) (c : Circle)
    (h : ∀ t, Λ' t = circlePlanes Λ (c * unitToCircle t)) : Λ'.maslovIndex = Λ.maslovIndex := by
  have hL₀ := Λ.isMaximalTotallyReal 0
  let f : C(Circle, Circle) := Λ.maslovPhasePath.toCircle
  have hf (s : I) : (f (unitToCircle s) : ℂ) = hL₀.maslovPhase (Λ.isMaximalTotallyReal s) := by
    simp only [f, Path.toCircle_unitToCircle, TotallyRealLoop.maslovPhasePath_apply]
  let g : C(Circle, Circle) := f.comp ⟨fun w ↦ c * w, by fun_prop⟩
  let F : C(I × I, Circle) :=
    ⟨fun p ↦ f (Circle.exp (p.1 * Complex.arg c) * unitToCircle p.2), by fun_prop⟩
  have hdeg : Circle.degree Λ.maslovPhasePath = Circle.degree g.toBasedLoop :=
    Circle.degree_eq_of_homotopy _ _ F (fun t ↦ by simp [F, f])
      (fun t ↦ by
        rw [ContinuousMap.toBasedLoop_apply]
        change f (Circle.exp (((1 : I) : ℝ) * Complex.arg c) * unitToCircle t) = f (c * unitToCircle t)
        rw [Set.Icc.coe_one, one_mul, Circle.exp_arg])
      (fun s ↦ by simp [F, unitToCircle_zero, unitToCircle_one])
  have hμ' : Λ'.maslovIndex = Circle.degree g.toBasedLoop := by
    refine Λ'.maslovIndex_eq_degree hL₀ g.toBasedLoop fun t ↦ ?_
    obtain ⟨s, hs⟩ := unitToCircle_surjective (c * unitToCircle t)
    have hΛ' : Λ' t = Λ s := by rw [h t, ← hs, circlePlanes_unitToCircle]
    rw [ContinuousMap.toBasedLoop_apply]
    change (f (c * unitToCircle t) : ℂ) = _
    rw [← hs, hf s]
    exact hL₀.maslovPhase_congr _ _ hΛ'.symm
  rw [hμ', ← hdeg]
  exact (Λ.maslovIndex_eq_degree hL₀ Λ.maslovPhasePath Λ.maslovPhasePath_apply).symm

/-- The loop `t ↦ A t L₀` of a continuous complex frame whose planes are those of `Λ` read from the base point `c`. -/
def rotatedFrameLoop (Λ : TotallyRealLoop E) (c : Circle) {L₀ : Submodule ℝ E} (A : I → E ≃L[ℂ] E)
    (hA : Continuous fun t ↦ (A t : E →L[ℂ] E))
    (hplanes : ∀ t, circlePlanes Λ (c * unitToCircle t) =
      L₀.map (((A t).toLinearEquiv : E →ₗ[ℂ] E).restrictScalars ℝ)) : TotallyRealLoop E where
  toFun t := L₀.map (((A t).toLinearEquiv : E →ₗ[ℂ] E).restrictScalars ℝ)
  exists_frame := by
    refine ⟨L₀, ?_, A, hA, fun t ↦ rfl⟩
    exact (circlePlanes_isMaximalTotallyReal Λ (c * unitToCircle 0)).of_map_linearEquiv
      (A 0).toLinearEquiv (hplanes 0)
  toFun_zero_eq_toFun_one := by
    rw [← hplanes 0, ← hplanes 1, unitToCircle_zero, unitToCircle_one]

theorem rotatedFrameLoop_maslovIndex (Λ : TotallyRealLoop E) (c : Circle) {L₀ : Submodule ℝ E}
    (A : I → E ≃L[ℂ] E) (hA : Continuous fun t ↦ (A t : E →L[ℂ] E))
    (hplanes : ∀ t, circlePlanes Λ (c * unitToCircle t) =
      L₀.map (((A t).toLinearEquiv : E →ₗ[ℂ] E).restrictScalars ℝ)) :
    (rotatedFrameLoop Λ c A hA hplanes).maslovIndex = Λ.maslovIndex :=
  maslovIndex_eq_of_circlePlanes_mul Λ _ c fun t ↦ (hplanes t).symm

/-- **The Maslov index from a frame cut at any base point.** If `circlePlanes Λ (c · e^{2πit}) = A t L₀` for a continuous
family of complex-linear automorphisms and `φ` is a continuous angle of `det A t`, then `φ 1 - φ 0 = π μ(Λ)`. -/
theorem sub_eq_maslovIndex_mul_pi_of_rotatedFrame (Λ : TotallyRealLoop E) (c : Circle)
    {L₀ : Submodule ℝ E} (A : I → E ≃L[ℂ] E) (hA : Continuous fun t ↦ (A t : E →L[ℂ] E))
    (hplanes : ∀ t, circlePlanes Λ (c * unitToCircle t) =
      L₀.map (((A t).toLinearEquiv : E →ₗ[ℂ] E).restrictScalars ℝ))
    {φ : I → ℝ} (hφ : Continuous φ)
    (h : ∀ t, LinearMap.det ((A t).toLinearEquiv : E →ₗ[ℂ] E) =
      ‖LinearMap.det ((A t).toLinearEquiv : E →ₗ[ℂ] E)‖ * Complex.exp (φ t * Complex.I)) :
    φ 1 - φ 0 = Λ.maslovIndex * Real.pi := by
  rw [← rotatedFrameLoop_maslovIndex Λ c A hA hplanes]
  exact (rotatedFrameLoop Λ c A hA hplanes).sub_eq_maslovIndex_mul_pi
    (fun t ↦ (A t).toLinearEquiv) (fun t ↦ rfl) hφ h

/-- **Parity of the Maslov index from the return of a frame cut at any base point**, both directions: with
`circlePlanes Λ (c · e^{2πit}) = A t L₀` and `A 1 = A 0 ∘ P`, `P` complex-linear and preserving `L₀`, the Maslov index is
even if and only if `P` preserves the orientation of `L₀`. -/
theorem maslovIndex_even_iff_of_rotatedFrame (Λ : TotallyRealLoop E) (c : Circle)
    {L₀ : Submodule ℝ E} (A : I → E ≃L[ℂ] E) (hA : Continuous fun t ↦ (A t : E →L[ℂ] E))
    (hplanes : ∀ t, circlePlanes Λ (c * unitToCircle t) =
      L₀.map (((A t).toLinearEquiv : E →ₗ[ℂ] E).restrictScalars ℝ))
    (P : E →ₗ[ℂ] E) (hP : ∀ x ∈ L₀, P x ∈ L₀)
    (hret : ((A 1).toLinearEquiv : E →ₗ[ℂ] E) = ((A 0).toLinearEquiv : E →ₗ[ℂ] E) ∘ₗ P) :
    Even Λ.maslovIndex ↔ 0 < LinearMap.det ((P.restrictScalars ℝ).restrict hP) := by
  have hL₀ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀ :=
    (circlePlanes_isMaximalTotallyReal Λ (c * unitToCircle 0)).of_map_linearEquiv
      (A 0).toLinearEquiv (hplanes 0)
  set r : ℝ := LinearMap.det ((P.restrictScalars ℝ).restrict hP) with hrdef
  have hdetP : LinearMap.det P = (r : ℂ) := hL₀.det_eq_det_restrict P hP
  set d₀ : ℂ := LinearMap.det ((A 0).toLinearEquiv : E →ₗ[ℂ] E) with hd₀def
  set d₁ : ℂ := LinearMap.det ((A 1).toLinearEquiv : E →ₗ[ℂ] E) with hd₁def
  have hd₀ : d₀ ≠ 0 := (A 0).toLinearEquiv.isUnit_det'.ne_zero
  have hd₁ : d₁ ≠ 0 := (A 1).toLinearEquiv.isUnit_det'.ne_zero
  have hd₁eq : d₁ = d₀ * r := by rw [hd₁def, hret, LinearMap.det_comp, hdetP]
  have hr : r ≠ 0 := by
    intro h0
    rw [h0, Complex.ofReal_zero, mul_zero] at hd₁eq
    exact hd₁ hd₁eq
  -- a continuous angle of the determinant
  let δ : Path (A 0).normalizedDet (A 1).normalizedDet :=
    { toFun := fun t ↦ (A t).normalizedDet
      continuous_toFun := hA.normalizedDet
      source' := rfl
      target' := rfl }
  obtain ⟨θ, hθ⟩ := Circle.exists_lift δ
  have hθdet (t : I) : LinearMap.det ((A t).toLinearEquiv : E →ₗ[ℂ] E) =
      ‖LinearMap.det ((A t).toLinearEquiv : E →ₗ[ℂ] E)‖ * Complex.exp (θ t * Complex.I) := by
    rw [← Circle.coe_exp, hθ t]
    exact (A t).det_eq_norm_mul_normalizedDet
  have hsub := sub_eq_maslovIndex_mul_pi_of_rotatedFrame Λ c A hA hplanes θ.continuous hθdet
  -- the angle changes by the sign of `r`
  have h0 := hθdet 0
  have h1 := hθdet 1
  rw [← hd₀def] at h0
  rw [← hd₁def, hd₁eq, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
  have hn₀ : (‖d₀‖ : ℂ) ≠ 0 := by simpa using hd₀
  have hrabs : ((|r| : ℝ) : ℂ) ≠ 0 := by simpa using hr
  have e0 : Complex.exp (θ 0 * Complex.I) = d₀ / (‖d₀‖ : ℂ) := by
    rw [eq_div_iff hn₀, mul_comm]
    exact h0.symm
  have e1 : Complex.exp (θ 1 * Complex.I) = d₀ * r / ((‖d₀‖ : ℂ) * ((|r| : ℝ) : ℂ)) := by
    rw [eq_div_iff (mul_ne_zero hn₀ hrabs), mul_comm, h1]
    push_cast
    ring
  have hkey : Complex.exp (((Λ.maslovIndex : ℝ) * Real.pi : ℝ) * Complex.I) = ((r / |r| : ℝ) : ℂ) := by
    rw [← hsub, Complex.ofReal_sub, sub_mul, Complex.exp_sub, e1, e0]
    push_cast
    field_simp
  have hpow : Complex.exp (((Λ.maslovIndex : ℝ) * Real.pi : ℝ) * Complex.I) =
      (-1 : ℂ) ^ Λ.maslovIndex := by
    rw [← Complex.exp_pi_mul_I, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [hpow] at hkey
  rcases Int.even_or_odd Λ.maslovIndex with he | ho
  · rw [he.neg_one_zpow] at hkey
    refine iff_of_true he ?_
    have h1' : r / |r| = 1 := by exact_mod_cast hkey.symm
    rcases lt_or_gt_of_ne hr with hneg | hpos
    · rw [abs_of_neg hneg, div_neg, div_self hr] at h1'
      norm_num at h1'
    · exact hpos
  · rw [ho.neg_one_zpow] at hkey
    refine iff_of_false (Int.not_even_iff_odd.2 ho) ?_
    have h1' : r / |r| = -1 := by exact_mod_cast hkey.symm
    rcases lt_or_gt_of_ne hr with hneg | hpos
    · exact not_lt.2 hneg.le
    · rw [abs_of_pos hpos, div_self hr] at h1'
      norm_num at h1'

end Rotation

section ComplexFrames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem smul_eq_re_smul_add_im_smul (c : ℂ) (x : E) : c • x = c.re • x + c.im • (Complex.I • x) := by
  conv_lhs => rw [← Complex.re_add_im c]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

/-- A real-linear map commuting with `i •` is complex-linear. -/
@[expose] def complexOfCommute (T : E →ₗ[ℝ] E) (hT : ∀ x, T (Complex.I • x) = Complex.I • T x) :
    E →ₗ[ℂ] E where
  toFun := T
  map_add' := T.map_add
  map_smul' c x := by
    rw [smul_eq_re_smul_add_im_smul, map_add, map_smul, map_smul, hT, RingHom.id_apply,
      smul_eq_re_smul_add_im_smul c (T x)]

theorem complexOfCommute_apply (T : E →ₗ[ℝ] E) (hT : ∀ x, T (Complex.I • x) = Complex.I • T x) (x : E) :
    complexOfCommute T hT x = T x := rfl

theorem restrictScalars_complexOfCommute (T : E →ₗ[ℝ] E)
    (hT : ∀ x, T (Complex.I • x) = Complex.I • T x) :
    (complexOfCommute T hT).restrictScalars ℝ = T := rfl

variable [FiniteDimensional ℂ E]

/-- The complex-linear automorphism defined by an injective real-linear map commuting with `i •`. -/
@[expose] def complexEquivOfCommute (T : E →ₗ[ℝ] E) (hT : ∀ x, T (Complex.I • x) = Complex.I • T x)
    (hinj : Function.Injective T) : E ≃L[ℂ] E :=
  (LinearEquiv.ofInjectiveEndo (complexOfCommute T hT) hinj).toContinuousLinearEquiv

theorem complexEquivOfCommute_apply (T : E →ₗ[ℝ] E) (hT : ∀ x, T (Complex.I • x) = Complex.I • T x)
    (hinj : Function.Injective T) (x : E) : complexEquivOfCommute T hT hinj x = T x := rfl

theorem complexEquivOfCommute_toLinearMap (T : E →ₗ[ℝ] E)
    (hT : ∀ x, T (Complex.I • x) = Complex.I • T x) (hinj : Function.Injective T) :
    ((complexEquivOfCommute T hT hinj).toLinearEquiv : E →ₗ[ℂ] E) = complexOfCommute T hT := rfl

/-- Continuity of `complexEquivOfCommute` in the real map. -/
theorem continuous_complexEquivOfCommute {X : Type*} [TopologicalSpace X] (T : X → E →L[ℝ] E)
    (hTc : Continuous T) (hT : ∀ p x, T p (Complex.I • x) = Complex.I • T p x)
    (hinj : ∀ p, Function.Injective (T p)) :
    Continuous fun p ↦ (complexEquivOfCommute (T p : E →ₗ[ℝ] E) (hT p) (hinj p) : E →L[ℂ] E) := by
  rw [← (ContinuousLinearMap.restrictScalarsIsometry ℂ E E ℝ ℝ).isometry.comp_continuous_iff]
  convert hTc using 1
  funext p
  ext x
  rfl

end ComplexFrames

end JainFirst.Unconditional.Polygon.Caps.Degree
