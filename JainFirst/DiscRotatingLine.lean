module

public import JainFirst.DiscSobolev
public import TauCeti.Analysis.Complex.UnitDisc.RotatingLineBoundary
public import TauCeti.LinearAlgebra.TotallyReal.Maslov.Index
import TauCeti.Analysis.Complex.Wirtinger.Weyl
import TauCeti.LinearAlgebra.TotallyReal.Complex

/-!
# The rotating-line boundary problem on the disc

For the rotating real line of index `k`, the trace equation is `u(z) = z ^ k * conj (u(z))`.
The weak kernel has this pointwise boundary condition and is holomorphic by Weyl's lemma.
The Fourier calculation of Tau Ceti then identifies its elements with conjugate-reciprocal
polynomials, and those polynomials give actual vectors in the weak Sobolev kernel.
-/

public noncomputable section

open Complex MeasureTheory Metric Module Set TauCeti
open scoped ComplexConjugate ENNReal NNReal Real unitInterval

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false

/-- The real line obtained by rotating `ℝ ⊂ ℂ` through half the argument of `w ^ k`. -/
def rotatingLine (k : ℤ) (w : Circle) : Submodule ℝ ℂ where
  carrier := {z | z = (w : ℂ) ^ k * conj z}
  add_mem' := by
    intro u v hu hv
    change u + v = (w : ℂ) ^ k * conj (u + v)
    rw [map_add, mul_add, ← hu, ← hv]
  zero_mem' := by simp
  smul_mem' := by
    intro r u hu
    change r • u = (w : ℂ) ^ k * conj (r • u)
    rw [Complex.real_smul, map_mul, conj_ofReal, mul_left_comm, ← hu]

/-- The rotating-line boundary condition is the twisted reality equation. -/
@[simp]
theorem mem_rotatingLine {k : ℤ} {w : Circle} {z : ℂ} :
    z ∈ rotatingLine k w ↔ z = (w : ℂ) ^ k * conj z := Iff.rfl

/-- The `k` half-turns of the real line, parametrized counterclockwise. -/
def rotatingLoop (k : ℤ) : TotallyRealLoop ℂ :=
  TotallyRealLoop.rotationZPow isMaximalTotallyReal_span_one k

/-- The half-turn convention gives Maslov index `k`. -/
@[simp]
theorem maslovIndex_rotatingLoop (k : ℤ) : (rotatingLoop k).maslovIndex = k :=
  by simp [rotatingLoop]

/-- The rotating boundary line on the circle is the line of the corresponding Maslov loop. -/
theorem rotatingLine_expLoop (k : ℤ) (t : I) :
    rotatingLine k (Circle.expLoop t) = rotatingLoop k t := by
  let a := Complex.exp ((π * k * t : ℝ) * Complex.I)
  have ha : (Circle.expLoop t : ℂ) ^ k = a ^ 2 := by
    rw [Circle.expLoop_apply, Circle.coe_exp, ← Complex.exp_int_mul]
    change Complex.exp _ = Complex.exp _ ^ (2 : ℕ)
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hna : ‖a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have ha' : a * conj a = 1 := by simp [Complex.mul_conj, normSq_eq_norm_sq, hna]
  rw [rotatingLoop, TotallyRealLoop.rotationZPow_apply, Submodule.map_span, image_singleton]
  simp only [LinearMap.restrictScalars_apply, LinearMap.lsmul_apply, smul_eq_mul, mul_one]
  ext z
  rw [mem_rotatingLine, ha, Submodule.mem_span_singleton]
  change (z = a ^ 2 * conj z) ↔ ∃ r : ℝ, r • a = z
  constructor
  · intro h
    have he : conj (z * conj a) = z * conj a := by
      calc
        conj (z * conj a) = a * conj z := by simp [mul_comm]
        _ = (a * conj z) * (a * conj a) := by rw [ha', mul_one]
        _ = (a ^ 2 * conj z) * conj a := by ring
        _ = z * conj a := by rw [← h]
    refine ⟨(z * conj a).re, ?_⟩
    rw [Complex.real_smul, Complex.conj_eq_iff_re.1 he]
    rw [mul_assoc, mul_comm (conj a) a, ha', mul_one]
  · rintro ⟨r, rfl⟩
    rw [Complex.real_smul, map_mul, conj_ofReal]
    calc
      (r : ℂ) * a = (r : ℂ) * a * (a * conj a) := by rw [ha', mul_one]
      _ = a ^ 2 * ((r : ℂ) * conj a) := by ring

/-- At loop parameter `t`, the rotating line is the real span rotated by `π * k * t`. -/
theorem rotatingLine_expLoop_eq_map (k : ℤ) (t : I) :
    rotatingLine k (Circle.expLoop t) = (Submodule.span ℝ {(1 : ℂ)}).map
      ((LinearMap.lsmul ℂ ℂ (Complex.exp ((π * k * t : ℝ) * Complex.I))).restrictScalars ℝ) :=
  (rotatingLine_expLoop k t).trans
    (TotallyRealLoop.rotationZPow_apply isMaximalTotallyReal_span_one k t)

private theorem expLoop_surjective : Function.Surjective Circle.expLoop := by
  intro z
  have he := Circle.periodic_exp.image_Icc Real.two_pi_pos 0
  rw [zero_add, Circle.exp_surjective.range_eq] at he
  obtain ⟨θ, hθ, rfl⟩ := he.ge (mem_univ z)
  refine ⟨⟨θ / (2 * π), div_nonneg hθ.1 Real.two_pi_pos.le,
    (div_le_one Real.two_pi_pos).2 hθ.2⟩, ?_⟩
  rw [Circle.expLoop_apply]
  congr 1
  exact mul_div_cancel₀ θ Real.two_pi_pos.ne'

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (k : ℤ)

/-- Disc Sobolev functions with the rotating-line boundary condition. -/
abbrev RotatingW1p := boundarySubmodule hq id (rotatingLine k)

/-- The circle and parametrized-loop definitions of the rotating Sobolev domain agree. -/
theorem rotatingDomain_eq_loopDomain :
    RotatingW1p hq k = boundarySubmodule hq Circle.expLoop (rotatingLoop k) := by
  ext u
  simp only [mem_boundarySubmodule, id_eq, ← rotatingLine_expLoop]
  exact ⟨fun h t ↦ h (Circle.expLoop t), fun h z ↦ by
    obtain ⟨t, rfl⟩ := expLoop_surjective z
    exact h t⟩

/-- The bounded real Cauchy–Riemann operator with rotating-line boundary condition. -/
@[expose]
def rotatingDbarL : RotatingW1p hq k →L[ℝ] DiscLp ℂ q :=
  boundaryDbarL hq id (rotatingLine k)

private theorem mem_kernel_of_representative
    (u : LinearMap.ker (rotatingDbarL hq k).toLinearMap) :
    ((representativeL hq u.1.1 : C(closedBall (0 : ℂ) 1, ℂ)) : _ → ℂ) ∈
      unitDiscCauchyRiemannKernel k := by
  obtain ⟨g, hg, hga, hgr⟩ := exists_continuousOn_representative hq u.1.1
  have hzero : dbarL u.1.1 = 0 := LinearMap.mem_ker.1 u.2
  have hw := (hasWeakConjWirtingerDerivOn u.1.1).congr_ae hga
  have hw0 : HasWeakConjWirtingerDerivOn volume disc g 0 :=
    hw.congr_ae_deriv (by rw [hzero]; exact Lp.coeFn_zero _ _ _)
  have hg' : DifferentiableOn ℂ g (ball 0 1) :=
    hw0.differentiableOn (hg.mono ball_subset_closedBall)
  refine mem_unitDiscCauchyRiemannKernel_iff.2
    ⟨g, ⟨hg', by rwa [closure_ball 0 one_ne_zero]⟩, fun w hw ↦ ?_, funext fun z ↦ ?_⟩
  · let z : Circle := ⟨w, hw⟩
    have ht := (mem_boundarySubmodule hq id (rotatingLine k)).1 u.1.2 z
    rw [hgr] at ht
    exact mem_rotatingLine.1 ht
  · exact (hgr z).symm

private def kernelRepresentativeL : LinearMap.ker (rotatingDbarL hq k).toLinearMap →ₗ[ℝ]
    unitDiscCauchyRiemannKernel k :=
  ((ContinuousMap.coeFnLinearMap ℝ).comp
    ((representativeL hq).toLinearMap.comp ((RotatingW1p hq k).subtype.comp
      (LinearMap.ker (rotatingDbarL hq k).toLinearMap).subtype))).codRestrict
      _ (mem_kernel_of_representative hq k)

private theorem kernelRepresentativeL_injective :
    Function.Injective (kernelRepresentativeL hq k) := by
  intro u v huv
  apply Subtype.ext
  apply Subtype.ext
  apply valueL_injective
  apply Lp.ext
  filter_upwards [representativeL_ae hq u.1.1, representativeL_ae hq v.1.1,
    ae_restrict_mem disc.isOpen.measurableSet] with z hu hv hz
  exact (hu hz).symm.trans ((congrFun (congrArg Subtype.val huv) _).trans (hv hz))

set_option backward.isDefEq.respectTransparency true in
private theorem exists_polynomial_sobolev (P : Polynomial ℂ) :
    ∃ v : DiscW1p ℂ q, valueL v =ᵐ[discMeasure] fun z ↦ P.eval z := by
  have hac : ContDiff ℝ 1 (fun z : ℂ ↦ P.eval z) :=
    (P.differentiable.contDiff).restrict_scalars ℝ
  exact (exists_of_contDiff (E := ℂ) (p := (q : ℝ≥0∞)) (f := fun z ↦ P.eval z) hac).imp
    (fun _ h ↦ h.1)

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem kernelRepresentativeL_surjective :
    Function.Surjective (kernelRepresentativeL hq k) := by
  intro g
  let Q : conjReciprocalPolynomials k :=
    (conjReciprocalPolynomialsEquivUnitDiscCauchyRiemannKernel k).symm g
  let P : Polynomial ℂ := Q.1
  have hP : P ∈ conjReciprocalPolynomials k := Q.2
  have hg (z : closedBall (0 : ℂ) 1) : P.eval (z : ℂ) = g.1 z :=
    eval_conjReciprocalPolynomialsEquivUnitDiscCauchyRiemannKernel_symm_apply g z
  obtain ⟨v, hv⟩ := exists_polynomial_sobolev (q := q) P
  have hc : ContinuousOn (fun z : ℂ ↦ P.eval z) (closedBall 0 1) :=
    P.differentiable.continuous.continuousOn
  have hrep (z : closedBall (0 : ℂ) 1) : representativeL (E := ℂ) hq v z = P.eval (z : ℂ) :=
    representativeL_eq_of_ae_eq (q := q) (E := ℂ) hq v hc hv z
  have hb : v ∈ RotatingW1p hq k := by
    apply (mem_boundarySubmodule hq id (rotatingLine k)).2
    intro z
    rw [hrep, mem_rotatingLine]
    exact eval_eq_zpow_mul_conj_eval hP z.norm_coe
  have hD : HasWeakConjWirtingerDerivOn volume disc (fun z ↦ P.eval z) 0 :=
    P.differentiable.differentiableOn.hasWeakConjWirtingerDerivOn_zero
  have hz : dbarL v = 0 := by
    apply Lp.ext
    exact (hasWeakConjWirtingerDerivOn v).ae_eq <|
      (hD.congr_ae hv.symm).congr_ae_deriv (Lp.coeFn_zero _ _ _).symm
  refine ⟨⟨⟨v, hb⟩, hz⟩, ?_⟩
  apply unitDiscCauchyRiemannKernel.ext
  intro z
  exact (hrep z).trans (hg z)

/-- The weak kernel is the classical rotating-line kernel, by taking continuous representatives. -/
def rotatingDbarKernelEquiv : LinearMap.ker (rotatingDbarL hq k).toLinearMap ≃ₗ[ℝ]
    unitDiscCauchyRiemannKernel k :=
  LinearEquiv.ofBijective (kernelRepresentativeL hq k)
    ⟨kernelRepresentativeL_injective hq k, kernelRepresentativeL_surjective hq k⟩

set_option synthInstance.maxHeartbeats 100000 in
/-- The weak Sobolev kernel for a rotating line is finite dimensional. -/
theorem finiteDimensional_rotatingDbarKernel :
    FiniteDimensional ℝ (LinearMap.ker (rotatingDbarL hq k).toLinearMap) :=
  FiniteDimensional.of_injective (kernelRepresentativeL hq k) (kernelRepresentativeL_injective hq k)

/-- The real dimension of the weak Sobolev kernel is `max (k + 1) 0`. -/
theorem finrank_rotatingDbarKernel :
    finrank ℝ (LinearMap.ker (rotatingDbarL hq k).toLinearMap) = (k + 1).toNat :=
  (rotatingDbarKernelEquiv hq k).finrank_eq.trans (finrank_unitDiscCauchyRiemannKernel k)

end JainFirst.DiscSobolev
