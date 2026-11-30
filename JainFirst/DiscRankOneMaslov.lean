module

public import JainFirst.DiscRankOneGauge
public import TauCeti.LinearAlgebra.TotallyReal.Maslov.Disc

/-!
# Rank-one regularity for gauged loops of real lines

For a `C¹` phase `θ : ℂ → ℝ`, the gauged lines `exp (i θ w) · w ^ (k / 2) ℝ` form a loop of
real lines along the unit circle, the image of the rotating loop of Maslov index `k` under the
loop of complex automorphisms `exp (i θ)`. This loop extends over the closed disc, so Tau Ceti's
trivialization independence gives Maslov index exactly `k`. On the Sobolev level the circle and
parametrized boundary conditions cut out the same domain.

Consequently the rank-one regularity theorem holds in loop form: for a gauged loop `Λ` of Maslov
index `μ ≥ -1` and any essentially bounded real-linear zeroth-order term `A`, the operator
`∂̄ + A` with boundary condition `Λ` is onto `Lᵖ`, and its kernel has real dimension `μ + 1`,
which is its index.

## Main results

* `JainFirst.DiscSobolev.maslovIndex_gaugedLoop`: the gauged loop has Maslov index `k`.
* `JainFirst.DiscSobolev.gaugedLoopDbarAddL_surjective`: onto `Lᵖ` when the Maslov index is at
  least `-1`.
* `JainFirst.DiscSobolev.finrank_ker_gaugedLoopDbarAddL`: the kernel has real dimension
  `(μ + 1).toNat`.
-/

public noncomputable section

open Complex MeasureTheory Metric Module Set TauCeti
open scoped ENNReal NNReal Real unitInterval

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false

/-- Multiplication by the phase `exp (i θ z)`, as a complex-linear automorphism of `ℂ`. -/
def phaseEquiv (θ : ℂ → ℝ) (z : ℂ) : ℂ ≃L[ℂ] ℂ :=
  ContinuousLinearEquiv.unitsEquivAut ℂ
    (Units.mk0 (cexp ((θ z : ℂ) * Complex.I)) (Complex.exp_ne_zero _))

@[simp]
theorem phaseEquiv_apply (θ : ℂ → ℝ) (z x : ℂ) :
    phaseEquiv θ z x = x * cexp ((θ z : ℂ) * Complex.I) := by
  rw [phaseEquiv, ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0]

theorem coe_phaseEquiv (θ : ℂ → ℝ) (z : ℂ) :
    (phaseEquiv θ z : ℂ →L[ℂ] ℂ) = cexp ((θ z : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ ℂ := by
  ext
  simp

variable {θ : ℂ → ℝ}

theorem continuous_coe_phaseEquiv (hθ : ContDiff ℝ 1 θ) :
    Continuous fun z ↦ (phaseEquiv θ z : ℂ →L[ℂ] ℂ) := by
  simp only [coe_phaseEquiv]
  exact (Complex.continuous_exp.comp ((continuous_ofReal.comp hθ.continuous).mul
    continuous_const)).smul continuous_const

private theorem continuous_phaseEquiv_expLoop (hθ : ContDiff ℝ 1 θ) :
    Continuous fun t : I ↦ (phaseEquiv θ (Circle.expLoop t) : ℂ →L[ℂ] ℂ) :=
  (continuous_coe_phaseEquiv hθ).comp (continuous_subtype_val.comp Circle.expLoop.continuous)

private theorem phaseEquiv_expLoop_zero_one :
    phaseEquiv θ (Circle.expLoop 0) = phaseEquiv θ (Circle.expLoop 1) := by
  rw [Circle.expLoop.source, Circle.expLoop.target]

/-- The gauged loop: the rotating loop of index `k` moved by the phase `exp (i θ)`. -/
def gaugedLoop (θ : ℂ → ℝ) (hθ : ContDiff ℝ 1 θ) (k : ℤ) : TotallyRealLoop ℂ :=
  (rotatingLoop k).map (fun t ↦ phaseEquiv θ (Circle.expLoop t))
    (continuous_phaseEquiv_expLoop hθ) phaseEquiv_expLoop_zero_one

/-- The phase extends over the disc, so it does not change the Maslov index. -/
@[simp]
theorem maslovIndex_gaugedLoop (hθ : ContDiff ℝ 1 θ) (k : ℤ) :
    (gaugedLoop θ hθ k).maslovIndex = k := by
  rw [gaugedLoop, TotallyRealLoop.maslovIndex_map_of_continuousOn_closedBall _ (phaseEquiv θ)
    (continuous_coe_phaseEquiv hθ).continuousOn _ _ _ fun _ ↦ rfl, maslovIndex_rotatingLoop]

/-- At loop parameter `t`, the gauged loop is the gauged line at `exp (2 π i t)`. -/
theorem gaugedLoop_apply (hθ : ContDiff ℝ 1 θ) (k : ℤ) (t : I) :
    gaugedLoop θ hθ k t = gaugedLine θ k (Circle.expLoop t) := by
  rw [gaugedLoop, TotallyRealLoop.map_apply, ← rotatingLine_expLoop]
  set w := Circle.expLoop t
  have he : cexp (-((θ w : ℂ) * Complex.I)) * cexp ((θ w : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  ext z
  simp only [Submodule.mem_map, mem_gaugedLine, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv, phaseEquiv_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [mul_comm y, ← mul_assoc, he, one_mul]
  · intro hz
    refine ⟨cexp (-((θ w : ℂ) * Complex.I)) * z, hz, ?_⟩
    rw [mul_comm, ← mul_assoc, mul_comm (cexp _), he, one_mul]

private theorem expLoop_surjective : Function.Surjective Circle.expLoop := by
  intro z
  have he := Circle.periodic_exp.image_Icc Real.two_pi_pos 0
  rw [zero_add, Circle.exp_surjective.range_eq] at he
  obtain ⟨φ, hφ, rfl⟩ := he.ge (mem_univ z)
  refine ⟨⟨φ / (2 * π), div_nonneg hφ.1 Real.two_pi_pos.le,
    (div_le_one Real.two_pi_pos).2 hφ.2⟩, ?_⟩
  rw [Circle.expLoop_apply]
  congr 1
  exact mul_div_cancel₀ φ Real.two_pi_pos.ne'

variable {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)

/-- The circle and parametrized-loop definitions of the gauged Sobolev domain agree. -/
theorem gaugedDomain_eq_loopDomain (hθ : ContDiff ℝ 1 θ) (k : ℤ) :
    boundarySubmodule hp id (gaugedLine θ k) =
      boundarySubmodule hp Circle.expLoop (gaugedLoop θ hθ k) := by
  ext u
  simp only [mem_boundarySubmodule, id_eq, gaugedLoop_apply]
  exact ⟨fun h t ↦ h (Circle.expLoop t), fun h z ↦ by
    obtain ⟨t, rfl⟩ := expLoop_surjective z
    exact h t⟩

/-- The perturbed operator vanishes exactly on the almost-everywhere solutions. -/
private theorem boundaryDbarAddL_eq_zero_iff {ι : Type*} (b : ι → Circle)
    (Λ : ι → Submodule ℝ ℂ) (A : DiscLp (ℂ →L[ℝ] ℂ) ∞) (u : boundarySubmodule hp b Λ) :
    boundaryDbarAddL hp b Λ A u = 0 ↔
      ∀ᵐ z ∂discMeasure, dbarL u.1 z + A z (valueL u.1 z) = 0 := by
  constructor
  · intro hu
    filter_upwards [boundaryDbarAddL_ae hp b Λ A u,
      Lp.coeFn_zero ℂ (p : ℝ≥0∞) discMeasure] with z hz hz0
    rw [← hz, hu, hz0]
    rfl
  · intro hu
    apply Lp.ext
    filter_upwards [boundaryDbarAddL_ae hp b Λ A u, Lp.coeFn_zero ℂ (p : ℝ≥0∞) discMeasure, hu]
      with z hz hz0 hu
    rw [hz, hz0, hu]
    rfl

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- **Rank-one automatic regularity for gauged loops.** For a gauged loop `Λ` of Maslov index
at least `-1` and every essentially bounded real-linear zeroth-order term `A`, the disc
Cauchy–Riemann operator `∂̄ + A` with boundary condition `Λ` is onto `Lᵖ`. -/
theorem gaugedLoopDbarAddL_surjective (hθ : ContDiff ℝ 1 θ) {k : ℤ}
    (hμ : -1 ≤ (gaugedLoop θ hθ k).maslovIndex) (A : DiscLp (ℂ →L[ℝ] ℂ) ∞) :
    Function.Surjective (boundaryDbarAddL hp Circle.expLoop (gaugedLoop θ hθ k) A) := by
  rw [maslovIndex_gaugedLoop] at hμ
  intro f
  obtain ⟨v, hv⟩ := gaugedDbarAddL_surjective hp hθ hμ A f
  have hv' : v.1 ∈ boundarySubmodule hp Circle.expLoop (gaugedLoop θ hθ k) :=
    (gaugedDomain_eq_loopDomain hp hθ k).le v.2
  refine ⟨⟨v.1, hv'⟩, Lp.ext ?_⟩
  filter_upwards [boundaryDbarAddL_ae hp Circle.expLoop (gaugedLoop θ hθ k) A ⟨v.1, hv'⟩,
    boundaryDbarAddL_ae hp id (gaugedLine θ k) A v] with z h1 h2
  rw [h1, ← hv, h2]

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The circle and loop forms of the gauged operator have isomorphic kernels. -/
private theorem kernelEquiv_loop (hθ : ContDiff ℝ 1 θ) (k : ℤ) (A : DiscLp (ℂ →L[ℝ] ℂ) ∞) :
    Nonempty (LinearMap.ker (boundaryDbarAddL hp id (gaugedLine θ k) A).toLinearMap ≃ₗ[ℝ]
      LinearMap.ker (boundaryDbarAddL hp Circle.expLoop (gaugedLoop θ hθ k) A).toLinearMap) := by
  have heq := gaugedDomain_eq_loopDomain hp hθ k
  have hker (u : DiscW1p ℂ p) (h₁ : u ∈ boundarySubmodule hp id (gaugedLine θ k))
      (h₂ : u ∈ boundarySubmodule hp Circle.expLoop (gaugedLoop θ hθ k)) :
      boundaryDbarAddL hp id (gaugedLine θ k) A ⟨u, h₁⟩ = 0 ↔
        boundaryDbarAddL hp Circle.expLoop (gaugedLoop θ hθ k) A ⟨u, h₂⟩ = 0 :=
    (boundaryDbarAddL_eq_zero_iff hp id (gaugedLine θ k) A ⟨u, h₁⟩).trans
      (boundaryDbarAddL_eq_zero_iff hp Circle.expLoop (gaugedLoop θ hθ k) A ⟨u, h₂⟩).symm
  let Φ : LinearMap.ker (boundaryDbarAddL hp id (gaugedLine θ k) A).toLinearMap →ₗ[ℝ]
      LinearMap.ker (boundaryDbarAddL hp Circle.expLoop (gaugedLoop θ hθ k) A).toLinearMap :=
    { toFun u := ⟨⟨u.1.1, heq.le u.1.2⟩, (hker u.1.1 u.1.2 (heq.le u.1.2)).1 u.2⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine ⟨LinearEquiv.ofBijective Φ ⟨fun u₁ u₂ h ↦ ?_, fun v ↦ ?_⟩⟩
  · exact Subtype.ext (Subtype.ext (congrArg (fun x ↦ x.1.1) h))
  · have hv : v.1.1 ∈ boundarySubmodule hp id (gaugedLine θ k) := heq.ge v.1.2
    exact ⟨⟨⟨v.1.1, hv⟩, (hker v.1.1 hv v.1.2).2 v.2⟩, rfl⟩

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- **Kernel dimension for gauged loops.** For a gauged loop `Λ` of Maslov index `μ ≥ -1` and every
essentially bounded real-linear zeroth-order term, the kernel of `∂̄ + A` with boundary condition
`Λ` has real dimension `μ + 1`. -/
theorem finrank_ker_gaugedLoopDbarAddL (hθ : ContDiff ℝ 1 θ) {k : ℤ}
    (hμ : -1 ≤ (gaugedLoop θ hθ k).maslovIndex) (A : DiscLp (ℂ →L[ℝ] ℂ) ∞) :
    finrank ℝ (LinearMap.ker
      (boundaryDbarAddL hp Circle.expLoop (gaugedLoop θ hθ k) A).toLinearMap) =
      ((gaugedLoop θ hθ k).maslovIndex + 1).toNat := by
  rw [maslovIndex_gaugedLoop] at hμ ⊢
  obtain ⟨e⟩ := kernelEquiv_loop hp hθ k A
  rw [← e.finrank_eq]
  exact finrank_ker_gaugedDbarAddL hp hθ hμ A

end JainFirst.DiscSobolev
