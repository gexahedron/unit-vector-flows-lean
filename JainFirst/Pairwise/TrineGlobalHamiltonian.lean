module

public import JainFirst.Pairwise.TrineAmbientHamiltonian
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A single explicit global smooth Hamiltonian. A scalar even height cutoff
replaces two geometric tube cutoff constructions; it retains the balanced
formula near both clean circles and commutes with the factor swap. -/

@[expose] public noncomputable section

open Set TopologicalSpace TauCeti Filter Topology
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.TrineAmbient

set_option backward.isDefEq.respectTransparency false

local notation "IS" => 𝓘(ℝ, Space)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The fixed standard scalar bump is even, one for |h|≤1/2, and zero
for |h|≥3/4. It does not depend on either circle's angular coordinate. -/
def heightBump : ContDiffBump (0 : ℝ) :=
  ⟨1/2,3/4,by norm_num,by norm_num⟩

/-- The actual smooth global cutoff Hamiltonian in the native convention. -/
def globalHamiltonian (ε : ℝ) (u : TrineProduct) : ℝ :=
  heightBump (sphereCoordinate 2 u.1) * ambientHamiltonian ε u

theorem heightBump_eq_one {h : ℝ} (hh : |h| ≤ 1/2) : heightBump h=1 :=
  heightBump.one_of_mem_closedBall (by simpa only [Metric.mem_closedBall,Real.dist_eq,
    sub_zero,heightBump] using hh)

theorem heightBump_eq_zero {h : ℝ} (hh : 3/4 ≤ |h|) : heightBump h=0 :=
  heightBump.zero_of_le_dist (by simpa only [Real.dist_eq,sub_zero,heightBump] using hh)

theorem contMDiff_globalHamiltonian (ε : ℝ) :
    ContMDiff I₃ 𝓘(ℝ) ∞ (globalHamiltonian ε) := by
  have hh : ContMDiff I₃ 𝓘(ℝ) ∞ (fun u : TrineProduct ↦ sphereCoordinate 2 u.1) :=
    (contMDiff_sphereCoordinate 2).comp contMDiff_fst
  intro u
  by_cases hu : |sphereCoordinate 2 u.1| < 1
  · exact ((heightBump.contDiff.contMDiff.comp hh).contMDiffAt).mul
      (contMDiffAt_ambientHamiltonian ε u (abs_lt.mp hu))
  · have hsmall : 3/4 < |sphereCoordinate 2 u.1| := by
      have := le_of_not_gt hu
      linarith
    have hev : ∀ᶠ y : TrineProduct in 𝓝 u, 3/4 < |sphereCoordinate 2 y.1| :=
      (isOpen_lt continuous_const hh.continuous.abs).mem_nhds hsmall
    apply contMDiffAt_const.congr_of_eventuallyEq
    filter_upwards [hev] with y hy
    change globalHamiltonian ε y=(0:ℝ)
    rw [globalHamiltonian,heightBump_eq_zero hy.le,zero_mul]

/-- Equality as germs, so the actual native Hamiltonian fields agree too. -/
theorem globalHamiltonian_eventuallyEq (ε : ℝ) {u : TrineProduct}
    (hu : |sphereCoordinate 2 u.1| < 1/2) :
    globalHamiltonian ε =ᶠ[𝓝 u] ambientHamiltonian ε := by
  have hh : Continuous (fun u : TrineProduct ↦ sphereCoordinate 2 u.1) :=
    (contMDiff_sphereCoordinate 2).continuous.comp continuous_fst
  have hev : ∀ᶠ y : TrineProduct in 𝓝 u, |sphereCoordinate 2 y.1| < 1/2 :=
    (isOpen_lt hh.abs continuous_const).mem_nhds hu
  filter_upwards [hev] with y hy
  rw [globalHamiltonian,heightBump_eq_one hy.le,one_mul]

theorem globalHamiltonian_swapLast (ε : ℝ) (u : TrineProduct) :
    globalHamiltonian ε (swapLast u)=globalHamiltonian ε u := by
  rw [globalHamiltonian,ambientHamiltonian_swapLast]
  rfl

/-- Exact antipodal oddness of the globally smooth Hamiltonian. -/
theorem globalHamiltonian_antipodal (ε : ℝ) (u : TrineProduct) :
    globalHamiltonian ε (-u.1,(-u.2.1,-u.2.2)) = -globalHamiltonian ε u := by
  have hc (i : Fin 3) (p : UnitSphere) : sphereCoordinate i (-p) = -sphereCoordinate i p := rfl
  have hr (h : ℝ) : SphereCylinder.radius (-h)=SphereCylinder.radius h := by
    simp only [SphereCylinder.radius,neg_sq]
  have ht : totalHeight (-u.1,(-u.2.1,-u.2.2)) = -totalHeight u := by
    simp only [totalHeight,hc]
    ring
  simp only [globalHamiltonian,ambientHamiltonian,hc,ht,hr,heightBump.neg,Real.cos_neg]
  ring

theorem globalHamiltonian_linear (ε : ℝ) (u : TrineProduct) :
    globalHamiltonian ε u=ε*globalHamiltonian 1 u := by
  simp only [globalHamiltonian,ambientHamiltonian]
  ring

theorem globalHamiltonian_vectorField (ε : ℝ) (z : ambientDomain)
    (hz : |sphereCoordinate 2 (ambientMap z).1| < 1/2) :
    trineProductForm.hamiltonianVectorField (globalHamiltonian ε) (ambientMap z)=
      mfderiv IS I₃ ambientMap z (balancedVector ε z) := by
  rw [(globalHamiltonian_eventuallyEq ε hz).hamiltonianVectorField_eq trineProductForm]
  exact ambientHamiltonian_vectorField ε z

/-- The same cutoff preserves the sharp global amplitude bound. -/
theorem abs_globalHamiltonian_le (ε : ℝ) (u : TrineProduct) :
    |globalHamiltonian ε u| ≤ |ε| := by
  by_cases hu : |sphereCoordinate 2 u.1| < 1
  · let h : SphereCylinder.Height := ⟨sphereCoordinate 2 u.1,abs_lt.mp hu⟩
    have hp : ‖(u.1 : Vec3)‖=1 := mem_sphere_zero_iff_norm.mp u.1.property
    have hsq := congrArg (fun x : ℝ ↦ x^2) hp
    rw [EuclideanSpace.real_norm_sq_eq] at hsq
    have hsum : sphereCoordinate 0 u.1 ^ 2 + sphereCoordinate 1 u.1 ^ 2 +
        sphereCoordinate 2 u.1 ^ 2=1 := by
      simpa [Fin.sum_univ_succ,sphereCoordinate,add_assoc] using hsq
    have hr : 0 < SphereCylinder.radius (sphereCoordinate 2 u.1) :=
      SphereCylinder.radius_pos h
    have hx : |sphereCoordinate 0 u.1| ≤ SphereCylinder.radius (sphereCoordinate 2 u.1) := by
      apply (sq_le_sq₀ (abs_nonneg _) hr.le).mp
      rw [sq_abs]
      nlinarith [SphereCylinder.radius_sq h,sq_nonneg (sphereCoordinate 1 u.1)]
    have hd : |sphereCoordinate 0 u.1 / SphereCylinder.radius (sphereCoordinate 2 u.1)| ≤ 1 := by
      rw [abs_div,abs_of_pos hr,div_le_one hr]
      exact hx
    have hc : |Real.cos (totalHeight u)| ≤ 1 := Real.abs_cos_le_one _
    have ha : |ambientHamiltonian ε u| ≤ |ε| := by
      simp only [ambientHamiltonian,abs_mul,abs_neg]
      calc
        |ε| * |sphereCoordinate 0 u.1 / SphereCylinder.radius (sphereCoordinate 2 u.1)| *
            |Real.cos (totalHeight u)| ≤ |ε| * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hd (abs_nonneg ε)) hc (abs_nonneg _)
            (mul_nonneg (abs_nonneg _) (by norm_num))
        _ = |ε| := by ring
    rw [globalHamiltonian,abs_mul,abs_of_nonneg heightBump.nonneg]
    calc
      heightBump (sphereCoordinate 2 u.1) * |ambientHamiltonian ε u| ≤ 1*|ε| :=
        mul_le_mul heightBump.le_one ha (abs_nonneg _) (by norm_num)
      _ = |ε| := one_mul _
  · have hh : 3/4 ≤ |sphereCoordinate 2 u.1| := by
      have := le_of_not_gt hu
      linarith
    rw [globalHamiltonian,heightBump_eq_zero hh,zero_mul,abs_zero]
    exact abs_nonneg ε

end JainFirst.Pairwise.TrineAmbient
