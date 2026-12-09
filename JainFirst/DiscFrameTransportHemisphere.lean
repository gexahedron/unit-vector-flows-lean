module

public import JainFirst.DiscFrameTransport
public import JainFirst.EquatorDiscRegularity
-- Unfold the split operator to the trace-constrained disc operator.
import all JainFirst.DiscSplit

/-!
# Regularity of the hemisphere discs in the original chart coordinates

In each factor, `DiscSobolev.exists_rotatingBoundaryFrame` gives a nonvanishing holomorphic
scalar `g` on the closed disc carrying the boundary tangent line of the hemisphere disc, read in
a hemisphere chart, onto a rotating line. The diagonal frame `diag(g⁻¹)` is a holomorphic frame
carrying the split rotating planes onto the product of the actual tangent lines. Transport by
this frame turns the surjectivity and the index `n + 2` of the split operator into the same
statements for the disc operator with the actual tangent boundary condition.
-/

public noncomputable section

open Complex Metric Set TauCeti
open scoped ENNReal NNReal

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false

section Diagonal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The diagonal complex-linear map with the given entries. -/
@[expose]
def diagonalCLM (s : ι → ℂ) : (ι → ℂ) →L[ℂ] (ι → ℂ) :=
  ∑ j, s j • (ContinuousLinearMap.single ℂ (fun _ : ι ↦ ℂ) j).comp (ContinuousLinearMap.proj j)

@[simp]
theorem diagonalCLM_apply (s : ι → ℂ) (x : ι → ℂ) (i : ι) :
    diagonalCLM s x i = s i * x i := by
  simp [diagonalCLM, Finset.sum_apply, Pi.single_apply]

private theorem differentiableOn_diagonalCLM {s : ι → ℂ → ℂ} {U : Set ℂ}
    (hs : ∀ j, DifferentiableOn ℂ (s j) U) :
    DifferentiableOn ℂ (fun z ↦ diagonalCLM fun j ↦ s j z) U := by
  simp only [diagonalCLM]
  exact DifferentiableOn.fun_sum fun j _ ↦ (hs j).smul_const _

/-- The diagonal holomorphic frame `diag(g⁻¹)` with inverse `diag(g)`, for scalars `g` that are
entire and nonvanishing on the closed disc. -/
def diagonalInvFrame (g : ι → ℂ → ℂ) (hg : ∀ j, Differentiable ℂ (g j))
    (hne : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, g j z ≠ 0) :
    HolomorphicDiscFrame (ι → ℂ) (ι → ℂ) :=
  let U := ⋂ j, {z : ℂ | g j z ≠ 0}
  have hU : IsOpen U := isOpen_iInter_of_finite fun j ↦
    isOpen_ne_fun (hg j).continuous continuous_const
  have hsub : closedBall (0 : ℂ) 1 ⊆ U := fun z hz ↦ mem_iInter.2 fun j ↦ hne j z hz
  { frame :=
      { U := U
        isOpen_U := hU
        closedBall_subset := hsub
        toFun := fun z ↦ diagonalCLM fun j ↦ (g j z)⁻¹
        differentiableOn := differentiableOn_diagonalCLM fun j ↦
          (hg j).differentiableOn.inv fun z hz ↦ mem_iInter.1 hz j }
    inv :=
      { U := U
        isOpen_U := hU
        closedBall_subset := hsub
        toFun := fun z ↦ diagonalCLM fun j ↦ g j z
        differentiableOn := differentiableOn_diagonalCLM fun j ↦ (hg j).differentiableOn }
    inv_comp := fun z hz ↦ by
      ext x i
      simp [← mul_assoc, mul_inv_cancel₀ (hne i z hz)]
    comp_inv := fun z hz ↦ by
      ext x i
      simp [← mul_assoc, inv_mul_cancel₀ (hne i z hz)] }

@[simp]
theorem diagonalInvFrame_frame_apply (g : ι → ℂ → ℂ) (hg : ∀ j, Differentiable ℂ (g j))
    (hne : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, g j z ≠ 0) (z : ℂ) (x : ι → ℂ) (i : ι) :
    (diagonalInvFrame g hg hne).frame.toFun z x i = (g i z)⁻¹ * x i := by
  simp [diagonalInvFrame]

@[simp]
theorem diagonalInvFrame_inv_apply (g : ι → ℂ → ℂ) (hg : ∀ j, Differentiable ℂ (g j))
    (hne : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, g j z ≠ 0) (z : ℂ) (x : ι → ℂ) (i : ι) :
    (diagonalInvFrame g hg hne).inv.toFun z x i = g i z * x i := by
  simp [diagonalInvFrame]

/-- If multiplication by `g j w ≠ 0` carries `L j w` onto `L' j w`, the frame `diag(g⁻¹)`
carries the product of the `L'` onto the product of the `L`. -/
theorem diagonalInvFrame_map_pi (g : ι → ℂ → ℂ) (hg : ∀ j, Differentiable ℂ (g j))
    (hne : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, g j z ≠ 0) {L L' : ι → Circle → Submodule ℝ ℂ}
    (hL : ∀ j w, (L j w).map ((LinearMap.lsmul ℂ ℂ (g j w)).restrictScalars ℝ) = L' j w)
    (w : Circle) :
    (Submodule.pi univ fun j ↦ L' j w).map
        (((diagonalInvFrame g hg hne).frame.toFun w).toLinearMap.restrictScalars ℝ) =
      Submodule.pi univ fun j ↦ L j w := by
  have hw : (w : ℂ) ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall w.property
  apply HolomorphicDiscFrame.map_eq_of_forall_mem_iff _ hw
  intro x
  simp only [Submodule.mem_pi, mem_univ, forall_const, diagonalInvFrame_inv_apply]
  refine forall_congr' fun j ↦ ?_
  rw [← hL j w]
  constructor
  · intro hx
    exact ⟨x j, hx, rfl⟩
  · rintro ⟨y, hy, he⟩
    have he' : g j w * y = g j w * x j := he
    rwa [← mul_left_cancel₀ (hne j w hw) he']

end Diagonal

/-- The product of the boundary tangent lines of a parametrized hemisphere disc, read in the
hemisphere charts, as a boundary condition on `Fin n → ℂ`. -/
@[expose]
def hemisphereTangentPlanes {n : ℕ} (c : Fin n → Circle → Circle) (w : Circle) :
    Submodule ℝ (Fin n → ℂ) :=
  Submodule.pi univ fun j ↦ equatorTangentLine (c j w)

variable {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- **Regularity of a hemisphere disc in the original chart coordinates.** For every
parametrized disc in a hemisphere class there are hemisphere charts in which each factor lies
on the closed disc, with boundary values `c j w` on the unit circle, such that the weak disc
Cauchy–Riemann operator with the actual tangent boundary condition is surjective and Fredholm
of real index `n + 2`. -/
theorem hemisphereTangentDbar_regular {n : ℕ} (u : EquatorTorusDisc n) (v : Fin n × Bool)
    (hu : u.relClass = hemisphereClass v) :
    ∃ (b : Fin n → Bool) (c : Fin n → Circle → Circle),
      (∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, u j z ∈ (hemisphereChart (b j)).source) ∧
      (∀ j (w : Circle), hemisphereChart (b j) (u j (w : ℂ)) = (c j w : ℂ)) ∧
      Function.Surjective (boundaryDbarL hp id (hemisphereTangentPlanes c)) ∧
      (boundaryDbarL hp id (hemisphereTangentPlanes c)).IsFredholm ∧
      (boundaryDbarL hp id (hemisphereTangentPlanes c)).index = (n : ℤ) + 2 := by
  choose b g hg hne hsrc hc using fun j ↦ exists_rotatingBoundaryFrame u v hu j
  choose c hcv hcL using hc
  let Φ := diagonalInvFrame g hg hne
  have hΛ (w : Circle) :
      (splitRotatingPlanes (hemispherePartialIndex v.1) w).map
          ((Φ.frame.toFun ((id w : Circle) : ℂ)).toLinearMap.restrictScalars ℝ) =
        hemisphereTangentPlanes c w :=
    diagonalInvFrame_map_pi g hg hne (L := fun j w ↦ equatorTangentLine (c j w))
      (L' := fun j w ↦ rotatingLine (hemispherePartialIndex v.1 j) w) hcL w
  let k := hemispherePartialIndex (n := n) v.1
  obtain ⟨hs, hf, hi⟩ := hemisphereBoundaryDbar_regular hp v.1
  -- The split operator is the trace-constrained operator for the split planes.
  have hs₀ : Function.Surjective (boundaryDbarL hp id (splitRotatingPlanes k)) := hs
  have hf₀ : (boundaryDbarL hp id (splitRotatingPlanes k)).IsFredholm := hf
  have hi₀ : (boundaryDbarL hp id (splitRotatingPlanes k)).index = (n : ℤ) + 2 := hi
  obtain ⟨hs', hf'⟩ := Φ.boundaryDbarL_transport hp id (splitRotatingPlanes k)
    (hemisphereTangentPlanes c) hΛ
  obtain ⟨hf'', hi'⟩ := hf' hf₀
  exact ⟨b, c, hsrc, hcv, hs' hs₀, hf'', hi'.trans hi₀⟩

end JainFirst.DiscSobolev
