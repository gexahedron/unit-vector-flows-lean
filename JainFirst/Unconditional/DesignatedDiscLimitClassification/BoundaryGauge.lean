module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.MobiusBoundary
public import JainFirst.Unconditional.NativeStripConvergence.HalfPlane

/-! Actual unary source parametrizations preserve the entire compact
boundary once their three protected boundary samples are read in the
original varying unary domains. No real structure is assumed of gauges. -/

@[expose] public noncomputable section

open Complex Filter Function Matrix Metric Set Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open Floer JainFirst.Unconditional.Extraction JainFirst.Unconditional.NativeStripConvergence

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000

/-- The original normalized disc automorphism preserves the whole closed
circle on the actual Riemann sphere in both directions. -/
theorem discGL_mem_discSphereBoundary_iff (f : DiscAutomorphism) (p : OnePoint ℂ) :
    discGL f • p ∈ discSphereBoundary ↔ p ∈ discSphereBoundary := by
  constructor
  · rintro ⟨z,hz,he⟩
    have hx := f.boundary_inv hz
    have hfx := f.inverse.2 (sphere_subset_closedBall hz)
    have hcoe : discGL f • ((f.invFun z : ℂ) : OnePoint ℂ) = discGL f • p := by
      rw [discGL_smul f (sphere_subset_closedBall hx),hfx,← he]
    exact ⟨f.invFun z,hx,(smul_left_cancel (discGL f) hcoe)⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨f.toFun z,f.boundary hz,(discGL_smul f (sphere_subset_closedBall hz)).symm⟩

theorem upperGL_mem_discSphereBoundary_iff (d : PolygonDomain 1) (p : OnePoint ℂ) :
    upperGL d • p ∈ discSphereBoundary ↔ p ∈ extendedRealLine := by
  rw [upperGL,mul_smul,discGL_mem_discSphereBoundary_iff,cayley_mem_discSphereBoundary_iff]

/-- The actual spherical gauges preserve the boundary once each of the
same three source samples lands on the actual open sides of the evolving
unary source. The finite target values are then supplied by its own
upper-half-plane coordinate, without excluding any new image points. -/
theorem eventually_native_boundary_gauge_of_three_samples
    (S : GL (Fin 2) ℂ)
    (hS : ∀ p : OnePoint ℂ, S • p ∈ discSphereBoundary ↔ p ∈ extendedRealLine)
    (r : ℕ → SphereAutomorphism) (d : ℕ → PolygonDomain 1)
    {x₁ x₂ x₃ : ℝ} (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₂₃ : x₂ ≠ x₃)
    (h₁ : ∀ᶠ m in atTop, ∃ j : Fin 2,
      ((r m) (S • ((x₁ : ℂ) : OnePoint ℂ))).elim 0 id ∈ (d m).side j)
    (h₂ : ∀ᶠ m in atTop, ∃ j : Fin 2,
      ((r m) (S • ((x₂ : ℂ) : OnePoint ℂ))).elim 0 id ∈ (d m).side j)
    (h₃ : ∀ᶠ m in atTop, ∃ j : Fin 2,
      ((r m) (S • ((x₃ : ℂ) : OnePoint ℂ))).elim 0 id ∈ (d m).side j) :
    ∀ᶠ m in atTop, ∀ p : OnePoint ℂ, r m p ∈ discSphereBoundary ↔ p ∈ discSphereBoundary := by
  filter_upwards [h₁,h₂,h₃] with m hm₁ hm₂ hm₃
  let g := (upperGL (d m))⁻¹ * gaugeGL (r m) * S
  have hRead (x : ℝ) (h : ∃ j : Fin 2,
      ((r m) (S • ((x : ℂ) : OnePoint ℂ))).elim 0 id ∈ (d m).side j) :
      ∃ y : ℝ, g • ((x : ℂ) : OnePoint ℂ) = ((y : ℂ) : OnePoint ℂ) := by
    obtain ⟨j,hj⟩ := h
    let p := (r m) (S • ((x : ℂ) : OnePoint ℂ))
    have hfinite : p = ((p.elim 0 id : ℂ) : OnePoint ℂ) := by
      cases hcp : p with
      | infty =>
        exfalso
        have hzero : p.elim 0 id = 0 := by simp [hcp]
        exact side_ne_zero (d m) j hj hzero
      | coe z => simp
    obtain ⟨y,hy,_,_⟩ := side_upper (d m) j hj
    refine ⟨y,?_⟩
    rw [show g = (upperGL (d m))⁻¹ * gaugeGL (r m) * S from rfl,
      mul_smul,mul_smul,← gaugeGL_apply]
    change (upperGL (d m))⁻¹ • p = _
    rw [hfinite,hy]
  obtain ⟨e,R,he,hR⟩ := exists_real_matrix h₁₂ h₁₃ h₂₃
    (hRead x₁ hm₁) (hRead x₂ hm₂) (hRead x₃ hm₃)
  intro p
  have H := realMatrix_smul_mem_extendedRealLine_iff he hR (S⁻¹ • p)
  rw [show g = (upperGL (d m))⁻¹ * gaugeGL (r m) * S from rfl,
    mul_smul,mul_smul,smul_inv_smul,← gaugeGL_apply] at H
  have hT : r m p ∈ discSphereBoundary ↔
      (upperGL (d m))⁻¹ • r m p ∈ extendedRealLine := by
    simpa only [smul_inv_smul] using upperGL_mem_discSphereBoundary_iff (d m)
      ((upperGL (d m))⁻¹ • r m p)
  have hS' : p ∈ discSphereBoundary ↔ S⁻¹ • p ∈ extendedRealLine := by
    simpa only [smul_inv_smul] using hS (S⁻¹ • p)
  exact hT.trans (H.trans hS'.symm)

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.eventually_native_boundary_gauge_of_three_samples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.eventually_native_boundary_gauge_of_three_samples
