module

public import JainFirst.PaperFaithful.Pearl2.DiscStrongSobolevLimit
public import JainFirst.PaperFaithful.Pearl2.TrineAxialAffineCoordinates
public import JainFirst.PaperFaithful.Pearl2.DiscParametricPhysicalEquation
public import JainFirst.HigherJetCoordinateTransport
import all JainFirst.PaperFaithful.Pearl2.DiscParametricPhysicalEquation
import all JainFirst.DiscSobolev
import all JainFirst.DiscLinearizationTrine

/-! Every genuine disc in the affine chart gives a zero of the exact
varying weak operator and the genuine nonlinear Sobolev boundary condition. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal

namespace JainFirst.PaperFaithful.Pearl2.Incidence

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "V" => TrineComplexCoordinates
local notation "K" => closedBall (0 : ℂ) 1

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)

/-- A smooth physical disc whose image lies in the chosen affine chart
has the same trace, first derivatives and Cauchy–Riemann zero in the
normalized chart's weak domain. -/
theorem exists_weakAffineDisc_of_holomorphicDisc (i : Fin 3)
    (J : T → SmoothAlmostComplexStructure triangleModel TrineProduct)
    (t : T) (v : HolomorphicDisc triangleModel triangle (J t))
    (hv : MapsTo v.val closedDisc (axialAffineChart i).source)
    (Jc : T × V → V →L[ℝ] V)
    (hJc : ∀ x, Jc (t, x) = (J t).chartPushforward (axialAffineChart i).toOpenPartialHomeomorph x)
    (hC : Continuous (discStructureCorrection Jc)) :
    ∃ u : boundaryMapSet hq (triangleChartLagrangian i),
      valueL u.val =ᵐ[discMeasure] (axialAffineChart i ∘ v.val) ∧
      derivativeL u.val =ᵐ[discMeasure] fderivWithin ℝ (axialAffineChart i ∘ v.val) closedDisc ∧
      (∀ z : K, representativeL hq u.val z = axialAffineChart i (v.val z)) ∧
      parametricDiscDbar hq (discStructureCorrection Jc) hC (t, u.val) = 0 := by
  let ψ := axialAffineChart i
  let f : ℂ → V := ψ ∘ v.val
  have hsm : ContDiffOn ℝ ∞ f closedDisc :=
    contMDiffOn_iff_contDiffOn.1 (ψ.contMDiffOn.comp v.val.smooth hv)
  obtain ⟨x, hx, hd⟩ := exists_of_contDiffOn_closedDisc (p := (q : ℝ≥0∞)) (hsm.of_le (by simp))
  have hrep (z : K) : representativeL hq x z = f z :=
    representativeL_eq_of_ae_eq hq x hsm.continuousOn hx z
  have hboundary (w : Circle) : representativeL hq x (circleInclusion w) ∈ triangleChartLagrangian i := by
    rw [hrep]
    change triangleChartMoment i (ψ (v.val w)) = 0
    apply (axialAffineChart_symm_mem_triangle i _).1
    have hψ := ψ.left_inv (hv (circleInclusion w).property)
    exact hψ.symm ▸ v.val.boundary (mem_sphere_zero_iff_norm.2 w.norm_coe)
  refine ⟨⟨x, hboundary⟩, hx, hd, hrep, ?_⟩
  apply Lp.ext
  filter_upwards [parametricDiscDbar_ae hq (discStructureCorrection Jc) hC (t, x), hx, hd,
    Lp.coeFn_zero V (q : ℝ≥0∞) discMeasure, ae_restrict_mem disc.isOpen.measurableSet]
    with z hweak hval hder hz₀ hz
  let Kz := ball_subset_closedBall hz
  have hin : closedDisc ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
  have hV := v.val.smooth.contMDiffAt hin |>.mdifferentiableAt (by simp)
  have hψ := ψ.mdifferentiableAt (by simp) (hv Kz)
  have hψs := ψ.symm.mdifferentiableAt (by simp) (ψ.map_source (hv Kz))
  have hcr := ((J t).toContMDiff ⊤).fderiv_chart_comp_add_eq_zero_iff (ψ := ψ.toOpenPartialHomeomorph)
    hV (hv Kz) hψ hψs
  have hcr' : fderiv ℝ f z 1 + Jc (t, f z) (fderiv ℝ f z I) = 0 := by
    rw [hJc, ← SmoothAlmostComplexStructure.toContMDiff_chartPushforward]
    apply hcr.2
    intro w
    rw [mul_comm Complex.I, SmoothAlmostComplexStructure.toContMDiff_apply]
    exact (mfderiv 𝓘(ℝ, ℂ) triangleModel v.val z).toLinearMap.apply_mul_I_eq_of_apply_I_eq
      (A := ((J t).toEndomorphism (v.val z)).toLinearMap) (v.property z hz) ((J t).apply_apply _) w
  rw [hz₀, hweak, hval, hder, dbar_add_structureCorrection,
    fderivWithin_of_mem_nhds hin, hcr', smul_zero]
  change (0 : V) = (0 : ℂ → V) z
  rfl

end JainFirst.PaperFaithful.Pearl2.Incidence
