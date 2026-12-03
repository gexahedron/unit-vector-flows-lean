module

public import JainFirst.Floer.RoundTrineDiscFibreLinearization
public import JainFirst.TrineLagrangian
import all TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# The boundary fibre plane is the actual embedded trine tangent

The differentiated moment readout annihilates the image of the embedded
trine tangent. On the round tube's curved boundary it is onto, by the
exact derivative of the finite fibre flattening. Equality of the actual
rank-three spaces then gives the full physical tangent condition.
-/

public noncomputable section

open Filter Function Manifold Metric Module Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 3200000

local notation "V" => TrineComplexCoordinates
local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

/-- At every displaced boundary point of the exact tube, the literal affine
trine defining-map differential is onto, not merely onto at the reference. -/
theorem roundTrineDiscPhysicalFibre_momentDerivative_surjective (i : Fin 3)
    (e : OpenPartialHomeomorph (ℂ × V) (ℂ × V))
    (he : ∀ p : ℂ × V, e p = (p.1, roundTrineDiscFlattening i p))
    (hC : ContDiffOn ℝ ∞ e.symm e.target)
    (w : Circle) (s : V) (hs : ((w : ℂ), s) ∈ e.target) :
    Surjective (fderiv ℝ (triangleChartMoment i)
      (triangleDiscCoordinates i w + (e.symm ((w : ℂ), s)).2)) := by
  obtain ⟨B, hB, _⟩ := exists_roundTrineDiscVerticalEquiv i e he hC w s hs
  rw [roundTrineDiscFlattening_boundary_fderiv, ← hB]
  exact (surjective_fderiv_triangleChartMoment_boundary i w).comp B.surjective

/-- For a true embedded trine point, an onto affine defining differential
identifies its actual tangent image with the actual pulled-back kernel. -/
theorem trineLevelTangent_range_eq_rotatedAffineMomentKernel (i : Fin 3) (g : TriangleRotationGroup)
    (p : TrineLevel) (hp : p.val ∈ (trineRotatedAffineChart i g).source)
    (hs : Surjective (fderiv ℝ (triangleChartMoment i) (trineRotatedAffineChart i g p.val))) :
    (mfderiv Iₜ triangleModel (Subtype.val : TrineLevel → TrineProduct) p).range =
      ((fderiv ℝ (triangleChartMoment i) (trineRotatedAffineChart i g p.val)).comp
        (mfderiv triangleModel 𝓘(ℝ, V) (trineRotatedAffineChart i g) p.val)).ker := by
  let ψ := trineRotatedAffineChart i g
  let m := triangleChartMoment i
  let j : TrineLevel → TrineProduct := Subtype.val
  let A := (fderiv ℝ m (ψ p.val)).comp (mfderiv triangleModel 𝓘(ℝ, V) ψ p.val)
  let J := mfderiv Iₜ triangleModel j p
  have he := isLagrangianEmbedding_trineLevel.isSmoothEmbedding
  have hj : MDifferentiableAt Iₜ triangleModel j p :=
    he.contMDiff.mdifferentiableAt (by simp)
  have hc : (m ∘ ψ ∘ j) =ᶠ[𝓝 p] (fun _ ↦ (0 : ℂ × ℝ)) := by
    filter_upwards [continuous_subtype_val.continuousAt.eventually (ψ.open_source.mem_nhds hp)] with x hx
    have hm : ψ.symm (ψ (j x)) ∈ triangle := (ψ.left_inv hx).symm ▸ x.property
    exact (trineRotatedAffineChart_symm_mem_triangle i g _).1 hm
  have hψ := ψ.mdifferentiableAt (by simp) hp
  have hm := (contDiff_triangleChartMoment i).differentiable (by simp) (ψ p.val)
  have hF := hm.hasFDerivAt.hasMFDerivAt.comp p (hψ.hasMFDerivAt.comp p hj.hasMFDerivAt)
  have hzero : mfderiv Iₜ 𝓘(ℝ, ℂ × ℝ) (m ∘ ψ ∘ j) p = 0 := by
    rw [hc.mfderiv_eq]
    exact mfderiv_const (I := Iₜ) (I' := 𝓘(ℝ, ℂ × ℝ)) (c := (0 : ℂ × ℝ)) (x := p)
  have hAJ : A.comp J = 0 := by
    have h := hF.mfderiv
    rw [hzero] at h
    exact (ContinuousLinearMap.comp_assoc _ _ _).trans h.symm
  have hle : J.range ≤ A.ker := by
    rintro u ⟨v, rfl⟩
    exact DFunLike.congr_fun hAJ v
  have hAS : Surjective A := hs.comp (ψ.isInvertible_mfderiv (by simp) hp).surjective
  have hAdim := A.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hAS, finrank_top] at hAdim
  have hV : finrank ℝ (TangentSpace triangleModel p.val) = 6 := by
    show finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) = 6
    simp [Module.finrank_prod]
  rw [hV, Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self] at hAdim
  change 2 + 1 + finrank ℝ A.ker = 6 at hAdim
  have hJdim : finrank ℝ J.range = 3 := by
    rw [LinearMap.finrank_range_of_inj (he.isImmersion.mfderiv_injective (by simp) p)]
    show finrank ℝ (Fin 3 → ℝ) = 3
    simp
  change J.range = A.ker
  have hk : finrank ℝ A.ker = 3 := Nat.add_left_cancel hAdim
  exact Submodule.eq_of_le_of_finrank_le hle (hk.trans hJdim.symm).le

end JainFirst.PaperFaithful.Pearl2
