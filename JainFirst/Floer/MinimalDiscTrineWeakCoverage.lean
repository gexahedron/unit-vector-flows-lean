module

public import JainFirst.Floer.MinimalDiscTrineRotatedCoordinates
public import JainFirst.Floer.MinimalDiscSourceAction
public import JainFirst.PaperFaithful.Pearl2.DiscStrongSobolevLimit
public import JainFirst.DiscLinearizationTrine
import all JainFirst.DiscLinearizationTrine
import all JainFirst.DiscLinearization
import all JainFirst.DiscSobolev
import all JainFirst.PaperFaithful.Pearl2.DiscParametricPhysicalEquation

/-!
# Physical trine discs in their actual weak graph coordinates

The literal rotated affine coordinates of a smooth pseudoholomorphic disc
supply the Sobolev value and derivative, the nonlinear boundary condition,
and a zero of the same varying coefficient section used for regularity.
Closed-disc jet convergence gives strong graph convergence to the literal
model chart's base, without prescribing a marked evaluation.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 120000

local notation "V" => TrineComplexCoordinates
local notation "K" => closedBall (0 : ℂ) 1

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- The actual spatial coordinate endomorphism of an ambient family in the
transported target chart. This is obtained by the chart derivative. -/
def trineDiscStructureInChart (J : T → SmoothAlmostComplexStructure triangleModel TrineProduct)
    (i : Fin 3) (g : TriangleRotationGroup) (p : T × V) : V →L[ℝ] V :=
  (J p.1).chartPushforward (trineRotatedAffineChart i g).toOpenPartialHomeomorph p.2

/-- A physical smooth disc in the rotated chart becomes a zero of the actual
weak equation on the true trine-boundary Sobolev carrier. Its value, weak
first derivative and continuous closed-source representative are identified. -/
theorem exists_weakTrineDisc_of_rotatedAffine (hq : 2 < q) (i : Fin 3) (g : TriangleRotationGroup)
    (J : T → SmoothAlmostComplexStructure triangleModel TrineProduct) (t : T)
    (u : HolomorphicDisc triangleModel triangle (J t))
    (hu : MapsTo u.val closedDisc (trineRotatedAffineChart i g).source)
    (hC : Continuous (discStructureCorrection (trineDiscStructureInChart J i g))) :
    ∃ x : boundaryMapSet hq (triangleChartLagrangian i),
      valueL x.val =ᵐ[discMeasure] (trineRotatedAffineChart i g ∘ u.val) ∧
      derivativeL x.val =ᵐ[discMeasure] fderivWithin ℝ (trineRotatedAffineChart i g ∘ u.val) closedDisc ∧
      (∀ z : K, representativeL hq x.val z = trineRotatedAffineChart i g (u.val z)) ∧
      parametricDiscDbar hq (discStructureCorrection (trineDiscStructureInChart J i g)) hC (t, x.val) = 0 := by
  let ψ := trineRotatedAffineChart i g
  let f : ℂ → V := ψ ∘ u.val
  have hsm : ContDiffOn ℝ ∞ f closedDisc :=
    contMDiffOn_iff_contDiffOn.1 (ψ.contMDiffOn.comp u.val.smooth hu)
  obtain ⟨x, hx, hd⟩ := exists_of_contDiffOn_closedDisc (p := (q : ℝ≥0∞)) (hsm.of_le (by simp))
  have hrep (z : K) : representativeL hq x z = f z :=
    representativeL_eq_of_ae_eq hq x hsm.continuousOn hx z
  have hboundary (w : Circle) : representativeL hq x (circleInclusion w) ∈ triangleChartLagrangian i := by
    rw [hrep]
    change triangleChartMoment i (ψ (u.val w)) = 0
    apply (trineRotatedAffineChart_symm_mem_triangle i g _).1
    have hψ := ψ.left_inv (hu (circleInclusion w).property)
    exact hψ.symm ▸ u.val.boundary (mem_sphere_zero_iff_norm.2 w.norm_coe)
  refine ⟨⟨x, hboundary⟩, hx, hd, hrep, ?_⟩
  apply Lp.ext
  filter_upwards [parametricDiscDbar_ae hq (discStructureCorrection (trineDiscStructureInChart J i g))
    hC (t, x), hx, hd, Lp.coeFn_zero V (q : ℝ≥0∞) discMeasure, ae_restrict_mem disc.isOpen.measurableSet]
    with z hweak hval hder hz₀ hz
  let Kz := ball_subset_closedBall hz
  have hin : closedDisc ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
  have hV := u.val.smooth.contMDiffAt hin |>.mdifferentiableAt (by simp)
  have hψ := ψ.mdifferentiableAt (by simp) (hu Kz)
  have hψs := ψ.symm.mdifferentiableAt (by simp) (ψ.map_source (hu Kz))
  have hcr := ((J t).toContMDiff ⊤).fderiv_chart_comp_add_eq_zero_iff (ψ := ψ.toOpenPartialHomeomorph)
    hV (hu Kz) hψ hψs
  have hcr' : fderiv ℝ f z 1 + trineDiscStructureInChart J i g (t, f z) (fderiv ℝ f z I) = 0 := by
    change fderiv ℝ f z 1 + ((J t).chartPushforward ψ.toOpenPartialHomeomorph (f z))
      (fderiv ℝ f z I) = 0
    rw [← SmoothAlmostComplexStructure.toContMDiff_chartPushforward]
    apply hcr.2
    intro w
    rw [SmoothAlmostComplexStructure.toContMDiff_apply]
    exact u.property.mfderiv_mul_I hz w
  rw [hz₀, hweak, hval, hder, dbar_add_structureCorrection,
    fderivWithin_of_mem_nhds hin, hcr', smul_zero]
  rfl

private theorem triangleDiscSobolev_derivativeL_ae (i : Fin 3) :
    derivativeL (triangleDiscSobolev (p := q) i) =ᵐ[discMeasure]
      fderivWithin ℝ (triangleDiscCoordinates i) closedDisc := by
  have h := (exists_of_contDiff (p := (q : ℝ≥0∞)) (contDiff_triangleDiscCoordinates i)).choose_spec.2
  filter_upwards [h, ae_restrict_mem disc.isOpen.measurableSet] with z hz hzd
  have hnear : closedDisc ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds hzd) ball_subset_closedBall
  exact hz.trans (fderivWithin_of_mem_nhds hnear).symm

/-- Uniform closed-source jets in the actual rotated chart converge in the
strong weak-derivative graph model and retain the actual weak zero. -/
theorem exists_strongTrineCoordinates_of_rotatedAffineJets (hq : 2 < q)
    (i : Fin 3) (g : TriangleRotationGroup)
    (J : T → SmoothAlmostComplexStructure triangleModel TrineProduct) (t : ℕ → T)
    (u : (n : ℕ) → HolomorphicDisc triangleModel triangle (J (t n)))
    (hU : ∀ᶠ n in atTop, MapsTo (u n).val closedDisc (trineRotatedAffineChart i g).source)
    (hj : ∀ k : ℕ, TendstoUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (trineRotatedAffineChart i g ∘ (u n).val) closedDisc)
      (iteratedFDerivWithin ℝ k (triangleDiscCoordinates i) closedDisc) atTop closedDisc)
    (hC : Continuous (discStructureCorrection (trineDiscStructureInChart J i g))) :
    ∃ x : ℕ → boundaryMapSet hq (triangleChartLagrangian i),
      Tendsto x atTop (𝓝 (triangleBoundaryDisc hq i)) ∧ ∀ᶠ n in atTop,
        (∀ z : K, representativeL hq (x n).val z = trineRotatedAffineChart i g ((u n).val z)) ∧
        parametricDiscDbar hq (discStructureCorrection (trineDiscStructureInChart J i g)) hC
          (t n, (x n).val) = 0 := by
  let ψ := trineRotatedAffineChart i g
  let P (n : ℕ) (x : boundaryMapSet hq (triangleChartLagrangian i)) : Prop :=
    (valueL x.val =ᵐ[discMeasure] (ψ ∘ (u n).val)) ∧
    (derivativeL x.val =ᵐ[discMeasure] fderivWithin ℝ (ψ ∘ (u n).val) closedDisc) ∧
    (∀ z : K, representativeL hq x.val z = ψ ((u n).val z)) ∧
    parametricDiscDbar hq (discStructureCorrection (trineDiscStructureInChart J i g)) hC (t n, x.val) = 0
  have hx : ∀ᶠ n in atTop, ∃ x, P n x := hU.mono fun n hn ↦
    exists_weakTrineDisc_of_rotatedAffine hq i g J (t n) (u n) hn hC
  classical
  let x (n : ℕ) : boundaryMapSet hq (triangleChartLagrangian i) :=
    if h : ∃ v, P n v then h.choose else triangleBoundaryDisc hq i
  have hxP : ∀ᶠ n in atTop, P n (x n) := by
    filter_upwards [hx] with n hn
    simpa only [x, dite_eq_left hn] using hn.choose_spec
  refine ⟨x, ?_, hxP.mono (fun _ h ↦ h.2.2)⟩
  rw [tendsto_subtype_rng]
  exact tendsto_discW1p_of_uniformClosedJets ENNReal.coe_ne_top
    (hxP.mono fun _ h ↦ ⟨h.1, h.2.1⟩)
    ⟨valueL_triangleDiscSobolev i, triangleDiscSobolev_derivativeL_ae i⟩ hj

end JainFirst.PaperFaithful.Pearl2
