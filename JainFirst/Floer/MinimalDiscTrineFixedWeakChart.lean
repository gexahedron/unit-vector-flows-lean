module

public import JainFirst.Floer.MinimalDiscTrineCoefficientLimits
public import JainFirst.Floer.MinimalDiscTrineWeakCoverage
public import JainFirst.Floer.MinimalDiscTrineLocalRegularity
import all JainFirst.Floer.MinimalDiscTrineWeakCoverage
import all JainFirst.DiscLinearization
import all JainFirst.DiscLinearizationTrine
import all JainFirst.DiscSobolev
import all JainFirst.PaperFaithful.Pearl2.DiscParametricPhysicalEquation

/-!
# Fixed physical weak equations and their actual state derivative

A supported ambient coefficient agreeing on a neighbourhood of a disc's
compact coordinate image gives the very same nonlinear state equation near
the disc in its Sobolev chart. Consequently regularity of the supported
family's state derivative belongs to the exact fixed physical equation.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 120000

local notation "V" => TrineComplexCoordinates
local notation "DiscClosedBall" => closedBall (0 : ℂ) 1

private local instance : Module ℝ TrineComplexCoordinates :=
  Module.restrictScalars ℝ ℂ TrineComplexCoordinates

private local instance : NormedSpace ℝ TrineComplexCoordinates :=
  NormedSpace.restrictScalars ℝ ℂ TrineComplexCoordinates

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- The actual fixed physical chart coefficient, ignoring a dummy parameter. -/
abbrev trineFixedStructure (J : SmoothAlmostComplexStructure triangleModel TrineProduct)
    (i : Fin 3) (g : TriangleRotationGroup) : ℝ × V → V →L[ℝ] V :=
  trineDiscStructureInChart (fun _ : ℝ ↦ J) i g

private theorem contDiff_trineFixedStructure (J : SmoothAlmostComplexStructure triangleModel TrineProduct)
    (i : Fin 3) (g : TriangleRotationGroup) : ContDiff ℝ 1 (trineFixedStructure J i g) :=
  ((contDiff_trineRotatedChartPushforward J i g).of_le (by simp)).comp contDiff_snd

/-- The actual weak Cauchy–Riemann section for the fixed physical target
structure in the transported affine chart. -/
def trineFixedWeakDbar (hq : 2 < q) (J : SmoothAlmostComplexStructure triangleModel TrineProduct)
    (i : Fin 3) (g : TriangleRotationGroup) (u : DiscW1p V q) : DiscLp V q :=
  parametricDiscDbar hq (discStructureCorrection (trineFixedStructure J i g))
    (discStructureCorrection_contDiff _ (contDiff_trineFixedStructure J i g)).continuous (0, u)

/-- The literal state derivative of that exact fixed physical weak section
in the constructed nonlinear boundary chart. -/
@[expose] def trineFixedStateLinearization (hq : 2 < q)
    (J : SmoothAlmostComplexStructure triangleModel TrineProduct) (i : Fin 3) (g : TriangleRotationGroup)
    (e : OpenPartialHomeomorph (NativeTrineDiscDomain hq i)
      (boundaryMapSet hq (triangleChartLagrangian i))) (ξ : NativeTrineDiscDomain hq i) :
    NativeTrineDiscDomain hq i →L[ℝ] DiscLp V q :=
  fderiv ℝ (fun x ↦ trineFixedWeakDbar hq J i g (e x).val) ξ

/-- Every weak coordinate in the convergent sequence is the actual fixed
physical zero for its own ambient structure. No smooth family parameter
is needed for either the realization or the strong graph convergence. -/
theorem exists_strongTrineFixedCoordinates_of_rotatedAffineJets (hq : 2 < q)
    (i : Fin 3) (g : TriangleRotationGroup)
    (J : ℕ → SmoothAlmostComplexStructure triangleModel TrineProduct)
    (u : (n : ℕ) → HolomorphicDisc triangleModel triangle (J n))
    (hU : ∀ᶠ n in atTop, MapsTo (u n).val closedDisc (trineRotatedAffineChart i g).source)
    (hj : ∀ k : ℕ, TendstoUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (trineRotatedAffineChart i g ∘ (u n).val) closedDisc)
      (iteratedFDerivWithin ℝ k (triangleDiscCoordinates i) closedDisc) atTop closedDisc) :
    ∃ x : ℕ → boundaryMapSet hq (triangleChartLagrangian i),
      Tendsto x atTop (𝓝 (triangleBoundaryDisc hq i)) ∧ ∀ᶠ n in atTop,
        (∀ z : DiscClosedBall, representativeL hq (x n).val z = trineRotatedAffineChart i g ((u n).val z)) ∧
        trineFixedWeakDbar hq (J n) i g (x n).val = 0 := by
  let ψ := trineRotatedAffineChart i g
  let P (n : ℕ) (x : boundaryMapSet hq (triangleChartLagrangian i)) : Prop :=
    (valueL x.val =ᵐ[discMeasure] (ψ ∘ (u n).val)) ∧
    (derivativeL x.val =ᵐ[discMeasure] fderivWithin ℝ (ψ ∘ (u n).val) closedDisc) ∧
    (∀ z : DiscClosedBall, representativeL hq x.val z = ψ ((u n).val z)) ∧
    trineFixedWeakDbar hq (J n) i g x.val = 0
  have hx : ∀ᶠ n in atTop, ∃ x, P n x := hU.mono fun n hn ↦
    exists_weakTrineDisc_of_rotatedAffine hq i g (fun _ : ℝ ↦ J n) 0 (u n) hn
      (discStructureCorrection_contDiff _ (contDiff_trineFixedStructure (J n) i g)).continuous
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

private theorem trineSupportedWeakDbar_eq_fixed_of_rep (hq : 2 < q)
    (J : SmoothAlmostComplexStructure triangleModel TrineProduct) (i : Fin 3) (g : TriangleRotationGroup)
    {B : Compacts V} (b : TrineCoefficient B) {U : Set V}
    (hB : ∀ x ∈ U, trineSupportedStructure (b, x) =
      (J.chartPushforward (trineRotatedAffineChart i g).toOpenPartialHomeomorph) x)
    (u : DiscW1p V q) (hu : ∀ z : DiscClosedBall, representativeL hq u z ∈ U) :
    parametricDiscDbar hq (discStructureCorrection trineSupportedStructure)
      (discStructureCorrection_contDiff _ (contDiff_trineSupportedStructure B)).continuous (b, u) =
      trineFixedWeakDbar hq J i g u := by
  unfold trineFixedWeakDbar
  apply Lp.ext
  filter_upwards [parametricDiscDbar_ae hq (discStructureCorrection trineSupportedStructure)
    (discStructureCorrection_contDiff _ (contDiff_trineSupportedStructure B)).continuous (b, u),
    parametricDiscDbar_ae hq (discStructureCorrection (trineFixedStructure J i g))
      (discStructureCorrection_contDiff _ (contDiff_trineFixedStructure J i g)).continuous (0, u),
    representativeL_ae hq u, ae_restrict_mem disc.isOpen.measurableSet] with z h₁ h₂ hrep hz
  have hval : valueL u z ∈ U := (hrep hz) ▸ hu ⟨z, ball_subset_closedBall hz⟩
  have he : trineSupportedStructure (b, valueL u z) = trineFixedStructure J i g (0, valueL u z) :=
    hB _ hval
  rw [h₁, h₂]
  simp only [discStructureCorrection, he]

private theorem fderiv_fixedSecond_eq_partial_of_surjective
    {T X Y : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : T × X → Y) (v : T × X)
    (hS : Surjective ((fderiv ℝ F v).comp (ContinuousLinearMap.inr ℝ T X))) :
    fderiv ℝ (fun x ↦ F (v.1, x)) v.2 = (fderiv ℝ F v).comp (ContinuousLinearMap.inr ℝ T X) := by
  rcases subsingleton_or_nontrivial Y with hY | hY
  · let : Subsingleton Y := hY
    exact Subsingleton.elim _ _
  · let : Nontrivial Y := hY
    have hd : DifferentiableAt ℝ F v := by
      by_contra hn
      rw [fderiv_zero_of_not_differentiableAt hn, ContinuousLinearMap.zero_comp] at hS
      obtain ⟨y, hy⟩ := exists_ne (0 : Y)
      obtain ⟨x, hx⟩ := hS y
      exact hy hx.symm
    exact (hd.hasFDerivAt.comp v.2 (hasFDerivAt_prodMk_right v.1 v.2)).fderiv

/-- The supported family state derivative, on a chart state whose whole
coordinate image lies inside the exact-coefficient ball, is the actual
fixed physical state derivative. Thus its regularity is physical, not a
consequence of changing the equation outside the disc. -/
theorem trineFixedStateLinearization_eq_supported (hq : 2 < q)
    (J : SmoothAlmostComplexStructure triangleModel TrineProduct) (i : Fin 3) (g : TriangleRotationGroup)
    {B : Compacts V} (b : TrineCoefficient B) {r : ℝ} (hr : 0 < r)
    (hB : ∀ x ∈ ball (0 : V) r, trineSupportedStructure (b, x) =
      (J.chartPushforward (trineRotatedAffineChart i g).toOpenPartialHomeomorph) x)
    (e : OpenPartialHomeomorph (NativeTrineDiscDomain hq i)
      (boundaryMapSet hq (triangleChartLagrangian i))) (ξ : NativeTrineDiscDomain hq i)
    (hξ : ξ ∈ e.source) (hrep : ∀ z : DiscClosedBall, representativeL hq (e ξ).val z ∈ ball (0 : V) r)
    (hS : Surjective (trineWeakStateLinearization hq i e (discStructureCorrection trineSupportedStructure)
      (discStructureCorrection_contDiff _ (contDiff_trineSupportedStructure B)).continuous (b, ξ))) :
    trineFixedStateLinearization hq J i g e ξ =
      trineWeakStateLinearization hq i e (discStructureCorrection trineSupportedStructure)
        (discStructureCorrection_contDiff _ (contDiff_trineSupportedStructure B)).continuous (b, ξ) := by
  let A := discStructureCorrection (trineSupportedStructure (K := B))
  let hA := (discStructureCorrection_contDiff _ (contDiff_trineSupportedStructure B)).continuous
  let f (v : TrineCoefficient B × NativeTrineDiscDomain hq i) :=
    parametricDiscDbar hq A hA (v.1, (e v.2).val)
  have hSupC : ContinuousAt (fun x : NativeTrineDiscDomain hq i ↦ ‖representativeL hq (e x).val‖) ξ :=
    (((representativeL hq).continuous.comp continuous_subtype_val).continuousAt.comp
      (e.continuousAt hξ)).norm
  have hR : ‖representativeL hq (e ξ).val‖ < r :=
    (ContinuousMap.norm_lt_iff _ hr).2 fun z ↦ mem_ball_zero_iff.1 (hrep z)
  have hEq : (fun x ↦ trineFixedWeakDbar hq J i g (e x).val) =ᶠ[𝓝 ξ] fun x ↦ f (b, x) := by
    filter_upwards [hSupC.eventually (gt_mem_nhds hR)] with x hx
    symm
    apply trineSupportedWeakDbar_eq_fixed_of_rep hq J i g b hB
    intro z
    exact mem_ball_zero_iff.2 ((ContinuousMap.norm_lt_iff _ hr).1 hx z)
  exact hEq.fderiv_eq.trans (fderiv_fixedSecond_eq_partial_of_surjective f (b, ξ) hS)

end JainFirst.PaperFaithful.Pearl2
