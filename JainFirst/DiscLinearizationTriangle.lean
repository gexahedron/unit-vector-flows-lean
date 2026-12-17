module

public import JainFirst.TriangleDiscRegularity
public import JainFirst.TrineRotatedDiscs
public import JainFirst.TrineHolomorphicDisc
import all JainFirst.TriangleDiscRegularity
import all JainFirst.TriangleDiscRegularityShear
import all JainFirst.TrineMaslovLoop
import all JainFirst.TrineRotatedDiscs
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Topology.Circle.Loop
import TauCeti.Analysis.Fredholm.LevelSet.Basic
import TauCeti.Analysis.Fredholm.LevelSet.Smooth

/-!
# Product-chart geometry for all three minimal triangle discs

The three product charts use the inverse Riemann chart in the constant factor and the affine
chart in the other two factors. Cyclic permutation gives both the coordinate expression of
each rotated disc and the chart expression of the trine regular level. Differentiation of
that expression proves that the tangent planes are exactly `triangleTangentPlanesOf` for
the corresponding constant complex-linear permutation. Thus the existing rotated-operator
regularity theorem applies to the actual chart tangents of `β₂` and `β₃` as well as `β₁`.

This file concerns finite-dimensional target-chart geometry. It does not assert the existence
of a chart on the space of Sobolev maps with trine boundary.
-/

public noncomputable section

open Complex Metric Set TauCeti JainFirst.DiscSobolev
open scoped ENNReal NNReal Manifold ContDiff

namespace JainFirst

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000

private def triangleCoordinateCycle : TrineComplexCoordinates ≃L[ℂ] TrineComplexCoordinates :=
  { toLinearEquiv :=
      { toFun := fun p ↦ (p.2.2, p.1, p.2.1)
        invFun := fun p ↦ (p.2.1, p.2.2, p.1)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

/-- The constant complex-linear permutation of coordinates for `β₁`, `β₂`, or `β₃`. -/
def triangleFactorRotation (i : Fin 3) :
    TrineComplexCoordinates ≃L[ℂ] TrineComplexCoordinates :=
  ![ContinuousLinearEquiv.refl ℂ _, triangleCoordinateCycle,
    triangleCoordinateCycle.trans triangleCoordinateCycle] i

/-- The product Riemann chart, with inverse coordinate in the constant sphere factor. -/
@[expose]
def triangleProductChart (i : Fin 3) :
    OpenPartialHomeomorph RiemannTrineProduct TrineComplexCoordinates :=
  ![OnePoint.invChart.prod (OnePoint.affineChart.prod OnePoint.affineChart),
    OnePoint.affineChart.prod (OnePoint.invChart.prod OnePoint.affineChart),
    OnePoint.affineChart.prod (OnePoint.affineChart.prod OnePoint.invChart)] i

local notation "Iℂ" => 𝓘(ℂ, ℂ)
local notation "Iℂ₃" => ModelWithCorners.prod Iℂ (ModelWithCorners.prod Iℂ Iℂ)

/-- Each of the three product charts is a holomorphic chart in the product complex structure. -/
theorem triangleProductChart_mem_maximalAtlas (i : Fin 3) :
    triangleProductChart i ∈ IsManifold.maximalAtlas Iℂ₃ 1 RiemannTrineProduct := by
  fin_cases i
  · exact IsManifold.mem_maximalAtlas_prod OnePoint.invChart_mem_maximalAtlas
      (IsManifold.mem_maximalAtlas_prod OnePoint.affineChart_mem_maximalAtlas
        OnePoint.affineChart_mem_maximalAtlas)
  · exact IsManifold.mem_maximalAtlas_prod OnePoint.affineChart_mem_maximalAtlas
      (IsManifold.mem_maximalAtlas_prod OnePoint.invChart_mem_maximalAtlas
        OnePoint.affineChart_mem_maximalAtlas)
  · exact IsManifold.mem_maximalAtlas_prod OnePoint.affineChart_mem_maximalAtlas
      (IsManifold.mem_maximalAtlas_prod OnePoint.affineChart_mem_maximalAtlas
        OnePoint.invChart_mem_maximalAtlas)

/-- The rotated product chart is holomorphic on its source. -/
theorem mdifferentiableOn_triangleProductChart (i : Fin 3) :
    MDifferentiableOn Iℂ₃ 𝓘(ℂ, TrineComplexCoordinates)
      (triangleProductChart i) (triangleProductChart i).source :=
  (contMDiffOn_of_mem_maximalAtlas (triangleProductChart_mem_maximalAtlas i)).mdifferentiableOn
    one_ne_zero

/-- The chart target is the whole coordinate space. -/
theorem triangleProductChart_target (i : Fin 3) :
    (triangleProductChart i).target = univ := by
  fin_cases i <;> simp [triangleProductChart]

/-- Every point of the extended rotated model disc lies in its indicated product chart. -/
theorem rotatedTrineDisc_mem_triangleProductChart (i : Fin 3) (z : ℂ) :
    rotatedTrineDisc i z ∈ (triangleProductChart i).source := by
  fin_cases i <;>
    simp [triangleProductChart, rotatedTrineDisc, trineDisc, rotateTriple,
      OnePoint.invChart_source, OnePoint.affineChart_source]

/-- The coordinate expression of the rotated minimal disc. -/
@[expose]
def triangleDiscCoordinates (i : Fin 3) (z : ℂ) : TrineComplexCoordinates :=
  triangleFactorRotation i (0, trineDiscScale * z, -(trineDiscScale * z))

/-- Cyclic factor rotation gives the actual coordinate expression of all three discs. -/
theorem triangleProductChart_rotatedTrineDisc (i : Fin 3) (z : ℂ) :
    triangleProductChart i (rotatedTrineDisc i z) = triangleDiscCoordinates i z := by
  fin_cases i <;>
    simp [triangleProductChart, triangleDiscCoordinates, triangleFactorRotation,
      triangleCoordinateCycle, rotatedTrineDisc, rotateTriple, trineDisc,
      OpenPartialHomeomorph.prod_apply]

/-- The rotated disc in coordinates is a holomorphic complex line. -/
theorem differentiable_triangleDiscCoordinates (i : Fin 3) :
    Differentiable ℂ (triangleDiscCoordinates i) :=
  (triangleFactorRotation i).differentiable.comp
    (differentiable_const _ |>.prodMk
      ((differentiable_id.const_mul trineDiscScale).prodMk
        (differentiable_id.const_mul trineDiscScale).neg))

private theorem trineMomentCoordinates_cycle (p : TrineProduct) :
    trineMomentCoordinates (p.2.2, p.1, p.2.1) = trineMomentCoordinates p := by
  funext j
  simp only [trineMomentCoordinates, trineMoment]
  abel_nf

private theorem triangleProductChart_symm_rotation (i : Fin 3) (p : TrineComplexCoordinates) :
    (triangleProductChart i).symm (triangleFactorRotation i p) =
      (rotateTriple^[i.val]) (trineComplexChartInverse p) := by
  fin_cases i <;> rfl

/-- The defining moment map of the trine, expressed in the rotated product chart. -/
@[expose]
def triangleChartMoment (i : Fin 3) (p : TrineComplexCoordinates) : ℂ × ℝ :=
  trineChartMoment ((triangleFactorRotation i).symm p)

private theorem contDiff_finiteMoment : ContDiff ℝ ∞ finiteMoment := by
  have hn : ContDiff ℝ ∞ Complex.normSq := by
    have h : Complex.normSq = fun w : ℂ ↦ w.re * w.re + w.im * w.im :=
      funext Complex.normSq_apply
    rw [h]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hden : ContDiff ℝ ∞ (fun w : ℂ ↦ (1 : ℝ) + Complex.normSq w) :=
    contDiff_const.add hn
  have hc : ContDiff ℝ ∞ stereoCoefficient :=
    contDiff_const.mul (hden.inv fun w ↦ by linarith [Complex.normSq_nonneg w])
  exact (hc.smul contDiff_id).prodMk (contDiff_const.sub hc)

/-- The actual defining equation of the rotated trine is smooth in its product chart. -/
theorem contDiff_triangleChartMoment (i : Fin 3) : ContDiff ℝ ∞ (triangleChartMoment i) := by
  have hm : ContDiff ℝ ∞ trineChartMoment :=
    (contDiff_finiteMoment.comp (Complex.conjCLE.contDiff.comp contDiff_fst).neg).neg.add
      ((contDiff_finiteMoment.comp (contDiff_fst.comp contDiff_snd)).add
        (contDiff_finiteMoment.comp (contDiff_snd.comp contDiff_snd)))
  exact hm.comp ((triangleFactorRotation i).restrictScalars ℝ).symm.contDiff

/-- The rotated chart moment cuts out the actual trine level in that product chart. -/
theorem triangleChartMoment_eq_zero_iff (i : Fin 3) (p : TrineComplexCoordinates) :
    triangleChartMoment i p = 0 ↔
      trineMomentCoordinates (riemannTrineToRound ((triangleProductChart i).symm p)) = 0 := by
  obtain ⟨q, rfl⟩ := (triangleFactorRotation i).surjective p
  rw [triangleChartMoment, ContinuousLinearEquiv.symm_apply_apply,
    trineChartMoment_eq_zero_iff, triangleProductChart_symm_rotation]
  change trineMomentCoordinates (riemannTrineToRound (trineComplexChartInverse q)) = 0 ↔ _
  suffices h : trineMomentCoordinates
      (riemannTrineToRound ((rotateTriple^[i.val]) (trineComplexChartInverse q))) =
        trineMomentCoordinates (riemannTrineToRound (trineComplexChartInverse q)) by rw [h]
  fin_cases i
  · rfl
  · exact trineMomentCoordinates_cycle (riemannTrineToRound (trineComplexChartInverse q))
  · exact (trineMomentCoordinates_cycle _).trans
      (trineMomentCoordinates_cycle (riemannTrineToRound (trineComplexChartInverse q)))

/-- The chart tangent of the rotated trine is the image of the original chart tangent. -/
theorem ker_fderiv_triangleChartMoment (i : Fin 3) (p : TrineComplexCoordinates) :
    (fderiv ℝ (triangleChartMoment i) p).ker =
      (trineChartTangent ((triangleFactorRotation i).symm p)).map
        ((triangleFactorRotation i).toLinearEquiv.toLinearMap.restrictScalars ℝ) := by
  let P := (triangleFactorRotation i).restrictScalars ℝ
  have hd : fderiv ℝ (triangleChartMoment i) p =
      (fderiv ℝ trineChartMoment (P.symm p)).comp P.symm.toContinuousLinearMap := by
    exact ((differentiable_trineChartMoment (P.symm p)).hasFDerivAt.comp p
      P.symm.toContinuousLinearMap.hasFDerivAt).fderiv
  ext v
  rw [hd]
  change fderiv ℝ trineChartMoment (P.symm p) (P.symm v) = 0 ↔
    ∃ w, fderiv ℝ trineChartMoment (P.symm p) w = 0 ∧ P w = v
  constructor
  · exact fun hv ↦ ⟨P.symm v, hv, P.apply_symm_apply v⟩
  · rintro ⟨w, hw, rfl⟩
    simpa only [P.symm_apply_apply] using hw

/-- Along the rotated disc boundary the actual chart tangents are exactly the planes used
in the rotated Fredholm theorem. -/
theorem triangleChartTangent_boundary (i : Fin 3) (w : Circle) :
    (fderiv ℝ (triangleChartMoment i) (triangleDiscCoordinates i w)).ker =
      triangleTangentPlanesOf (triangleFactorRotation i) w := by
  rw [ker_fderiv_triangleChartMoment, triangleDiscCoordinates,
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- All three coordinate discs satisfy the actual nonlinear trine boundary equation. -/
theorem triangleChartMoment_boundary (i : Fin 3) (w : Circle) :
    triangleChartMoment i (triangleDiscCoordinates i w) = 0 := by
  rw [triangleChartMoment, triangleDiscCoordinates, ContinuousLinearEquiv.symm_apply_apply,
    trineChartMoment_eq_zero_iff]
  change trineMomentCoordinates (riemannTrineToRound
    (trineComplexChartInverse (0, trineDiscScale * w, -(trineDiscScale * w)))) = 0
  rw [← trineDisc_eq_chartInverse]
  exact trineDisc_boundary w w.norm_coe

/-- The smooth chart equation is a submersion along every rotated disc boundary. -/
theorem surjective_fderiv_triangleChartMoment_boundary (i : Fin 3) (w : Circle) :
    Function.Surjective (fderiv ℝ (triangleChartMoment i) (triangleDiscCoordinates i w)) := by
  obtain ⟨t, ht⟩ := unitToCircle_surjective w
  have ht' : Circle.expLoop t = w := by
    rwa [Circle.expLoop_apply, ← unitToCircle_apply]
  have hs := surjective_fderiv_trineChartMoment_boundary t
  rw [ht'] at hs
  let P := (triangleFactorRotation i).restrictScalars ℝ
  have hd : fderiv ℝ (triangleChartMoment i) (triangleDiscCoordinates i w) =
      (fderiv ℝ trineChartMoment (0, trineDiscScale * w, -(trineDiscScale * w))).comp
        P.symm.toContinuousLinearMap := by
    have h : fderiv ℝ (triangleChartMoment i) (triangleDiscCoordinates i w) =
        (fderiv ℝ trineChartMoment (P.symm (triangleDiscCoordinates i w))).comp
          P.symm.toContinuousLinearMap :=
      ((differentiable_trineChartMoment (P.symm (triangleDiscCoordinates i w))).hasFDerivAt.comp
        (triangleDiscCoordinates i w) P.symm.toContinuousLinearMap.hasFDerivAt).fderiv
    have ha : P.symm (triangleDiscCoordinates i w) =
        (0, trineDiscScale * w, -(trineDiscScale * w)) :=
      (triangleFactorRotation i).symm_apply_apply _
    rwa [ha] at h
  rw [hd]
  exact hs.comp P.symm.surjective

/-- At each boundary point there is a genuine smooth graph chart of the trine level over
its tangent kernel. Its inverse has derivative the canonical tangent inclusion.
Choosing these charts smoothly and uniformly along the boundary is a separate step. -/
theorem exists_triangleBoundary_graphChart (i : Fin 3) (w : Circle) :
    ∃ e : OpenPartialHomeomorph {x | triangleChartMoment i x = 0}
        (fderiv ℝ (triangleChartMoment i) (triangleDiscCoordinates i w)).ker,
      (⟨triangleDiscCoordinates i w, triangleChartMoment_boundary i w⟩ :
        {x | triangleChartMoment i x = 0}) ∈ e.source ∧
      e ⟨triangleDiscCoordinates i w, triangleChartMoment_boundary i w⟩ = 0 ∧
      0 ∈ e.target ∧ ContDiffAt ℝ ∞ (fun k ↦ (e.symm k).1) 0 ∧
      HasStrictFDerivAt (fun k ↦ (e.symm k).1)
        (fderiv ℝ (triangleChartMoment i) (triangleDiscCoordinates i w)).ker.subtypeL 0 := by
  let a := triangleDiscCoordinates i w
  let D := fderiv ℝ (triangleChartMoment i) a
  have hc : ContDiffAt ℝ ∞ (triangleChartMoment i) a :=
    (contDiff_triangleChartMoment i).contDiffAt
  have hd : HasStrictFDerivAt (triangleChartMoment i) D a :=
    hc.hasStrictFDerivAt_fderiv (by simp)
  have hs : D.range = ⊤ :=
    LinearMap.range_eq_top.2 (surjective_fderiv_triangleChartMoment_boundary i w)
  have hk : D.ker.ClosedComplemented := D.ker_closedComplemented_of_finiteDimensional_range
  exact ⟨levelSetChart hd hs hk (triangleChartMoment_boundary i w),
    mem_levelSetChart_source _ _ _ _, levelSetChart_apply_self _ _ _ _,
    mem_levelSetChart_target _ _ _ _, contDiffAt_coe_levelSetChart_symm hd hc hs hk _,
    hasStrictFDerivAt_coe_levelSetChart_symm hd hs hk _⟩

/-- The actual chart-tangent operator at each of `β₁`, `β₂`, and `β₃` is surjective and
Fredholm of real index five. -/
theorem rotatedTriangleChartDbar_regular {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : 2 < p) (i : Fin 3) :
    let Λ (w : Circle) :=
      (fderiv ℝ (triangleChartMoment i) (triangleDiscCoordinates i w)).ker
    (boundaryDbarL hp id Λ).IsFredholm ∧ (boundaryDbarL hp id Λ).index = 5 ∧
      Function.Surjective (boundaryDbarL hp id Λ) := by
  have hΛ : (fun w : Circle ↦
      (fderiv ℝ (triangleChartMoment i) (triangleDiscCoordinates i w)).ker) =
        triangleTangentPlanesOf (triangleFactorRotation i) :=
    funext (triangleChartTangent_boundary i)
  dsimp only
  rw [hΛ]
  exact triangleDiscDbarLOf_isFredholm_index_surjective hp (triangleFactorRotation i)

/-- The real kernel dimension of the actual chart-tangent operator is five. -/
theorem finrank_rotatedTriangleChartDbar_ker {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : 2 < p) (i : Fin 3) :
    Module.finrank ℝ (boundaryDbarL hp id
      (triangleTangentPlanesOf (triangleFactorRotation i))).ker = 5 := by
  obtain ⟨_, hi, hs⟩ :=
    triangleDiscDbarLOf_isFredholm_index_surjective hp (triangleFactorRotation i)
  exact (ContinuousLinearMap.finrank_ker_eq_iff_index_eq _ hs).2 hi

end JainFirst
