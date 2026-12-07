module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySelectedEquation
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryOperatorProduct
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryCoefficientAssembly

/-! On each actual exterior plateau the coefficient comparison is exact
in the fixed aligned frame. The only defect left at the operator level,
before a partition cutoff, is the difference of the original smooth
weight slope and the true signed exterior slope. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5100000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "Wide" => Set.prod (Ioo (-2 : ℝ) 2) (Ioo (0 : ℝ) 1)
local notation "Band" => Set.prod (Icc (-(7/4) : ℝ) (7/4)) (Icc (0 : ℝ) 1)
local instance exteriorSymbolFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u₀ v₀ : C(Square,M)}
  {Fr₀ : CobordismFixedBoundaryAmbientFrame i u₀} {Fr₁ : CobordismFixedBoundaryAmbientFrame i v₀}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ} {PL PR : Bool → ℝ → Submodule ℝ E}
  {T₀ : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ Fr₀.matrix}
  {T₁ : CobordismFixedBoundaryCompactTube i j₀ j₁ v₀ Fr₁.matrix}
  (C₀ : CobordismFixedBoundarySpatialSectionData A T₀ δ PL)
  (C₁ : CobordismFixedBoundarySpatialSectionData A T₁ δ PR)




local notation "Jet" => E × E × E
local notation "Symbol" => Lp (Jet →L[ℝ] E) ∞ ν
local notation "Endo" => E →L[ℝ] E
local notation "Jets" => CobordismFixedBoundarySpatialJets E W

omit [I.Boundaryless] [BoundarylessManifold I M] in
/-- The selected exterior is just its own original centre symbol written
through the original fixed alignment. The fderiv of the real displaced
residual, not of a surrogate zeroth coefficient, gives the value slot. -/
theorem exteriorCentreSymbol_exact
    (e : E ≃L[ℝ] E) (ℓ : ℝ) (A₁ : Symbol) (U : Set Point)
    (hA : ∀ᵐ z ∂ν, z ∈ U → ∀ j : Jet, A₁ z j = j.2.1 +
      exteriorPrincipal e C₀.principal (shiftedCoefficientBackground C₀.background ℓ z,0) j.2.2 +
      fderiv ℝ (fun x : E ↦ exteriorZeroth e C₀.zerothResidual
        (shiftedCoefficientBackground C₀.background ℓ z,x)) 0 j.1) :
    ∀ᵐ z ∂ν, z ∈ U →
      (A₁ z).comp (stripFibreJetField (fun _ : Point ↦ e.symm.toContinuousLinearMap) z) =
        e.symm.toContinuousLinearMap.comp (C₀.centreSymbol (z+(ℓ,0))) := by
  let _ : FiniteDimensional ℝ (E →L[ℝ] W) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ (Point →L[ℝ] CobordismFixedBoundaryFeatures E W) := ContinuousLinearMap.finiteDimensional
  let _ : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  have hC := (measurePreserving_nativeStripShift ℓ).quasiMeasurePreserving.tendsto_ae.eventually
    C₀.centreSymbol_ae
  filter_upwards [hA,hC] with z hAz hCz hz
  let g := C₀.background (z+(ℓ,0))
  let F : E → E := fun v ↦ C₀.zerothResidual (g,v)
  have hg : g ∈ C₀.U := C₀.background_mem (subset_closure (mem_range_self (z+(ℓ,0))))
  have hF : DifferentiableAt ℝ F 0 := by
    have h := (C₀.zerothResidual_smooth (g,0) ⟨hg,mem_ball_self C₀.S.radius_pos⟩).contDiffAt
      ((C₀.U_open.prod isOpen_ball).mem_nhds ⟨hg,mem_ball_self C₀.S.radius_pos⟩)
    exact (h.differentiableAt (by simp)).comp 0
      ((differentiableAt_const (c := g)).prodMk differentiableAt_id)
  have hA0 : HasFDerivAt F (fderiv ℝ F 0) (e (0 : E)) := by
    simpa only [map_zero] using hF.hasFDerivAt
  have hF' := (e.symm.toContinuousLinearMap.hasFDerivAt).comp 0
    (hA0.comp 0 e.toContinuousLinearMap.hasFDerivAt)
  have hK : fderiv ℝ (fun x : E ↦ exteriorZeroth e C₀.zerothResidual
        (shiftedCoefficientBackground C₀.background ℓ z,x)) 0 =
      e.symm.toContinuousLinearMap.comp ((fderiv ℝ F 0).comp e.toContinuousLinearMap) := by
    exact hF'.fderiv
  apply ContinuousLinearMap.ext
  intro j
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,stripFibreJetField_apply,
    fderiv_fun_const,hAz hz,hCz,hK]
  simp only [shiftedCoefficientBackground_apply,exteriorPrincipal,
    ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,Pi.zero_apply,zero_apply,
    add_zero,ContinuousLinearEquiv.apply_symm_apply,map_zero,map_add,F,g]

/-- On a true original exterior patch, the smooth weight conjugate and
the shifted literal directional section differ in the value coefficient
alone. The fixed alignment has no derivative commutator. -/
theorem exteriorCentreSymbol_weightedSlope_exact
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃L[ℝ] E) (A N : Lp (E × E × E →L[ℝ] E) ∞ ν) (U : Set Point) (δ b ℓ : ℝ)
    (hA : ∀ᵐ z ∂ν, z ∈ U →
      (A z).comp (stripFibreJetField (fun _ : Point ↦ e.symm.toContinuousLinearMap) z) =
        e.symm.toContinuousLinearMap.comp (N (z+(ℓ,0)))) :
    ∀ᵐ z ∂ν, z ∈ U →
      (stripSmoothWeightSpliceSymbol A δ z).comp
          (stripFibreJetField (fun _ : Point ↦ e.symm.toContinuousLinearMap) z) -
        e.symm.toContinuousLinearMap.comp (stripDirectionalSymbol N b (z+(ℓ,0))) =
      (b-stripWeightLogDerivative δ z.1) •
        (e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ E (E × E))) := by
  have hN := (measurePreserving_nativeStripShift ℓ).quasiMeasurePreserving.tendsto_ae.eventually
    (stripDirectionalSymbol_ae N b)
  filter_upwards [hA,stripSmoothWeightSpliceSymbol_ae A δ,hN] with z hAz hSmooth hDir hz
  apply ContinuousLinearMap.ext
  intro j
  have hbase := DFunLike.congr_fun (hAz hz) j
  simp only [ContinuousLinearMap.comp_apply] at hbase
  rw [sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    hSmooth,hDir,hbase,map_sub,map_smul,smul_apply,
    ContinuousLinearMap.comp_apply]
  have hV : (stripFibreJetField (fun _ : Point ↦ e.symm.toContinuousLinearMap) z j).1 =
      e.symm.toContinuousLinearMap j.1 := rfl
  rw [hV]
  change _ = (b-stripWeightLogDerivative δ z.1) • e.symm.toContinuousLinearMap j.1
  rw [sub_smul]
  abel

/-- This actual exterior defect is uniform on the far patch whose scaled
coordinate keeps it outside the smooth transition at the same weight. -/
theorem norm_exteriorCentreSymbol_weightedSlope_le
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃L[ℝ] E) (A N : Lp (E × E × E →L[ℝ] E) ∞ ν) (U : Set Point) {δ R : ℝ}
    (b ℓ : ℝ) (hδ : 0 ≤ δ) (hR : 0 < R)
    (hDist : ∀ z ∈ U, R/16 ≤ |z.1| ∧ b = if 0 ≤ z.1 then δ else -δ)
    (hA : ∀ᵐ z ∂ν, z ∈ U →
      (A z).comp (stripFibreJetField (fun _ : Point ↦ e.symm.toContinuousLinearMap) z) =
        e.symm.toContinuousLinearMap.comp (N (z+(ℓ,0)))) :
    ∀ᵐ z ∂ν, z ∈ U →
      ‖(stripSmoothWeightSpliceSymbol A δ z).comp
          (stripFibreJetField (fun _ : Point ↦ e.symm.toContinuousLinearMap) z) -
        e.symm.toContinuousLinearMap.comp (stripDirectionalSymbol N b (z+(ℓ,0)))‖ ≤
      (δ/(R/16)^2)*‖e.symm.toContinuousLinearMap‖ := by
  filter_upwards [exteriorCentreSymbol_weightedSlope_exact e A N U δ b ℓ hA] with z hz hU
  obtain ⟨hd,hb⟩ := hDist z hU
  rw [hz hU,norm_smul,Real.norm_eq_abs,hb]
  have hn : ‖e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ E (E × E))‖ ≤
      ‖e.symm.toContinuousLinearMap‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _))
  exact mul_le_mul (OperatorProduct.exterior_logSlope_defect_le hδ hR hd) hn
    (norm_nonneg _) (div_nonneg hδ (sq_nonneg _))


omit [I.Boundaryless] [BoundarylessManifold I M] in
/-- The two far-piece comparisons above are realized by the literal
bounded coefficient of the selected assembled equation. Outside the
fixed seam, differentiating the assembled residual is exactly
differentiating the original shifted component residual in its own
constant aligned frame. -/
theorem literalAssembly_exteriorCentreSymbols_exact
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (eL eR : E ≃L[ℝ] E) (ℓ : ℝ) (M₀ : Symbol)
    (m : Point →ᵇ Z) (G : Z × E → Endo) (F : Z × E → E)
    (hM : ∀ᵐ z ∂ν, ∀ j : Jet,
      let l := shiftedCoefficientBackground C₀.background ℓ
      let r := shiftedCoefficientBackground C₁.background (-ℓ)
      M₀ z j = j.2.1 +
        literalPiecewiseCoefficient l m r (exteriorPrincipal eL C₀.principal) G
          (exteriorPrincipal eR C₁.principal) z 0 j.2.2 +
        fderiv ℝ (literalPiecewiseCoefficient l m r (exteriorZeroth eL C₀.zerothResidual) F
          (exteriorZeroth eR C₁.zerothResidual) z) 0 j.1) :
    (∀ᵐ z ∂ν, z.1 < -1 →
      (M₀ z).comp (stripFibreJetField (fun _ : Point ↦ eL.symm.toContinuousLinearMap) z) =
        eL.symm.toContinuousLinearMap.comp (C₀.centreSymbol (z+(ℓ,0)))) ∧
    (∀ᵐ z ∂ν, 1 < z.1 →
      (M₀ z).comp (stripFibreJetField (fun _ : Point ↦ eR.symm.toContinuousLinearMap) z) =
        eR.symm.toContinuousLinearMap.comp (C₁.centreSymbol (z+(-ℓ,0)))) := by
  refine ⟨exteriorCentreSymbol_exact C₀ eL ℓ M₀ {z | z.1 < -1} ?_,
    exteriorCentreSymbol_exact C₁ eR (-ℓ) M₀ {z | 1 < z.1} ?_⟩
  · filter_upwards [hM] with z hA hz j
    have hl : z.1 < -1 := hz
    have hFun : literalPiecewiseCoefficient (shiftedCoefficientBackground C₀.background ℓ) m
        (shiftedCoefficientBackground C₁.background (-ℓ)) (exteriorZeroth eL C₀.zerothResidual) F
        (exteriorZeroth eR C₁.zerothResidual) z =
        (fun x ↦ exteriorZeroth eL C₀.zerothResidual (shiftedCoefficientBackground C₀.background ℓ z,x)) := by
      funext x
      simp only [literalPiecewiseCoefficient,ite_eq_left hl]
    simpa only [hFun,literalPiecewiseCoefficient,ite_eq_left hl] using hA j
  · filter_upwards [hM] with z hA hz j
    have hr : 1 < z.1 := hz
    have hl : ¬ z.1 < -1 := by linarith
    have hFun : literalPiecewiseCoefficient (shiftedCoefficientBackground C₀.background ℓ) m
        (shiftedCoefficientBackground C₁.background (-ℓ)) (exteriorZeroth eL C₀.zerothResidual) F
        (exteriorZeroth eR C₁.zerothResidual) z =
        (fun x ↦ exteriorZeroth eR C₁.zerothResidual (shiftedCoefficientBackground C₁.background (-ℓ) z,x)) := by
      funext x
      simp only [literalPiecewiseCoefficient,ite_eq_right hl,ite_eq_left hr]
    simpa only [hFun,literalPiecewiseCoefficient,ite_eq_right hl,ite_eq_left hr] using hA j

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exteriorCentreSymbol_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exteriorCentreSymbol_exact

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.norm_exteriorCentreSymbol_weightedSlope_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.norm_exteriorCentreSymbol_weightedSlope_le

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.literalAssembly_exteriorCentreSymbols_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.literalAssembly_exteriorCentreSymbols_exact
