module

public import JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
public import JainFirst.Native.StripAnalysis.VariablePrincipalFredholm
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
import all JainFirst.Native.StripSpatialSection
import all JainFirst.Native.StripAnalysis.VariablePrincipalFredholm

/-!
# Fredholm comparison for the actual derivative of the spatial section

The endogenous zeroth-order term is the fibre derivative of the actual
displacement residual. Geometric coefficient equalities identify the
completed nonlinear derivative with the variable-principal parametrix.
-/

public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Analysis JainFirst.Native.StripAnalysis
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ProperSpace E] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {δ : ℝ} {P : Bool → ℝ → Submodule ℝ E}

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (T : SpatialStripTube I (M := M) δ P)

omit [IsManifold I ∞ M] in
/-- The genuine nonlinear derivative is Fredholm at the given common
weight when its actual coefficients admit the stated geometric end frames. -/
theorem spatialSection_fderiv_isFredholm_of_variablePrincipal_at_weight
    (hδ : 0 ≤ δ) (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))
    (hbg : background ∈ boundedCompositionDomain U)
    (c : StripTransverseModel E) (ω₀ : SymplecticForm E)
    (L : Submodule ℝ E) (hL : ω₀.IsLagrangian L)
    (J : Point → AlmostComplexStructure E)
    (hJ : ContDiffOn ℝ ∞ (stripAlmostComplexPrincipal J) Floer.closedStrip)
    (hComp : ∀ z ∈ Floer.closedStrip, ω₀.Compatible (J z))
    (S : Point → E →L[ℝ] E)
    (hPrincipal : ∀ z ∈ Floer.openStrip, G (background z, 0) = stripAlmostComplexPrincipal J z)
    (hZeroth : ∀ z ∈ Floer.openStrip, fderiv ℝ (fun q : E ↦ F (background z, q)) 0 = S z)
    {κ : ℝ} (hκ : 0 < κ)
    (hSd : ∃ C ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip, ‖S z‖ ≤ C * Real.exp (-κ * |z.1|))
    (R : ℝ) (hR : 0 ≤ R)
    (left right : StripTransverseLocalFrame P (stripAlmostComplexPrincipal J) κ)
    (hleft : {z : Point | z.1 < -R} ⊆ left.region)
    (hright : {z : Point | R < z.1} ⊆ right.region)
    (hCoreInv : (stripConstantPrincipal (c.principal 0) δ c.planes 4).IsInvertible)
    (hLeftInv : (stripConstantPrincipal (left.model.principal 0) δ left.model.planes 4).IsInvertible)
    (hRightInv : (stripConstantPrincipal (right.model.principal 0) δ right.model.planes 4).IsInvertible)
    (hBoundary : ∀ (side : Bool) (s : ℝ), |s| ≤ R + 2 →
      ∃ (ι : Type) (_ : Fintype ι) (I : Set ℝ), IsOpen I ∧ s ∈ I ∧
        ∃ q : ℝ → ι → E,
          (∀ i, ContDiffOn ℝ ∞ (fun t ↦ q t i) I) ∧
          (∀ t ∈ I, ω₀.IsLagrangian (P side t)) ∧
          (∀ t ∈ I, Submodule.span ℝ (range (q t)) = P side t)) :
    (fderiv ℝ (T.spatialSection background U hU G F hG hF) 0).IsFredholm := by
  let bg := fiberFeatureBackground (V := E) background
  let U' := U ×ˢ ball (0 : E) T.radius
  let B := fiberHadamardFactor F
  have hbs : ContinuousOn B U' := (T.spatialHadamard_smooth U hU F hF).continuousOn
  have hmem : bg ∈ boundedCompositionDomain U' :=
    fiberFeatureBackground_mem_domain background hbg T.radius_pos
  let g := boundedOpenComposition G U' hG.continuousOn bg
  let b := boundedOpenComposition B U' hbs bg
  have hg (z : Point) : g z = G (background z, 0) := by
    rw [boundedOpenComposition_apply _ _ _ hmem, fiberFeatureBackground_apply]
  have hb (z : Point) : b z = fderiv ℝ (fun q : E ↦ F (background z, q)) 0 := by
    rw [boundedOpenComposition_apply _ _ _ hmem, fiberFeatureBackground_apply]
    exact fiberHadamardFactor_zero F (background z)
  have hJb : ∃ K ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip, ‖stripAlmostComplexPrincipal J z‖ ≤ K := by
    refine ⟨‖g‖, norm_nonneg _, fun z hz ↦ ?_⟩
    rw [← hPrincipal z hz, ← hg z]
    exact g.norm_coe_le_norm z
  have hS : ContinuousOn S Floer.openStrip :=
    b.continuous.continuousOn.congr fun z hz ↦ (hZeroth z hz).symm.trans (hb z).symm
  let coeff := boundedOpenComposition (spatialJetCoefficient G B) U'
    (continuousOn_spatialJetCoefficient hG.continuousOn hbs) bg
  let M := BoundedContinuousFunction.toLpTop ν ℝ coeff
  have hM : ∀ᵐ z ∂ν, ∀ q : E × E × E,
      M z q = q.2.1 + stripAlmostComplexPrincipal J z q.2.2 + S z q.1 := by
    have hopen : MeasurableSet Floer.openStrip := (isOpen_Ioo.preimage continuous_snd).measurableSet
    filter_upwards [BoundedContinuousFunction.coeFn_toLpTop ν (𝕜 := ℝ) coeff, ae_restrict_mem hopen]
      with z hz hstrip
    intro q
    change M z = coeff z at hz
    rw [hz]
    change boundedOpenComposition (spatialJetCoefficient G B) U'
      (continuousOn_spatialJetCoefficient hG.continuousOn hbs) bg z q = _
    have hB : B (background z, 0) = S z :=
      (fiberHadamardFactor_zero F (background z)).trans (hZeroth z hstrip)
    rw [boundedOpenComposition_apply _ _ _ hmem, spatialJetCoefficient_apply,
      fiberFeatureBackground_apply, hPrincipal z hstrip, hB]
  rw [(T.spatialSection_hasFDerivAt_zero background U hU G F hG hF hbg).fderiv]
  change (stripJetOperator δ P 4 M).IsFredholm
  exact isFredholm_stripJetOperator_of_variablePrincipal_form_at_weight δ hδ c ω₀ L hL
    P J S hJ hComp M hM hJb hS hκ hSd R hR left right hleft hright hCoreInv hLeftInv hRightInv hBoundary

end JainFirst.NativeInterface.V2.SpatialStripTube
