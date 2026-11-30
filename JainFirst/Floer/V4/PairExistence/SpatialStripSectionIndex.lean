module

public import JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
public import JainFirst.Native.StripAnalysis.CayleyStripIndex
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
import all JainFirst.Native.StripSpatialSection
import all JainFirst.Native.StripAnalysis.VariablePrincipalFredholm

/-!
# Index reduction for the actual derivative of the spatial section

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
/-- The genuine nonlinear derivative and the constant round principal operator
on the same weighted moving-plane domain are Fredholm with equal index. -/
theorem spatialSection_fderiv_index_eq_round_of_compact_compatible_with_round_fredholm
    (hδ : 0 ≤ δ) (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))
    (hbg : background ∈ boundedCompositionDomain U)
    (c : StripTransverseModel E) (ω₀ : SymplecticForm E)
    (L : Submodule ℝ E) (hL : ω₀.IsLagrangian L)
    (J₀ : AlmostComplexStructure E) (h₀ : ω₀.Compatible J₀)
    {K : Type} [TopologicalSpace K] [CompactSpace K]
    (J : C(K, AlmostComplexStructure E)) (hComp : ∀ k, ω₀.Compatible (J k))
    (q : C(Point, K))
    (hJ : ContDiffOn ℝ ∞ (fun z ↦ (J (q z)).toLinearMap.toContinuousLinearMap) Floer.closedStrip)
    (S : Point → E →L[ℝ] E)
    (hPrincipal : ∀ z ∈ Floer.openStrip, G (background z, 0) = (J (q z)).toLinearMap.toContinuousLinearMap)
    (hZeroth : ∀ z ∈ Floer.openStrip, fderiv ℝ (fun q : E ↦ F (background z, q)) 0 = S z)
    {κ : ℝ} (hκ : 0 < κ)
    (hSd : ∃ C ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip, ‖S z‖ ≤ C * Real.exp (-κ * |z.1|))
    (R : ℝ) (hR : 0 ≤ R)
    (left right : StripTransverseLocalFrame P (fun _ ↦ J₀.toLinearMap.toContinuousLinearMap) κ)
    (hleft : {z : Point | z.1 < -R} ⊆ left.region)
    (hright : {z : Point | R < z.1} ⊆ right.region)
    (hfixed : ∀ z ∈ (left.region ∪ right.region) ∩ Floer.closedStrip, J (q z) = J₀)
    (hCoreInv : (stripConstantPrincipal (c.principal 0) δ c.planes 4).IsInvertible)
    (hLeftInv : (stripConstantPrincipal (left.model.principal 0) δ left.model.planes 4).IsInvertible)
    (hRightInv : (stripConstantPrincipal (right.model.principal 0) δ right.model.planes 4).IsInvertible)
    (hBoundary : ∀ (side : Bool) (s : ℝ), |s| ≤ R + 2 →
      ∃ (ι : Type) (_ : Fintype ι) (I : Set ℝ), IsOpen I ∧ s ∈ I ∧
        ∃ q : ℝ → ι → E,
          (∀ i, ContDiffOn ℝ ∞ (fun t ↦ q t i) I) ∧
          (∀ t ∈ I, ω₀.IsLagrangian (P side t)) ∧
          (∀ t ∈ I, Submodule.span ℝ (range (q t)) = P side t)) :
    (fderiv ℝ (T.spatialSection background U hU G F hG hF) 0).IsFredholm ∧
      (fderiv ℝ (T.spatialSection background U hU G F hG hF) 0).index =
        (stripConstantPrincipal J₀.toLinearMap.toContinuousLinearMap δ P 4).index ∧
      (stripConstantPrincipal J₀.toLinearMap.toContinuousLinearMap δ P 4).IsFredholm := by
  let bg := fiberFeatureBackground (V := E) background
  let U' := U ×ˢ ball (0 : E) T.radius
  let B := fiberHadamardFactor F
  have hbs : ContinuousOn B U' := (T.spatialHadamard_smooth U hU F hF).continuousOn
  have hmem : bg ∈ boundedCompositionDomain U' :=
    fiberFeatureBackground_mem_domain background hbg T.radius_pos
  let b := boundedOpenComposition B U' hbs bg
  have hb (z : Point) : b z = fderiv ℝ (fun q : E ↦ F (background z, q)) 0 := by
    rw [boundedOpenComposition_apply _ _ _ hmem, fiberFeatureBackground_apply]
    exact fiberHadamardFactor_zero F (background z)
  let coeff := boundedOpenComposition (spatialJetCoefficient G B) U'
    (continuousOn_spatialJetCoefficient hG.continuousOn hbs) bg
  let M := BoundedContinuousFunction.toLpTop ν ℝ coeff
  have hM : ∀ᵐ z ∂ν, ∀ jet : E × E × E,
      M z jet = jet.2.1 + (J (q z)).toLinearMap.toContinuousLinearMap jet.2.2 + S z jet.1 := by
    have hopen : MeasurableSet Floer.openStrip := (isOpen_Ioo.preimage continuous_snd).measurableSet
    filter_upwards [BoundedContinuousFunction.coeFn_toLpTop ν (𝕜 := ℝ) coeff, ae_restrict_mem hopen]
      with z hz hstrip
    intro jet
    change M z = coeff z at hz
    rw [hz]
    change boundedOpenComposition (spatialJetCoefficient G B) U'
      (continuousOn_spatialJetCoefficient hG.continuousOn hbs) bg z jet = _
    have hB : B (background z, 0) = S z :=
      (fiberHadamardFactor_zero F (background z)).trans (hZeroth z hstrip)
    rw [boundedOpenComposition_apply _ _ _ hmem, spatialJetCoefficient_apply,
      fiberFeatureBackground_apply, hPrincipal z hstrip, hB]
  let a := BoundedContinuousFunction.toLpTop ν ℝ b
  have hopen : MeasurableSet Floer.openStrip := (isOpen_Ioo.preimage continuous_snd).measurableSet
  have ha : ∀ᵐ z ∂ν, a z = S z := by
    filter_upwards [BoundedContinuousFunction.coeFn_toLpTop ν (𝕜 := ℝ) b,
      ae_restrict_mem hopen] with z hz hs
    exact hz.trans ((hb z).trans (hZeroth z hs))
  have hMa : ∀ᵐ z ∂ν, ∀ jet : E × E × E,
      M z jet = jet.2.1 + (J (q z)).toLinearMap.toContinuousLinearMap jet.2.2 + a z jet.1 := by
    filter_upwards [hM, ha] with z hm hz
    intro jet
    rw [hz]
    exact hm jet
  obtain ⟨C, hC, hD⟩ := hSd
  have hDecay : ∀ᵐ z ∂ν, ‖a z‖ ≤ C * Real.exp (-κ * |z.1|) := by
    filter_upwards [ha, ae_restrict_mem hopen] with z hz hs
    rw [hz]
    exact hD z hs
  rw [(T.spatialSection_hasFDerivAt_zero background U hU G F hG hF hbg).fderiv]
  change (stripJetOperator δ P 4 M).IsFredholm ∧
    (stripJetOperator δ P 4 M).index = _ ∧
      (stripConstantPrincipal J₀.toLinearMap.toContinuousLinearMap δ P 4).IsFredholm
  exact fredholm_index_stripJet_of_compact_compatible_with_round_fredholm
    δ hδ c ω₀ J₀ h₀ L hL P J hComp q hJ M a hMa hκ hC hDecay R hR left right hleft hright hfixed
    hCoreInv hLeftInv hRightInv hBoundary

omit [IsManifold I ∞ M] in
/-- The genuine nonlinear derivative has the integer index of the constant
round principal operator on the same weighted moving-plane domain. -/
theorem spatialSection_fderiv_index_eq_round_of_compact_compatible
    (hδ : 0 ≤ δ) (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))
    (hbg : background ∈ boundedCompositionDomain U)
    (c : StripTransverseModel E) (ω₀ : SymplecticForm E)
    (L : Submodule ℝ E) (hL : ω₀.IsLagrangian L)
    (J₀ : AlmostComplexStructure E) (h₀ : ω₀.Compatible J₀)
    {K : Type} [TopologicalSpace K] [CompactSpace K]
    (J : C(K, AlmostComplexStructure E)) (hComp : ∀ k, ω₀.Compatible (J k))
    (q : C(Point, K))
    (hJ : ContDiffOn ℝ ∞ (fun z ↦ (J (q z)).toLinearMap.toContinuousLinearMap) Floer.closedStrip)
    (S : Point → E →L[ℝ] E)
    (hPrincipal : ∀ z ∈ Floer.openStrip, G (background z, 0) = (J (q z)).toLinearMap.toContinuousLinearMap)
    (hZeroth : ∀ z ∈ Floer.openStrip, fderiv ℝ (fun q : E ↦ F (background z, q)) 0 = S z)
    {κ : ℝ} (hκ : 0 < κ)
    (hSd : ∃ C ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip, ‖S z‖ ≤ C * Real.exp (-κ * |z.1|))
    (R : ℝ) (hR : 0 ≤ R)
    (left right : StripTransverseLocalFrame P (fun _ ↦ J₀.toLinearMap.toContinuousLinearMap) κ)
    (hleft : {z : Point | z.1 < -R} ⊆ left.region)
    (hright : {z : Point | R < z.1} ⊆ right.region)
    (hfixed : ∀ z ∈ (left.region ∪ right.region) ∩ Floer.closedStrip, J (q z) = J₀)
    (hCoreInv : (stripConstantPrincipal (c.principal 0) δ c.planes 4).IsInvertible)
    (hLeftInv : (stripConstantPrincipal (left.model.principal 0) δ left.model.planes 4).IsInvertible)
    (hRightInv : (stripConstantPrincipal (right.model.principal 0) δ right.model.planes 4).IsInvertible)
    (hBoundary : ∀ (side : Bool) (s : ℝ), |s| ≤ R + 2 →
      ∃ (ι : Type) (_ : Fintype ι) (I : Set ℝ), IsOpen I ∧ s ∈ I ∧
        ∃ q : ℝ → ι → E,
          (∀ i, ContDiffOn ℝ ∞ (fun t ↦ q t i) I) ∧
          (∀ t ∈ I, ω₀.IsLagrangian (P side t)) ∧
          (∀ t ∈ I, Submodule.span ℝ (range (q t)) = P side t)) :
    (fderiv ℝ (T.spatialSection background U hU G F hG hF) 0).IsFredholm ∧
      (fderiv ℝ (T.spatialSection background U hU G F hG hF) 0).index =
        (stripConstantPrincipal J₀.toLinearMap.toContinuousLinearMap δ P 4).index := by
  have h := T.spatialSection_fderiv_index_eq_round_of_compact_compatible_with_round_fredholm
    hδ background U hU G F hG hF hbg c ω₀ L hL J₀ h₀ J hComp q hJ S hPrincipal hZeroth hκ hSd
    R hR left right hleft hright hfixed hCoreInv hLeftInv hRightInv hBoundary
  exact ⟨h.1, h.2.1⟩

end JainFirst.NativeInterface.V2.SpatialStripTube
