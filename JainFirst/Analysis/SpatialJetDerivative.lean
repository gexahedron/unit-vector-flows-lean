module

public import JainFirst.Analysis.BoundedOpenCompositionDerivative
public import JainFirst.Analysis.RelativeJetSection
import all JainFirst.Analysis.RelativeJetSection
import all JainFirst.Analysis.SpatialJetSection
import all TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import all TauCeti.MeasureTheory.Function.Lp.BoundedContinuous

/-! The actual derivative of the spatial section at every admissible state. -/

public noncomputable section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false

variable {α Z V X : Type} [TopologicalSpace α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure α}

variable (background : α →ᵇ Z) (R : X →L[ℝ] (α →ᵇ Z))
  (Ds Dt D0 : X →L[ℝ] Lp V p μ)

/-- The full derivative includes variation of both spatial coefficient
fields. All five terms act on the original weighted jet readers. -/
theorem exists_hasFDerivAt_spatialJetSection
    {G B : Z → V →L[ℝ] V} {U : Set Z} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hB : ContDiffOn ℝ ∞ B U)
    (x : X) (hx : x ∈ spatialJetRegion background R U) :
    ∃ L : X →L[ℝ] Lp V p μ,
      HasFDerivAt
        (spatialJetSection background R Ds Dt D0 G B U hG.continuousOn hB.continuousOn)
        L x ∧ ∀ v : X, L v =ᵐ[μ] fun z ↦
          Ds v z + G (background z + R x z) (Dt v z) +
            fderiv ℝ G (background z + R x z) (R v z) (Dt x z) +
            B (background z + R x z) (D0 v z) +
            fderiv ℝ B (background z + R x z) (R v z) (D0 x z) := by
  let f := background + R x
  obtain ⟨Φ, hΦ, hDΦ⟩ := hasFDerivAt_boundedOpenComposition hU hG f hx
  obtain ⟨Ψ, hΨ, hDΨ⟩ := hasFDerivAt_boundedOpenComposition hU hB f hx
  let M : (α →ᵇ (V →L[ℝ] V)) →L[ℝ] (Lp V p μ →L[ℝ] Lp V p μ) :=
    (Lp.operatorMultiplication (𝕜 := ℝ) (μ := μ) p).comp
      (BoundedContinuousFunction.toLpTop μ ℝ)
  let A := openFeatureMultiplier (p := p) (μ := μ) G U hG.continuousOn f
  let C := openFeatureMultiplier (p := p) (μ := μ) B U hB.continuousOn f
  let DA := M.comp ((BoundedContinuousFunction.applyCLM Φ).comp R)
  let DC := M.comp ((BoundedContinuousFunction.applyCLM Ψ).comp R)
  have hr : HasFDerivAt (fun y : X ↦ background + R y) R x :=
    R.hasFDerivAt.const_add background
  have hA : HasFDerivAt
      (fun y : X ↦ openFeatureMultiplier G U hG.continuousOn (background + R y)) DA x := by
    simpa only [DA, M, openFeatureMultiplier, Function.comp_def,
      ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_apply] using
      (ContinuousLinearMap.hasFDerivAt M).comp x (hDΦ.comp x hr)
  have hC : HasFDerivAt
      (fun y : X ↦ openFeatureMultiplier B U hB.continuousOn (background + R y)) DC x := by
    simpa only [DC, M, openFeatureMultiplier, Function.comp_def,
      ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_apply] using
      (ContinuousLinearMap.hasFDerivAt M).comp x (hDΨ.comp x hr)
  let L₁ := A.comp Dt + DA.flip (Dt x)
  let L₂ := C.comp D0 + DC.flip (D0 x)
  have hD : HasFDerivAt
      (spatialJetSection background R Ds Dt D0 G B U hG.continuousOn hB.continuousOn)
      (Ds + L₁ + L₂) x :=
    (Ds.hasFDerivAt.add (hA.clm_apply Dt.hasFDerivAt)).add
      (hC.clm_apply D0.hasFDerivAt)
  refine ⟨Ds + L₁ + L₂, hD, fun v ↦ ?_⟩
  have h₁ : L₁ v =ᵐ[μ] fun z ↦
      G (f z) (Dt v z) + fderiv ℝ G (f z) (R v z) (Dt x z) := by
    filter_upwards [openFeatureMultiplier_ae G U hG.continuousOn hx (Dt v),
      applyWeightedCoefficient_ae (Dt x) (BoundedContinuousFunction.applyCLM Φ (R v)),
      Lp.coeFn_add (A (Dt v)) (DA v (Dt x))] with z hg hd hs
    change (A (Dt v) + DA v (Dt x)) z = _
    rw [hs, Pi.add_apply, show A (Dt v) z = _ from hg,
      show DA v (Dt x) z = _ from hd,
      BoundedContinuousFunction.applyCLM_apply, hΦ]
  have h₂ : L₂ v =ᵐ[μ] fun z ↦
      B (f z) (D0 v z) + fderiv ℝ B (f z) (R v z) (D0 x z) := by
    filter_upwards [openFeatureMultiplier_ae B U hB.continuousOn hx (D0 v),
      applyWeightedCoefficient_ae (D0 x) (BoundedContinuousFunction.applyCLM Ψ (R v)),
      Lp.coeFn_add (C (D0 v)) (DC v (D0 x))] with z hb hd hs
    change (C (D0 v) + DC v (D0 x)) z = _
    rw [hs, Pi.add_apply, show C (D0 v) z = _ from hb,
      show DC v (D0 x) z = _ from hd,
      BoundedContinuousFunction.applyCLM_apply, hΨ]
  filter_upwards [h₁, h₂, Lp.coeFn_add (Ds v) (L₁ v),
    Lp.coeFn_add (Ds v + L₁ v) (L₂ v)] with z h₁ h₂ hs ht
  change (Ds v + L₁ v + L₂ v) z = _
  rw [ht, Pi.add_apply, hs, Pi.add_apply, h₁, h₂]
  simp only [f, add_apply, add_assoc]

/-- The unique Banach derivative has the literal coefficient-derivative
formula at arbitrary states, including nonzero zeros of a relative section. -/
theorem fderiv_spatialJetSection_ae
    {G B : Z → V →L[ℝ] V} {U : Set Z} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hB : ContDiffOn ℝ ∞ B U)
    (x : X) (hx : x ∈ spatialJetRegion background R U) (v : X) :
    fderiv ℝ
      (spatialJetSection background R Ds Dt D0 G B U hG.continuousOn hB.continuousOn)
      x v =ᵐ[μ] fun z ↦
        Ds v z + G (background z + R x z) (Dt v z) +
          fderiv ℝ G (background z + R x z) (R v z) (Dt x z) +
          B (background z + R x z) (D0 v z) +
          fderiv ℝ B (background z + R x z) (R v z) (D0 x z) := by
  obtain ⟨L, hL, hformula⟩ :=
    exists_hasFDerivAt_spatialJetSection background R Ds Dt D0 hU hG hB x hx
  rw [hL.fderiv]
  exact hformula v

end JainFirst.Analysis
