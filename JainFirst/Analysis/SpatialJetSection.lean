module

public import JainFirst.Analysis.BoundedOpenComposition
public import JainFirst.Analysis.AutonomousJetSection
import all TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import all TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import all Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Nonlinear completed sections with spatially varying coefficients

The actual background features vary along the strip. Smooth coefficients need
only be defined near the compact closure of their range. The section uses the
three bounded raw jet readers, and its genuine derivative at zero is the
variable-coefficient first-order operator obtained by freezing those features.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology BoundedContinuousFunction

namespace JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false

variable {α Z V X : Type*} [TopologicalSpace α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure α}

variable (G : Z → V →L[ℝ] V) (U : Set Z) (hG : ContinuousOn G U)

/-- The actual coefficient field acts on an Lp class by bounded multiplication. -/
def openFeatureMultiplier (f : α →ᵇ Z) : Lp V p μ →L[ℝ] Lp V p μ :=
  Lp.operatorMultiplication p
    (BoundedContinuousFunction.toLpTop μ ℝ (boundedOpenComposition G U hG f))

omit [NormedSpace ℝ Z] in
theorem openFeatureMultiplier_ae {f : α →ᵇ Z} (hf : f ∈ boundedCompositionDomain U)
    (v : Lp V p μ) :
    openFeatureMultiplier G U hG f v =ᵐ[μ] fun z ↦ G (f z) (v z) := by
  filter_upwards [Lp.operatorMultiplication_ae
    (BoundedContinuousFunction.toLpTop μ ℝ (boundedOpenComposition G U hG f)) v,
    BoundedContinuousFunction.coeFn_toLpTop μ (𝕜 := ℝ)
      (boundedOpenComposition G U hG f)] with z hmul hcoeff
  exact hmul.trans (by rw [hcoeff, boundedOpenComposition_apply G U hG hf])

variable {G U}

theorem contDiffOn_openFeatureMultiplier (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) :
    ContDiffOn ℝ ∞ (openFeatureMultiplier (p := p) (μ := μ) (α := α) G U hG.continuousOn)
      (boundedCompositionDomain U) :=
  (Lp.operatorMultiplication (𝕜 := ℝ) (μ := μ) (E := V) (F := V) p).contDiff.comp_contDiffOn
    ((BoundedContinuousFunction.toLpTop (E := V →L[ℝ] V) μ ℝ).contDiff.comp_contDiffOn
      (contDiffOn_boundedOpenComposition hU hG))

variable (background : α →ᵇ Z) (R : X →L[ℝ] BoundedContinuousFunction α Z)
  (Ds Dt D0 : X →L[ℝ] Lp V p μ)

/-- The actual admissible set for perturbations of the background feature field. -/
def spatialJetRegion (U : Set Z) : Set X :=
  (fun x ↦ background + R x) ⁻¹' boundedCompositionDomain U

omit [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] in
theorem isOpen_spatialJetRegion (hU : IsOpen U) : IsOpen (spatialJetRegion background R U) :=
  (isOpen_boundedCompositionDomain hU).preimage (continuous_const.add R.continuous)

omit [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] [ProperSpace Z] in
theorem zero_mem_spatialJetRegion (hb : background ∈ boundedCompositionDomain U) :
    (0 : X) ∈ spatialJetRegion background R U := by
  simpa only [spatialJetRegion, mem_preimage, map_zero, add_zero] using hb

variable (G B : Z → V →L[ℝ] V) (U : Set Z)
  (hG : ContinuousOn G U) (hB : ContinuousOn B U)

/-- A spatially varying nonlinear section on the original completed jet norm. -/
def spatialJetSection (x : X) : Lp V p μ :=
  Ds x + openFeatureMultiplier G U hG (background + R x) (Dt x) +
    openFeatureMultiplier B U hB (background + R x) (D0 x)

theorem spatialJetSection_ae (x : X) (hx : x ∈ spatialJetRegion background R U) :
    spatialJetSection background R Ds Dt D0 G B U hG hB x =ᵐ[μ] fun z ↦
      Ds x z + G (background z + R x z) (Dt x z) + B (background z + R x z) (D0 x z) := by
  filter_upwards [Lp.coeFn_add (Ds x + openFeatureMultiplier G U hG (background + R x) (Dt x))
      (openFeatureMultiplier B U hB (background + R x) (D0 x)),
    Lp.coeFn_add (Ds x) (openFeatureMultiplier G U hG (background + R x) (Dt x)),
    openFeatureMultiplier_ae G U hG hx (Dt x),
    openFeatureMultiplier_ae B U hB hx (D0 x)] with z hsum hfirst hprincipal hzero
  change (Ds x + openFeatureMultiplier G U hG (background + R x) (Dt x) +
    openFeatureMultiplier B U hB (background + R x) (D0 x)) z = _
  rw [hsum, Pi.add_apply, hfirst, Pi.add_apply, hprincipal, hzero]
  rfl

@[simp]
theorem spatialJetSection_zero : spatialJetSection background R Ds Dt D0 G B U hG hB 0 = 0 := by
  simp [spatialJetSection]

variable {G B U}

/-- All orders of smoothness with the actual spatial coefficient fields. -/
theorem contDiffOn_spatialJetSection (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hB : ContDiffOn ℝ ∞ B U) :
    ContDiffOn ℝ ∞
      (spatialJetSection background R Ds Dt D0 G B U hG.continuousOn hB.continuousOn)
      (spatialJetRegion background R U) := by
  have hread : ContDiff ℝ ∞ (fun x : X ↦ background + R x) := contDiff_const.add R.contDiff
  have hA : ContDiffOn ℝ ∞
      (fun x : X ↦ openFeatureMultiplier (p := p) (μ := μ) G U hG.continuousOn (background + R x))
      (spatialJetRegion background R U) := (contDiffOn_openFeatureMultiplier hU hG).comp
    hread.contDiffOn (fun _ hx ↦ hx)
  have hC : ContDiffOn ℝ ∞
      (fun x : X ↦ openFeatureMultiplier (p := p) (μ := μ) B U hB.continuousOn (background + R x))
      (spatialJetRegion background R U) := (contDiffOn_openFeatureMultiplier hU hB).comp
    hread.contDiffOn (fun _ hx ↦ hx)
  exact (Ds.contDiff.contDiffOn.add (hA.clm_apply Dt.contDiff.contDiffOn)).add
    (hC.clm_apply D0.contDiff.contDiffOn)

/-- The genuine derivative is the existing raw readers with the actual
background coefficient fields, including the zeroth-order term. -/
theorem hasFDerivAt_spatialJetSection_zero (hU : IsOpen U)
    (hb : background ∈ boundedCompositionDomain U)
    (hG : ContDiffOn ℝ ∞ G U) (hB : ContDiffOn ℝ ∞ B U) :
    HasFDerivAt
      (spatialJetSection background R Ds Dt D0 G B U hG.continuousOn hB.continuousOn)
      (Ds + (openFeatureMultiplier G U hG.continuousOn background).comp Dt +
        (openFeatureMultiplier B U hB.continuousOn background).comp D0) 0 := by
  let A : X → Lp V p μ →L[ℝ] Lp V p μ := fun x ↦
    openFeatureMultiplier G U hG.continuousOn (background + R x)
  let C : X → Lp V p μ →L[ℝ] Lp V p μ := fun x ↦
    openFeatureMultiplier B U hB.continuousOn (background + R x)
  have hread : ContDiff ℝ ∞ (fun x : X ↦ background + R x) := contDiff_const.add R.contDiff
  have hN : spatialJetRegion background R U ∈ 𝓝 (0 : X) :=
    (isOpen_spatialJetRegion background R hU).mem_nhds (zero_mem_spatialJetRegion background R hb)
  have hA : ContDiffOn ℝ ∞ A (spatialJetRegion background R U) :=
    (contDiffOn_openFeatureMultiplier hU hG).comp hread.contDiffOn (fun _ hx ↦ hx)
  have hC : ContDiffOn ℝ ∞ C (spatialJetRegion background R U) :=
    (contDiffOn_openFeatureMultiplier hU hB).comp hread.contDiffOn (fun _ hx ↦ hx)
  have hA0 := (hA.contDiffAt hN).differentiableAt (by simp)
  have hC0 := (hC.contDiffAt hN).differentiableAt (by simp)
  have h := ((Ds.hasFDerivAt (x := (0 : X))).add
    (hA0.hasFDerivAt.clm_apply (Dt.hasFDerivAt (x := (0 : X))))).add
    (hC0.hasFDerivAt.clm_apply (D0.hasFDerivAt (x := (0 : X))))
  change HasFDerivAt (fun x : X ↦ Ds x + A x (Dt x) + C x (D0 x)) _ 0
  convert h using 1
  simp only [A, C, map_zero, add_zero]

end JainFirst.Analysis
