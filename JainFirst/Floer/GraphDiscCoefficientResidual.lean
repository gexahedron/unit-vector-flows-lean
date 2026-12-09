module

public import JainFirst.Floer.GraphConstantDiscTube
public import JainFirst.DiscSobolevComposition
import all JainFirst.DiscSobolevComposition
import all JainFirst.Native.CompactDiscWeakCompletion
import all JainFirst.NativeInterface.V2.Decorated

/-!
# A genuine nonlinear coordinate CR residual on the native completion

The two derivative slots are read from the original three-slot Lp jet.
The varying almost-complex coefficient is evaluated on the continuous
Morrey representative and acts by bounded Lp multiplication.  Local
compact-domain superposition proves smoothness on the actual chart
region; no global extension of the geometric coefficient is needed.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "K" => closedBall (0 : ℂ) 1
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P

/-- The first Cartesian derivative slot of the exact native raw jet. -/
def graphDiscDxL (P : ℂ → Submodule ℝ E) : W(P) →L[ℝ] Lp E p μ :=
  (((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))).compLpL p μ).comp
    W(P).subtypeL

/-- The second Cartesian derivative slot of the exact native raw jet. -/
def graphDiscDyL (P : ℂ → Submodule ℝ E) : W(P) →L[ℝ] Lp E p μ :=
  (((ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))).compLpL p μ).comp
    W(P).subtypeL

theorem graphDiscDxL_ae (P : ℂ → Submodule ℝ E) (x : W(P)) :
    graphDiscDxL P x =ᵐ[μ] fun z ↦ (x.val z).2.1 :=
  ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))).coeFn_compLpL x.val

theorem graphDiscDyL_ae (P : ℂ → Submodule ℝ E) (x : W(P)) :
    graphDiscDyL P x =ᵐ[μ] fun z ↦ (x.val z).2.2 :=
  ((ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))).coeFn_compLpL x.val

/-- Totalized coefficient composition; on the geometric region it is
exactly pointwise evaluation of the given coefficient. -/
def graphDiscCoefficientField (A : E → E →L[ℝ] E) (v : C(K, E)) : C(K, E →L[ℝ] E) :=
  ContinuousMap.mkD (fun z ↦ A (v z)) 0

theorem graphDiscCoefficientField_apply {A : E → E →L[ℝ] E} {s : Set E}
    (hA : ContinuousOn A s) (v : C(K, E)) (hv : ∀ z, v z ∈ s) (z : K) :
    graphDiscCoefficientField A v z = A (v z) :=
  ContinuousMap.mkD_apply_of_continuous (hA.comp_continuous v.continuous hv)

/-- The actual nonlinear Cartesian CR expression in the original Lp
target. Its derivatives come from the original source, not a new space. -/
def graphDiscCoefficientResidual (P : ℂ → Submodule ℝ E)
    (V : W(P) →L[ℝ] C(K, E)) (A : E → E →L[ℝ] E) : W(P) → Lp E p μ :=
  fun x ↦ graphDiscDyL P x - compactDiscLpWrite
    (applyFieldL p (graphDiscCoefficientField A (V x)) (compactDiscLpRead (graphDiscDxL P x)))

@[simp] theorem graphDiscCoefficientResidual_zero (P : ℂ → Submodule ℝ E)
    (V : W(P) →L[ℝ] C(K, E)) (A : E → E →L[ℝ] E) :
    graphDiscCoefficientResidual P V A 0 = 0 := by
  simp [graphDiscCoefficientResidual]

/-- Local superposition and bounded multiplication construct the smooth
nonlinear section on any region whose continuous values remain in the
actual finite-dimensional coefficient chart. -/
theorem graphDiscCoefficientResidual_contDiffOn (P : ℂ → Submodule ℝ E)
    (V : W(P) →L[ℝ] C(K, E)) {A : E → E →L[ℝ] E} {s : Set E}
    (hs : IsOpen s) (hA : ContDiffOn ℝ ∞ A s) {U : Set W(P)}
    (hU : ∀ x ∈ U, ∀ z, V x z ∈ s) :
    ContDiffOn ℝ ∞ (graphDiscCoefficientResidual P V A) U := by
  intro x hx
  have hC : ContDiffAt ℝ ∞ (fun x : W(P) ↦ graphDiscCoefficientField A (V x)) x :=
    (ContinuousMap.contDiffAt_mkD_comp ⊤ hs hA (hU x hx) 0).comp x V.contDiff.contDiffAt
  exact ((graphDiscDyL (p := p) P).contDiff.contDiffAt.sub
    (compactDiscLpWrite.contDiff.contDiffAt.comp x
      ((applyFieldL p).contDiff.contDiffAt.comp x hC |>.clm_apply
        (compactDiscLpRead.contDiff.contDiffAt.comp x
          (graphDiscDxL (p := p) P).contDiff.contDiffAt)))).contDiffWithinAt

/-- The constructed completed section reads the represented classical
Cartesian CR expression, with the same coefficient and value reader. -/
theorem graphDiscCoefficientResidual_ae_represented (P : ℂ → Submodule ℝ E)
    (V : W(P) →L[ℝ] C(K, E)) {A : E → E →L[ℝ] E} {s : Set E}
    (hA : ContinuousOn A s) (x : W(P)) (hx : ∀ z, V x z ∈ s)
    (ξ : ℂ → E)
    (hraw : (x.val : ℂ → E × E × E) =ᵐ[μ] surfaceJet compactDiscNorm closedDisc ξ)
    (hread : ∀ z : K, V x z = ξ z) :
    graphDiscCoefficientResidual P V A x =ᵐ[μ] fun z ↦
      fderivWithin ℝ ξ closedDisc z Complex.I - A (ξ z) (fderivWithin ℝ ξ closedDisc z 1) := by
  let B := graphDiscCoefficientField A (V x)
  let v := compactDiscLpRead (graphDiscDxL P x)
  have hfield : applyFieldL p B v =ᵐ[μ] fun z ↦ extendField B z (v z) := by
    rw [compactDiscNorm_measure]
    exact applyFieldL_ae p B v
  have hreadx : v =ᵐ[μ] graphDiscDxL P x :=
    (compactDiscLpRead_ae _).filter_mono
      (Measure.absolutelyContinuous_of_le (le_of_eq compactDiscNorm_measure)).ae_le
  have ho : ∀ᵐ z ∂μ, z ∈ K := by
    unfold surfaceMeasure
    exact (ae_restrict_mem isOpen_ball.measurableSet).mono fun _ hz ↦ ball_subset_closedBall hz
  filter_upwards [Lp.coeFn_sub (graphDiscDyL P x) (compactDiscLpWrite (applyFieldL p B v)),
    compactDiscLpWrite_ae (applyFieldL p B v), hfield, hreadx,
    graphDiscDxL_ae P x, graphDiscDyL_ae P x, hraw, ho] with z hsub hw hf hv hdx hdy hr hz
  change (graphDiscDyL P x - compactDiscLpWrite (applyFieldL p B v)) z = _
  rw [hsub, Pi.sub_apply, hw, hf, hv, hdx, hdy, hr]
  have hb : extendField B z = A (ξ z) := by
    rw [extendField, dite_eq_left hz]
    exact (graphDiscCoefficientField_apply hA (V x) hx ⟨z, hz⟩).trans
      (congrArg A (hread ⟨z, hz⟩))
  simp only [surfaceJet, compactDiscNorm, one_smul, hb]

end JainFirst.NativeInterface.V2
