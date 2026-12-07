module

public import JainFirst.Unconditional.ContinuationData.PerturbationCore
public import JainFirst.Pairwise.HamiltonianImageContinuationPerturbCurvature
public import JainFirst.Floer.StripOrbitEnergy
import TauCeti.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import all JainFirst.Floer.ContinuationCore

/-!
# Curvature integrals on the original continuation strip

These are analytic identities for the actual Hamiltonian and its literal
longitudinal derivative. Translation moves the source argument to the same
continuous map, without changing its target window or the strip measure.
The admissible-family estimate also bounds the pure perturbing Hamiltonian,
with the original native subtraction convention.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationCurvature

open JainFirst.Analysis JainFirst.Floer JainFirst.Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "R2" => ℝ × ℝ
local notation "Λ" => HilbertParameters

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

omit [IsManifold I ∞ M] in
/-- Source smoothness of a native continuation Hamiltonian at a fixed target. -/
theorem hamiltonian_differentiable_source (K : ContinuationHamiltonian I M)
    (z : R2) (x : M) : DifferentiableAt ℝ (fun w : R2 ↦ K (w, x)) z :=
  ((K.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable
    (by simp)).differentiableAt

/-- The native curvature is the derivative in the original infinite coordinate. -/
theorem curvature_eq_longitudinal_deriv (D : ContinuationData form)
    (s t : ℝ) (x : M) :
    D.curvature (s, t) x = deriv (fun r : ℝ ↦ D.hamiltonian ((r, t), x)) s := by
  unfold ContinuationData.curvature
  exact TauCeti.fderiv_apply_mk_one_zero (hamiltonian_differentiable_source _ _ _)

/-- The actual native curvature certifies the scalar longitudinal derivative. -/
theorem hasDerivAt_hamiltonian_length (D : ContinuationData form)
    (s t : ℝ) (x : M) :
    HasDerivAt (fun r : ℝ ↦ D.hamiltonian ((r, t), x)) (D.curvature (s, t) x) s := by
  rw [curvature_eq_longitudinal_deriv]
  have h : ContDiff ℝ ∞ (fun r : ℝ ↦ D.hamiltonian ((r, t), x)) :=
    (D.hamiltonian.contMDiff.comp
      ((contDiff_id.prodMk contDiff_const).contMDiff.prodMk contMDiff_const)).contDiff
  exact (h.differentiable (by simp) s).hasDerivAt

/-- Cylindrical ends make curvature integrable along any continuous map.
No equation, finite energy or target compactness premise is needed. -/
theorem curvature_integrable_of_continuous_map (D : ContinuationData form)
    {R : ℝ} {Hm Hp : ℝ → M → ℝ} (hD : D.CylindricalEnds R Hm Hp)
    (v : R2 → M) (hv : Continuous v) :
    IntegrableOn (fun z ↦ D.curvature z (v z)) openStrip := by
  let F (z : R2) := D.curvature z (v z)
  let B : Set R2 := Icc (-R) R ×ˢ Ioo (0 : ℝ) 1
  have hc : Continuous F := D.continuous_curvature.comp (continuous_id.prodMk hv)
  have hI : IntegrableOn F B := (hc.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono subset_rfl Ioo_subset_Icc_self)
  have hB : MeasurableSet B := measurableSet_Icc.prod measurableSet_Ioo
  have hS : MeasurableSet openStrip := (isOpen_Ioo.preimage continuous_snd).measurableSet
  have hO : IntegrableOn F (openStrip \ B) := integrableOn_zero.congr_fun
    (fun z hz ↦ (hD.curvature_eq_zero (fun hh ↦ hz.2 ⟨hh, hz.1⟩) (v z)).symm)
    (hS.diff hB)
  exact (hI.union hO).mono_set (fun z hz ↦ by
    by_cases h : z ∈ B
    · exact Or.inl h
    · exact Or.inr ⟨hz, h⟩)

/-- A translated curvature profile is integrated against the same shifted map.
The target point is not frozen or replaced. -/
theorem integral_abs_curvature_translate (D : ContinuationData form)
    (r : ℝ) (v : R2 → M) :
    (∫ z in openStrip, |D.curvature (z + (r, 0)) (v z)|) =
      ∫ z in openStrip, |D.curvature z (v (z - (r, 0)))| := by
  let f : R2 → ℝ := fun z ↦ |D.curvature z (v (z - (r, 0)))|
  simpa only [f, add_sub_cancel_right] using
    (measurePreserving_stripTranslate r).integral_comp
      (Homeomorph.addRight ((r, 0) : R2)).measurableEmbedding f

/-- The same translated curvature remains integrable. -/
theorem integrable_curvature_translate (D : ContinuationData form)
    {R : ℝ} {Hm Hp : ℝ → M → ℝ} (hD : D.CylindricalEnds R Hm Hp)
    (r : ℝ) (v : R2 → M) (hv : Continuous v) :
    IntegrableOn (fun z ↦ D.curvature (z + (r, 0)) (v z)) openStrip := by
  have hI := curvature_integrable_of_continuous_map D hD
    (fun z ↦ v (z - (r, 0))) (hv.comp (continuous_id.sub continuous_const))
  simpa only [IntegrableOn, Function.comp_def, add_sub_cancel_right] using
    (measurePreserving_stripTranslate r).integrable_comp_of_integrable hI

/-- Differentiating the original perturbation preserves its native minus sign. -/
theorem curvature_perturbHamiltonian (D : ContinuationData form)
    (K : ContinuationHamiltonian I M) (r : ℝ) (z : R2) (x : M) :
    (D.perturbHamiltonian K r).curvature z x =
      D.curvature z x - r * (D.withDirectionHamiltonian K).curvature z x := by
  have hD := hamiltonian_differentiable_source D.hamiltonian z x
  have hK := hamiltonian_differentiable_source K z x
  have hd := (hD.hasFDerivAt.sub (hK.hasFDerivAt.const_smul r)).fderiv
  have he := congrArg (fun L : R2 →L[ℝ] ℝ ↦ L (1, 0)) hd
  have hfun : ((fun w : R2 ↦ D.hamiltonian (w, x)) -
      r • (fun w : R2 ↦ K (w, x))) =
      fun w : R2 ↦ D.hamiltonian (w, x) - r • K (w, x) := by
    funext w
    simp only [Pi.sub_apply, Pi.smul_apply]
  rw [hfun] at he
  simpa only [ContinuationData.curvature, ContinuationData.perturbHamiltonian_apply,
    ContinuationData.withDirectionHamiltonian, Pi.smul_apply,
    sub_apply, smul_apply, smul_eq_mul] using he

section Admissible

variable {D₀ : ContinuationData form} {Pminus Pplus : StripData form}
  {O K : Set M}
  (F : AdmissibleContinuationFamily D₀ Pminus Pplus O K)

/-- At zero parameter the original base curvature is retained literally. -/
theorem admissible_data_zero_curvature (z : R2) (x : M) :
    (F.data 0).curvature z x = D₀.curvature z x := by
  have heq : (fun w : R2 ↦ (F.data 0).hamiltonian (w, x)) =
      fun w : R2 ↦ D₀.hamiltonian (w, x) := by
    funext w
    rw [F.data_def, ContinuationData.perturbHamiltonian_apply, F.perturbation_zero]
    simp
  unfold ContinuationData.curvature
  rw [heq]

/-- The pure direction curvature is the difference of the two literal
admissible members; no replacement parameter family is introduced. -/
theorem admissible_perturbation_curvature (c : Λ) (z : R2) (x : M) :
    (D₀.withDirectionHamiltonian (F.perturbation c)).curvature z x =
      (F.data 0).curvature z x - (F.data c).curvature z x := by
  rw [admissible_data_zero_curvature, F.data_def, curvature_perturbHamiltonian, one_mul]
  ring

/-- The actual pure perturbation has finite curvature cost along each
continuous map. -/
theorem integrable_admissible_perturbation_curvature (c : Λ)
    (v : R2 → M) (hv : Continuous v) :
    IntegrableOn
      (fun z ↦ (D₀.withDirectionHamiltonian (F.perturbation c)).curvature z (v z))
      openStrip := by
  have h0 := curvature_integrable_of_continuous_map (F.data 0) (F.cylindricalEnds 0) v hv
  have hc := curvature_integrable_of_continuous_map (F.data c) (F.cylindricalEnds c) v hv
  have heq : ((fun z ↦ (F.data 0).curvature z (v z)) -
      (fun z ↦ (F.data c).curvature z (v z))) =
      fun z ↦ (D₀.withDirectionHamiltonian (F.perturbation c)).curvature z (v z) := by
    funext z
    simp only [Pi.sub_apply, admissible_perturbation_curvature]
  rw [← heq]
  exact h0.sub hc

/-- A linear cost in the original Hilbert norm controls the actual
perturbing Hamiltonian on any fixed compact target window. -/
theorem exists_admissible_perturbation_curvature_cost_bound
    {C : Set M} (hC : IsCompact C) :
    ∃ B₀ B₁ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ ∀ (c : Λ) (v : R2 → M),
      Continuous v → (∀ z ∈ openStrip, v z ∈ C) →
      (∫ z in openStrip,
        |(D₀.withDirectionHamiltonian (F.perturbation c)).curvature z (v z)|) ≤
        B₀ + B₁ * ‖c‖ := by
  obtain ⟨B₀, B₁, hB₀, hB₁, hcost⟩ := F.curvature_bound hC
  refine ⟨2 * B₀, B₁, by positivity, hB₁, fun c v hv hvC ↦ ?_⟩
  have h0 := curvature_integrable_of_continuous_map (F.data 0) (F.cylindricalEnds 0) v hv
  have hc := curvature_integrable_of_continuous_map (F.data c) (F.cylindricalEnds c) v hv
  have hpert := integrable_admissible_perturbation_curvature F c v hv
  have hle : (∫ z in openStrip,
      |(D₀.withDirectionHamiltonian (F.perturbation c)).curvature z (v z)|) ≤
      (∫ z in openStrip, |(F.data 0).curvature z (v z)|) +
        ∫ z in openStrip, |(F.data c).curvature z (v z)| := by
    rw [← integral_add h0.abs hc.abs]
    exact integral_mono_ae hpert.abs (h0.abs.add hc.abs)
      (Eventually.of_forall fun z ↦ by
        dsimp only
        rw [admissible_perturbation_curvature]
        exact abs_sub _ _)
  have hz : (∫ z in openStrip, |(F.data 0).curvature z (v z)|) ≤ B₀ := by
    simpa only [norm_zero, mul_zero, add_zero] using hcost 0 v hv hvC
  have hb := hcost c v hv hvC
  linarith

end Admissible

end JainFirst.Pairwise.NativeRelativeContinuationCurvature
