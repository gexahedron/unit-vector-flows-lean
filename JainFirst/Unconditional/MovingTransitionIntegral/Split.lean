module

public import JainFirst.Unconditional.MovingTransitionIntegral.Clocks
import all JainFirst.Floer.FixedTransitionLimit
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.ContinuationPlanarCollar
import all JainFirst.Floer.ContinuationCurvature
import all JainFirst.Floer.ContinuationEnergy
import all JainFirst.Floer.PlanarGraphContinuation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.BigOperators.Fin

/-! Exact splitting at long neck before taking any limit. Transfer the two source translations onto the actual map. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped BigOperators ContDiff Interval Manifold Topology

namespace JainFirst.Unconditional.MovingTransitionIntegral

open Floer Floer.FixedTransition Floer.PlanarGraphContinuation
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationMoving
  ContinuationHomotopySmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "Plane" => ℝ × ℝ
local notation "PathM" => C(ChordInterval, M)
local notation "Projection" => C^∞⟮I, M; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯


open JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  Pairwise.NativeRelativeContinuationCurvature Pairwise.NativeCylindricalSelectedComparison

local notation "Λ" => HilbertParameters

def recenter (v : Plane → M) (r : ℝ) (z : Plane) : M := v (z + (r,0))

theorem recenter_continuous {v : Plane → M} (hv : Continuous v) (r : ℝ) :
    Continuous (recenter v r) := hv.comp (continuous_id.add continuous_const)

omit [TopologicalSpace M] in
theorem recenter_confined {v : Plane → M} {C : Set M} (hv : MapsTo v closedStrip C) (r : ℝ) :
    MapsTo (recenter v r) closedStrip C := by
  intro z hz
  exact hv (show z + (r,0) ∈ closedStrip from by
    change z.2 + 0 ∈ Icc (0:ℝ) 1
    rwa [add_zero])

theorem signed_translate (D : ContinuationData form) (r : ℝ) (v : Plane → M) :
    (∫ z in openStrip, D.curvature (z + (r,0)) (v z)) =
      ∫ z in openStrip, D.curvature z (recenter v (-r) z) := by
  let f : Plane → ℝ := fun z ↦ D.curvature z (v (z - (r,0)))
  have he : ∀ z : Plane, recenter v (-r) z = v (z - (r,0)) := by
    intro z
    simp [recenter,sub_eq_add_neg]
  simp only [he]
  simpa only [f, add_sub_cancel_right] using
    (measurePreserving_stripTranslate r).integral_comp
      (Homeomorph.addRight ((r,0) : Plane)).measurableEmbedding f

theorem single_integrable (d : Bool) (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable (fun s : ℝ ↦ deriv (single d) s * f s) := by
  have hc := ((smooth_single d).continuous_deriv le_rfl).mul hf
  have h : IntegrableOn (fun s : ℝ ↦ deriv (single d) s * f s) (Icc (-1:ℝ) 1) :=
    hc.continuousOn.integrableOn_compact (isCompact_Icc (a := (-1:ℝ)) (b := 1))
  apply h.integrable_of_forall_notMem_eq_zero
  intro s hs
  rw [(single_ends d).zero_deriv hs,zero_mul]

theorem line_translate (d : Bool) (r : ℝ) (f : ℝ → ℝ) :
    (∫ s : ℝ, deriv (single d) (s+r) * f s) =
      ∫ s : ℝ, deriv (single d) s * f (s + -r) := by
  simpa only [add_neg_cancel_right] using
    integral_add_right_eq_self (μ := volume) (fun s ↦ deriv (single d) s * f (s + -r)) r

theorem line_split (d : Bool) (T : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ s : ℝ, deriv (roundClock d T) s * f s) =
      (∫ s : ℝ, deriv (single d) s * f (s + -T)) +
        ∫ s : ℝ, deriv (single (!d)) s * f (s + T) := by
  have h (e : Bool) (r : ℝ) : Integrable (fun s ↦ deriv (single e) (s+r) * f s) := by
    simpa only [add_neg_cancel_right] using
      (single_integrable e (fun s ↦ f (s + -r))
        (hf.comp (continuous_id.add continuous_const))).comp_add_right r
  simp only [round_derivative,add_mul]
  rw [integral_add (h d T) (h (!d) (-T)),line_translate,line_translate,neg_neg]

variable {σ₀ σ₁ : ℝ → ℝ}

variable {A : StripData form} {O K : Set M}
  (Kfirst Ksecond : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A) A A O K)
  (bfirst bsecond : Λ) (c : Λ × Λ)

theorem split_terms (π : Projection)
    (h₀ : ContDiff ℝ 1 σ₀) (h₁ : ContDiff ℝ 1 σ₁)
    (d : Bool) {T : ℝ} (hT : 1 ≤ T) (v : Plane → M) (hv : Continuous v) :
    termAt π σ₀ σ₁ (roundClock d T) (translatedData Kfirst Ksecond bfirst bsecond T c) v =
    termAt π σ₀ σ₁ (single d) (Kfirst.data (shiftedParameter bfirst T c.1)) (recenter v (-T)) +
    termAt π σ₀ σ₁ (single (!d)) (Ksecond.data (shiftedParameter bsecond T c.2)) (recenter v T) := by
  let f (s : ℝ) := primitive σ₀ σ₁ (π (v (s,0))).1
  have hf : Continuous f :=
    (continuous_primitive h₀.continuous h₁.continuous).comp
      (π.contMDiff.continuous.comp (hv.comp (continuous_id.prodMk continuous_const))).fst
  have hp := integrable_curvature_translate _
    (Kfirst.cylindricalEnds (shiftedParameter bfirst T c.1)) T v hv
  have hm := integrable_curvature_translate _
    (Ksecond.cylindricalEnds (shiftedParameter bsecond T c.2)) (-T) v hv
  unfold termAt
  simp only [translatedData,data_curvature,gate_eq_one hT,one_mul]
  rw [integral_add hp hm,signed_translate,signed_translate,neg_neg,line_split d T f hf]
  simp only [recenter,Prod.mk_add_mk,add_zero,f]
  ring


end JainFirst.Unconditional.MovingTransitionIntegral
