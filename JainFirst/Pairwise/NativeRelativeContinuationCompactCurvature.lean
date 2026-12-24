module

public import JainFirst.Pairwise.NativeRelativeContinuationCompact
public import JainFirst.Pairwise.NativeRelativeContinuationCurvatureTools
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import all JainFirst.Floer.ContinuationCore

/-!
# Uniform curvature of the same selected compact relative homotopy

The short contraction is a compact smooth family. For every longer neck the
actual Hamiltonian agrees locally with one of the two translated, originally
selected members. Translation preserves the strip measure. These facts give
one bound before the neck length and the continuous map are chosen. The
relative Hilbert direction is controlled by its original admissible-family
estimate, without using compactness of a Hilbert parameter ball.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationCurvature

open JainFirst.Analysis JainFirst.Floer JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeRelativeContinuation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "R2" => ℝ × ℝ
local notation "Λ" => HilbertParameters

section Generic

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

omit [FiniteDimensional ℝ E] in
/-- Direction curvature only depends on the Hamiltonian `K`. We can read it
on the fixed cylindrical datum even when the perturbed datum moves with the neck. -/
theorem curvature_perturbHamiltonian_direction (D D₀ : ContinuationData form)
    (K : ContinuationHamiltonian I M) (r : ℝ) (z : R2) (x : M) :
    (D.perturbHamiltonian K r).curvature z x =
      D.curvature z x - r * (D₀.withDirectionHamiltonian K).curvature z x :=
  curvature_perturbHamiltonian D K r z x

omit [FiniteDimensional ℝ E] in
/-- Local equality to the same translated Hamiltonian gives equality of
its actual source derivative, with the original target point retained. -/
theorem curvature_eq_of_eventually_translated_hamiltonian
    (D K : ContinuationData form) (r : ℝ) (z : R2) (x : M)
    (heq : (fun w : R2 ↦ D.hamiltonian (w, x)) =ᶠ[𝓝 z]
      (fun w ↦ K.hamiltonian (w + (r, 0), x))) :
    D.curvature z x = K.curvature (z + (r, 0)) x := by
  unfold ContinuationData.curvature
  rw [heq.fderiv_eq]
  exact congrArg (fun L : R2 →L[ℝ] ℝ ↦ L (1, 0))
    (fderiv_comp_add_right (𝕜 := ℝ) (f := fun w : R2 ↦ K.hamiltonian (w, x))
      (x := z) (r, 0))

/-- The retained original Hamiltonian occurs on both ends at every length. -/
theorem compactRoundTrip_cylindricalEnds (A : StripData form)
    (Kf Kr : ContinuationData form)
    (hFn : Kf.ExactOnStripData A (Iic 0))
    (hRp : Kr.ExactOnStripData A (Ici 1)) {T : ℝ} (hT : 0 ≤ T) :
    ((compactRoundTrip A Kf Kr).data T).CylindricalEnds (T + 1)
      (fun t x ↦ A.hamiltonian (t, x)) (fun t x ↦ A.hamiltonian (t, x)) := by
  have h := compactRoundTrip_ends A Kf Kr hFn hRp hT
  exact ⟨fun s hs t x ↦ h.1.hamiltonian s (by change s ≤ -T; linarith) t x,
    fun s hs t x ↦ h.2.hamiltonian s (by exact hs.le) t x⟩

/-- At long neck every point has a neighborhood belonging to one of the
same two selected continuation members. This includes the overlap seams. -/
theorem compactRoundTrip_curvature_majorized (A B : StripData form)
    (Kf Kr : ContinuationData form)
    (hFp : Kf.ExactOnStripData B (Ici 1))
    (hRn : Kr.ExactOnStripData B (Iic 0)) {T : ℝ} (hT : 1 ≤ T)
    (z : R2) (x : M) :
    |((compactRoundTrip A Kf Kr).data T).curvature z x| ≤
      |Kf.curvature (z + (T, 0)) x| + |Kr.curvature (z + (-T, 0)) x| := by
  by_cases hz : z.1 < T
  · have heq : (fun w : R2 ↦ ((compactRoundTrip A Kf Kr).data T).hamiltonian (w, x))
        =ᶠ[𝓝 z] (fun w ↦ Kf.hamiltonian (w + (T, 0), x)) := by
      filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds hz] with w hw
      rcases w with ⟨s, t⟩
      simpa only [Prod.mk_add_mk, add_zero] using
        (compactRoundTrip_forward A B Kf Kr hFp hRn hT hw.le t).1 x
    rw [curvature_eq_of_eventually_translated_hamiltonian _ _ T z x heq]
    exact le_add_of_nonneg_right (abs_nonneg _)
  · have hz' : 1 - T < z.1 := by linarith [le_of_not_gt hz]
    have heq : (fun w : R2 ↦ ((compactRoundTrip A Kf Kr).data T).hamiltonian (w, x))
        =ᶠ[𝓝 z] (fun w ↦ Kr.hamiltonian (w + (-T, 0), x)) := by
      filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds hz'] with w hw
      rcases w with ⟨s, t⟩
      simpa only [Prod.mk_add_mk, add_zero, sub_eq_add_neg] using
        (compactRoundTrip_reverse A B Kf Kr hFp hRn hT hw.le t).1 x
    rw [curvature_eq_of_eventually_translated_hamiltonian _ _ (-T) z x heq]
    exact le_add_of_nonneg_left (abs_nonneg _)

/-- A single curvature allowance covers every nonnegative neck of the
literal round trip through the supplied members, including neck zero. -/
theorem exists_compactRoundTrip_curvature_cost_bound (A B : StripData form)
    (Kf Kr : ContinuationData form)
    (hFn : Kf.ExactOnStripData A (Iic 0))
    (hFp : Kf.ExactOnStripData B (Ici 1))
    (hRn : Kr.ExactOnStripData B (Iic 0))
    (hRp : Kr.ExactOnStripData A (Ici 1))
    {C : Set M} (hC : IsCompact C) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ (T : ℝ), 0 ≤ T → ∀ (v : R2 → M),
      Continuous v → (∀ z ∈ openStrip, v z ∈ C) →
      (∫ z in openStrip, |((compactRoundTrip A Kf Kr).data T).curvature z (v z)|) ≤ B₀ := by
  let F := (compactRoundTrip A Kf Kr).data
  have hsmall : ∀ T ∈ Icc (0 : ℝ) 1, (F T).CylindricalEnds 2
      (fun t x ↦ A.hamiltonian (t, x)) (fun t x ↦ A.hamiltonian (t, x)) := by
    intro T hT
    have h := compactRoundTrip_ends A Kf Kr hFn hRp hT.1
    exact ⟨fun s hs t x ↦ h.1.hamiltonian s (by change s ≤ -T; linarith [hT.2]) t x,
      fun s hs t x ↦ h.2.hamiltonian s (by change T + 1 ≤ s; linarith [hT.2]) t x⟩
  obtain ⟨Bs, hBs, hshort⟩ := ContinuationData.exists_uniform_curvature_cost_bound F
    ((compactRoundTrip A Kf Kr).jointSmooth_hamiltonian.of_le (by simp))
    isCompact_Icc hC hsmall
  have hF : Kf.CylindricalEnds 1 (fun t x ↦ A.hamiltonian (t, x))
      (fun t x ↦ B.hamiltonian (t, x)) :=
    ⟨fun s hs t x ↦ hFn.hamiltonian s (by change s ≤ 0; linarith) t x,
      fun s hs t x ↦ hFp.hamiltonian s hs.le t x⟩
  have hR : Kr.CylindricalEnds 1 (fun t x ↦ B.hamiltonian (t, x))
      (fun t x ↦ A.hamiltonian (t, x)) :=
    ⟨fun s hs t x ↦ hRn.hamiltonian s (by change s ≤ 0; linarith) t x,
      fun s hs t x ↦ hRp.hamiltonian s hs.le t x⟩
  obtain ⟨Bf, hBf, hforward⟩ := Kf.exists_curvature_cost_bound hF hC
  obtain ⟨Br, hBr, hreverse⟩ := Kr.exists_curvature_cost_bound hR hC
  refine ⟨Bs + Bf + Br, by positivity, fun T hT v hv hvC ↦ ?_⟩
  by_cases hT1 : T ≤ 1
  · exact (hshort T ⟨hT, hT1⟩ v hvC).trans (by linarith)
  have hTlong : 1 ≤ T := (lt_of_not_ge hT1).le
  have hi := curvature_integrable_of_continuous_map (F T)
    (compactRoundTrip_cylindricalEnds A Kf Kr hFn hRp hT) v hv
  have hif := integrable_curvature_translate Kf hF T v hv
  have hir := integrable_curvature_translate Kr hR (-T) v hv
  have hmajor : (∫ z in openStrip, |(F T).curvature z (v z)|) ≤
      (∫ z in openStrip, |Kf.curvature (z + (T, 0)) (v z)|) +
      ∫ z in openStrip, |Kr.curvature (z + (-T, 0)) (v z)| := by
    rw [← integral_add hif.abs hir.abs]
    exact integral_mono_ae hi.abs (hif.abs.add hir.abs) (Eventually.of_forall
      fun z ↦ compactRoundTrip_curvature_majorized A B Kf Kr hFp hRn hTlong z (v z))
  rw [integral_abs_curvature_translate, integral_abs_curvature_translate] at hmajor
  have hvShift (r : ℝ) : ∀ z ∈ openStrip, v (z - (r, 0)) ∈ C := by
    intro z hz
    apply hvC
    simpa only [openStrip, Set.mem_ofPred_eq, Prod.snd_sub, sub_zero] using hz
  have hf := hforward (fun z ↦ v (z - (T, 0))) (hvShift T)
  have hr := hreverse (fun z ↦ v (z - (-T, 0))) (hvShift (-T))
  exact hmajor.trans (by linarith)

end Generic

end JainFirst.Pairwise.NativeRelativeContinuationCurvature
