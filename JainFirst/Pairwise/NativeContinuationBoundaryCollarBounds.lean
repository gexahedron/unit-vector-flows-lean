module

public import JainFirst.Pairwise.NativeContinuationBoundaryCollarArea

/-!
# One collar-area allowance for both oriented round trips

Both the outgoing-start clock and the incoming-start clock have total
variation at most two on every finite interval. The bound is independent
of the neck and of all derivatives of the original boundary path.
The same primitive bound gives the common allowance four times B.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Interval Manifold Topology

namespace JainFirst.Pairwise.NativeContinuationBoundaryCollar

open Floer GraphTrace PlanarGraphContinuation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- Both starting directions use the same geometric round trip. -/
def orientedRoundTrip (forward : Bool) (η : ℝ → ℝ) (T s : ℝ) : ℝ :=
  if forward then roundTrip η T s else 1 - roundTrip η T s

theorem contDiff_orientedRoundTrip {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (forward : Bool) (T : ℝ) : ContDiff ℝ ∞ (orientedRoundTrip forward η T) := by
  have hrt : ContDiff ℝ ∞ (roundTrip η T) :=
    (hη.comp (contDiff_id.add contDiff_const)).sub
      (hη.comp (contDiff_id.sub contDiff_const))
  cases forward
  · exact contDiff_const.sub hrt
  · exact hrt

theorem orientedRoundTrip_mem_Icc {η : ℝ → ℝ} (hmono : Monotone η)
    (hrange : ∀ s, η s ∈ Icc (0 : ℝ) 1) (forward : Bool)
    {T : ℝ} (hT : 0 ≤ T) (s : ℝ) :
    orientedRoundTrip forward η T s ∈ Icc (0 : ℝ) 1 := by
  have h := roundTrip_mem_Icc hmono hrange hT s
  cases forward
  · exact ⟨by change 0 ≤ 1 - roundTrip η T s; linarith [h.2],
      by change 1 - roundTrip η T s ≤ 1; linarith [h.1]⟩
  · exact h

/-- Complementing the clock preserves the absolute derivative exactly. -/
theorem abs_deriv_orientedRoundTrip {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η)
    (forward : Bool) (T s : ℝ) :
    |deriv (orientedRoundTrip forward η T) s| = |deriv (roundTrip η T) s| := by
  cases forward
  · have hd := (hasDerivAt_const s (1 : ℝ)).sub
      (((contDiff_roundTrip hη T).differentiable (by norm_num) s).hasDerivAt)
    have hderiv : deriv (fun r : ℝ ↦ 1 - roundTrip η T r) s =
        0 - deriv (roundTrip η T) s := hd.deriv
    change |deriv (fun r ↦ 1 - roundTrip η T r) s| = _
    rw [hderiv]
    simp only [zero_sub, abs_neg]
  · rfl

theorem integral_abs_deriv_orientedRoundTrip_le_two {η : ℝ → ℝ}
    (hη : ContDiff ℝ 1 η) (hmono : Monotone η)
    (hrange : ∀ s, η s ∈ Icc (0 : ℝ) 1)
    (forward : Bool) (T : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ s in a..b, |deriv (orientedRoundTrip forward η T) s|) ≤ 2 := by
  simp only [abs_deriv_orientedRoundTrip hη]
  exact integral_abs_deriv_roundTrip_le_two hη hmono hrange T hab

variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- A common full-product area allowance for both actual clock orientations,
all nonnegative necks and all original smooth boundary paths in the same
horizontal window. The constant precedes every one of these choices. -/
theorem exists_uniform_orientedRoundTrip_fullArea_bound (form : SmoothTwoForm I N)
    {σ₀ σ₁ η : ℝ → ℝ}
    (h₀ : ContDiff ℝ ∞ σ₀) (h₁ : ContDiff ℝ ∞ σ₁)
    (hη : ContDiff ℝ ∞ η) (hmono : Monotone η)
    (hrange : ∀ s, η s ∈ Icc (0 : ℝ) 1) (R : ℝ) :
    ∃ B > (0 : ℝ), ∀ (forward : Bool) (T : ℝ), 0 ≤ T →
      ∀ {boundary : ℝ → CobordismFixedBoundaryAmbient N},
      ContMDiff 𝓘(ℝ)
        (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod I) ∞ boundary →
      ∀ {a b : ℝ}, a ≤ b →
      (∀ s ∈ Icc a b, (boundary s).1.1.re ∈ Icc (-R) R) →
      |fullArea form σ₀ σ₁ (orientedRoundTrip forward η T) boundary a b| ≤ B := by
  obtain ⟨B, hB, hbound⟩ := exists_primitive_bound h₀.continuous h₁.continuous R
  refine ⟨4 * B, by positivity, fun forward T hT boundary hb a b hab hwindow ↦ ?_⟩
  have hx : ContDiff ℝ 1 (fun s ↦ (boundary s).1.1.re) :=
    (Complex.reCLM.contDiff.comp
      (contMDiff_iff_contDiff.mp (contMDiff_fst.comp (contMDiff_fst.comp hb)))).of_le
        (by simp)
  have hc := contDiff_orientedRoundTrip hη forward T
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by simp)
  rw [fullArea_eq_planar form h₀ h₁ hc hb]
  apply (abs_collarArea_le (h₀.of_le (by simp)) (h₁.of_le (by simp))
    (hc.of_le (by simp)) hx hab hB.le
    (fun s _ ↦ ?_) (fun s hs ↦ hbound ((boundary s).1.1.re) (hwindow s hs))
    (integral_abs_deriv_orientedRoundTrip_le_two hη1 hmono hrange forward T hab)).trans_eq
  · ring
  · have hs := orientedRoundTrip_mem_Icc hmono hrange forward hT s
    rw [abs_of_nonneg hs.1]
    exact hs.2

end JainFirst.Pairwise.NativeContinuationBoundaryCollar
