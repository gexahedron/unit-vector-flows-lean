module

public import JainFirst.Unconditional.ContinuationBubbles.RescalingWindows
public import JainFirst.Floer.Disc
import all JainFirst.StableExtraction3PlaneRescaling
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-! A bounded normalized distance designates the original edge exactly.
In the upper branch both source coordinates change sign; the terminal
Cayley mark retains the limit of the actual physical map at infinity. -/

@[expose] public noncomputable section

open Bornology Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

/-- Positive normalization scales use opposite signed affine readings on
the two original edges, with exactly the original centre in real time. -/
theorem boundaryAffine_eq_signed_planeRescale (top : Bool) (s ε : ℝ) :
    boundaryAffine top s ε =
      StableExtraction.planeRescale ((s : ℂ) + if top then Complex.I else 0)
        (if top then -ε else ε) := by
  funext z
  cases top <;> simp [boundaryAffine,StableExtraction.planeRescale,sub_eq_add_neg,real_smul]

theorem boundaryAffine_eventually_interior (top : Bool)
    {c : ℕ → ℂ} {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    {z : ℂ} (hz : 0 < z.im) :
    ∀ᶠ n in atTop, (boundaryAffine top (c n).re (ε n) z).im ∈ Ioo (0 : ℝ) 1 := by
  have hlim : Tendsto (fun n ↦ ε n * z.im) atTop (𝓝 0) := by
    simpa only [zero_mul] using hε₀.mul_const z.im
  filter_upwards [hlim.eventually (Iio_mem_nhds (zero_lt_one' ℝ))] with n hn
  have hm : 0 < ε n * z.im := mul_pos (hε n) hz
  cases top
  · simpa [boundaryAffine,mul_im] using And.intro hm hn
  · simpa [boundaryAffine,mul_im] using And.intro (sub_pos.2 hn) (sub_lt_self (1 : ℝ) hm)

/-- The finite normalized-distance branch has precisely the original
closed-edge attaching point. Every compact rescaling point converges to it
in original source coordinates. -/
theorem boundaryAffine_original_attaching_point
    (top : Bool) {c : ℕ → ℂ} {ε : ℕ → ℝ} {z₀ : ℂ}
    (hc : Tendsto c atTop (𝓝 z₀)) (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    {b : ℝ} (hGap : Tendsto (fun n ↦ (if top then 1-(c n).im else (c n).im) / ε n)
      atTop (𝓝 b)) :
    z₀.im = (if top then 1 else 0) ∧
      ∀ z, Tendsto (fun n ↦ boundaryAffine top (c n).re (ε n) z) atTop (𝓝 z₀) := by
  have hEq : z₀.im = (if top then 1 else 0) := by
    have h' := hε₀.mul hGap
    have hh : Tendsto (fun n ↦ if top then 1-(c n).im else (c n).im) atTop (𝓝 0) := by
      simpa only [mul_div_cancel₀ _ (hε _).ne', zero_mul] using h'
    have ht := (continuous_im.tendsto z₀).comp hc
    cases top
    · exact tendsto_nhds_unique ht hh
    · have hh' := tendsto_const_nhds (x := (1 : ℝ)) |>.sub ht
      have hz : 1 - z₀.im = 0 := tendsto_nhds_unique hh' hh
      exact (sub_eq_zero.1 hz).symm
  refine ⟨hEq,fun z ↦ ?_⟩
  let a (n : ℕ) : ℂ := ((c n).re : ℂ) + if top then Complex.I else 0
  let η (n : ℕ) : ℝ := if top then -ε n else ε n
  have ha : Tendsto a atTop (𝓝 z₀) := by
    have ht := ((continuous_ofReal.comp continuous_re).tendsto z₀).comp hc
    have hadd := ht.add (tendsto_const_nhds (x := if top then Complex.I else 0))
    have hCenter : (z₀.re : ℂ) + (if top then Complex.I else 0) = z₀ := by
      cases top <;> apply Complex.ext <;> simp_all
    exact hCenter ▸ hadd
  have hη : Tendsto η atTop (𝓝 0) := by
    cases top
    · exact hε₀
    · simpa only [η,ite_true,neg_zero] using hε₀.neg
  exact (tendsto_planeAffine a η ha hη z).congr' (Eventually.of_forall fun n ↦
    congrFun (boundaryAffine_eq_signed_planeRescale top (c n).re (ε n)).symm z)

variable {X Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The surviving exact embedded graph derivative forces the original
rescaled graph limit to be nonconstant, even at a boundary maximum. -/
theorem nonconstant_halfPlane_of_normalized_embedded_derivative
    {Γ : ℂ → X} {e : X → Y} {p : ℂ} (hp : p ∈ boundaryHalfPlane)
    (hNorm : ‖fderivWithin ℝ (e ∘ Γ) boundaryHalfPlane p‖ = 1) :
    ∃ x ∈ boundaryHalfPlane, ∃ y ∈ boundaryHalfPlane, Γ x ≠ Γ y := by
  by_contra! h
  have hEq : EqOn (e ∘ Γ) (fun _ ↦ e (Γ p)) boundaryHalfPlane :=
    fun z hz ↦ congrArg e (h z hz p hp)
  rw [fderivWithin_congr hEq (hEq hp),
    show (fun _ : ℂ ↦ e (Γ p)) = Function.const ℂ (e (Γ p)) from rfl,
    fderivWithin_const] at hNorm
  norm_num at hNorm

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- The boundary bubble has the actual half-plane limit at its infinity
mark, not a separately chosen point in the attaching brane. -/
theorem boundary_bubble_tendsto_infinity_mark {L : Set M} (d : Disc I L) {v : ℂ → M}
    (hRead : ∀ z ∈ boundaryHalfPlane, d ((z - Complex.I) / (z + Complex.I)) = v z) :
    Tendsto v (cobounded ℂ ⊓ 𝓟 boundaryHalfPlane) (𝓝 (d 1)) := by
  let A (z : ℂ) := (z - Complex.I) / (z + Complex.I)
  let ℓ := cobounded ℂ ⊓ 𝓟 boundaryHalfPlane
  have hHP : ∀ᶠ z in ℓ, z ∈ boundaryHalfPlane := mem_inf_of_right (mem_principal_self _)
  have hA : Tendsto A ℓ (𝓝[closedDisc] (1 : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_sub_I_div_add_I_cobounded.mono_left inf_le_left,
      hHP.mono fun z hz ↦
        (bijOn_sub_I_div_add_I_im_nonneg.mapsTo (show 0 ≤ z.im from hz)).1⟩
  have hc : ContinuousWithinAt d closedDisc (1 : ℂ) :=
    d.smooth.continuousOn _ (by simp [closedDisc])
  exact (hc.tendsto.comp hA).congr' (hHP.mono hRead)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.boundaryAffine_original_attaching_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.boundaryAffine_original_attaching_point

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.boundary_bubble_tendsto_infinity_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.boundary_bubble_tendsto_infinity_mark
