module

public import JainFirst.StripGluingPreglue
import all TauCeti.Geometry.Symplectic.Floer.Pregluing

/-!
# Joint continuity across the two pregluing seams

The chart condition is required only on the buffered neck.  Outside it the
family is the literal translated component.  This parameter version retains
the same chart and cutoff as `StripGluing.chartPreglue`.
-/

@[expose] public noncomputable section

open Filter Function Set Topology TauCeti.Floer
open scoped ContDiff

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.StripGluing

set_option autoImplicit false

variable {T M V : Type} [TopologicalSpace T] [TopologicalSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem chartPreglue_eq_inverse_at
    (ψ : OpenPartialHomeomorph M V) (u v : ℝ × ℝ → M) {R : ℝ} {z : ℝ × ℝ}
    (hu : u (z + (R, 0)) ∈ ψ.source) (hv : v (z - (R, 0)) ∈ ψ.source) :
    chartPreglue ψ u v R z = ψ.symm (preglue (fun _ ↦ 0) (ψ ∘ u) (ψ ∘ v) R z) := by
  by_cases hl : z.1 ≤ -1
  · rw [chartPreglue_left ψ u v hl, preglue_of_le_neg_one hl, comp_apply, ψ.left_inv hu]
  by_cases hr : 1 ≤ z.1
  · rw [chartPreglue_right ψ u v hr, preglue_of_one_le hr, comp_apply, ψ.left_inv hv]
  simp only [chartPreglue, ite_eq_right hl, ite_eq_right hr]

/-- Joint continuity of the actual chart preglue under arbitrary continuous
neck and position parameters. The buffered chart conditions include both seams. -/
theorem continuousOn_chartPreglue_varying
    (ψ : OpenPartialHomeomorph M V) (u v : ℝ × ℝ → M)
    (R : T → ℝ) (z : T → ℝ × ℝ) {S : Set T}
    (hs : ContinuousOn (fun p ↦ (z p).1) S)
    (hu : ContinuousOn (fun p ↦ u (z p + (R p, 0))) S)
    (hv : ContinuousOn (fun p ↦ v (z p - (R p, 0))) S)
    (hneck : ∀ p ∈ S, |(z p).1| ≤ 2 →
      u (z p + (R p, 0)) ∈ ψ.source ∧ v (z p - (R p, 0)) ∈ ψ.source ∧
        preglue (fun _ ↦ 0) (ψ ∘ u) (ψ ∘ v) (R p) (z p) ∈ ψ.target) :
    ContinuousOn (fun p ↦ chartPreglue ψ u v (R p) (z p)) S := by
  let neck : Set T := {p | p ∈ S ∧ |(z p).1| ≤ 2}
  have hsub : neck ⊆ S := fun _ h ↦ h.1
  have huψ : ContinuousOn (fun p ↦ ψ (u (z p + (R p, 0)))) neck :=
    ψ.continuousOn.comp (hu.mono hsub) fun p hp ↦ (hneck p hp.1 hp.2).1
  have hvψ : ContinuousOn (fun p ↦ ψ (v (z p - (R p, 0)))) neck :=
    ψ.continuousOn.comp (hv.mono hsub) fun p hp ↦ (hneck p hp.1 hp.2).2.1
  have hw : ContinuousOn
      (fun p ↦ preglue (fun _ ↦ 0) (ψ ∘ u) (ψ ∘ v) (R p) (z p)) neck := by
    have hc := (contDiff_pregluingCutoff (n := 0)).continuous
    have h := (hc.comp_continuousOn (hs.mono hsub)).smul huψ |>.add
      ((hc.comp_continuousOn (hs.mono hsub).neg).smul hvψ)
    apply h.congr
    intro p _
    simp only [preglue, comp_apply, sub_zero, zero_add, Pi.add_apply,
      Pi.smul_apply', Pi.neg_apply]
  have hinv : ContinuousOn
      (fun p ↦ ψ.symm (preglue (fun _ ↦ 0) (ψ ∘ u) (ψ ∘ v) (R p) (z p))) neck :=
    ψ.symm.continuousOn.comp hw fun p hp ↦ (hneck p hp.1 hp.2).2.2
  intro p hp
  by_cases hl : (z p).1 < -1
  · apply (hu p hp).congr_of_eventuallyEq_of_mem ?_ hp
    exact ((hs p hp).eventually_lt continuousWithinAt_const hl).mono fun q hq ↦
      chartPreglue_left ψ u v hq.le
  by_cases hr : 1 < (z p).1
  · apply (hv p hp).congr_of_eventuallyEq_of_mem ?_ hp
    exact (continuousWithinAt_const.eventually_lt (hs p hp) hr).mono fun q hq ↦
      chartPreglue_right ψ u v hq.le
  have hpN : p ∈ neck := ⟨hp, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hlocal : neck ∈ 𝓝[S] p := by
    have hlo := continuousWithinAt_const.eventually_lt (hs p hp) (by linarith : -2 < (z p).1)
    have hhi := (hs p hp).eventually_lt continuousWithinAt_const (by linarith : (z p).1 < 2)
    filter_upwards [self_mem_nhdsWithin, hlo, hhi] with q hq hqlo hqhi
    exact ⟨hq, abs_le.mpr ⟨hqlo.le, hqhi.le⟩⟩
  have h := (hinv p hpN).congr
    (fun q hq ↦ chartPreglue_eq_inverse_at ψ u v (hneck q hq.1 hq.2).1
      (hneck q hq.1 hq.2).2.1)
    (chartPreglue_eq_inverse_at ψ u v (hneck p hpN.1 hpN.2).1
      (hneck p hpN.1 hpN.2).2.1)
  exact h.mono_of_mem_nhdsWithin hlocal

end JainFirst.Unconditional.ContinuationEquationContinuity
