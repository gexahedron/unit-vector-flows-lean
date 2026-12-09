module

public import JainFirst.StripGluingSmooth
import all TauCeti.Geometry.Symplectic.Floer.Pregluing

/-!
# Joint smoothness across moving chart-preglue seams

The original smooth chart-splice argument is parameterized by both the neck
and the physical point. Only the buffered source/target conditions are used;
the two exterior formulas remain the original shifted components.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open TauCeti.Floer
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.StripGluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {Z E H M V : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem chartPreglue_inverse_on_sources
    (ψ : OpenPartialHomeomorph M V) (u v : ℝ × ℝ → M) {R : ℝ} {z : ℝ × ℝ}
    (hu : u (z + (R, 0)) ∈ ψ.source) (hv : v (z - (R, 0)) ∈ ψ.source) :
    chartPreglue ψ u v R z = ψ.symm (preglue (fun _ ↦ 0) (ψ ∘ u) (ψ ∘ v) R z) := by
  by_cases hl : z.1 ≤ -1
  · rw [chartPreglue_left ψ u v hl, preglue_of_le_neg_one hl, comp_apply, ψ.left_inv hu]
  by_cases hr : 1 ≤ z.1
  · rw [chartPreglue_right ψ u v hr, preglue_of_one_le hr, comp_apply, ψ.left_inv hv]
  simp only [chartPreglue, ite_eq_right hl, ite_eq_right hr]

/-- Joint smoothness of the literal chart splice under smooth parameter
maps. The chart conditions are required only on the buffered moving neck. -/
theorem contMDiffOn_chartPreglue_varying
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) (u v : ℝ × ℝ → M)
    (R : Z → ℝ) (z : Z → ℝ × ℝ) {S : Set Z}
    (hs : ContDiffOn ℝ ∞ (fun p ↦ (z p).1) S)
    (hu : ContMDiffOn 𝓘(ℝ, Z) I ∞ (fun p ↦ u (z p + (R p, 0))) S)
    (hv : ContMDiffOn 𝓘(ℝ, Z) I ∞ (fun p ↦ v (z p - (R p, 0))) S)
    (hneck : ∀ p ∈ S, |(z p).1| ≤ 2 →
      u (z p + (R p, 0)) ∈ ψ.source ∧ v (z p - (R p, 0)) ∈ ψ.source ∧
        preglue (fun _ ↦ 0) (ψ ∘ u) (ψ ∘ v) (R p) (z p) ∈ ψ.target) :
    ContMDiffOn 𝓘(ℝ, Z) I ∞
      (fun p ↦ chartPreglue ψ.toOpenPartialHomeomorph u v (R p) (z p)) S := by
  let neck : Set Z := {p | p ∈ S ∧ |(z p).1| ≤ 2}
  have hsub : neck ⊆ S := fun _ h ↦ h.1
  have huψ : ContDiffOn ℝ ∞ (fun p ↦ ψ (u (z p + (R p, 0)))) neck :=
    (ψ.contMDiffOn.comp (hu.mono hsub) fun p hp ↦ (hneck p hp.1 hp.2).1).contDiffOn
  have hvψ : ContDiffOn ℝ ∞ (fun p ↦ ψ (v (z p - (R p, 0)))) neck :=
    (ψ.contMDiffOn.comp (hv.mono hsub) fun p hp ↦ (hneck p hp.1 hp.2).2.1).contDiffOn
  have hw : ContDiffOn ℝ ∞
      (fun p ↦ preglue (fun _ ↦ 0) (ψ ∘ u) (ψ ∘ v) (R p) (z p)) neck := by
    have h := ((contDiff_pregluingCutoff.comp_contDiffOn (hs.mono hsub)).smul huψ).add
      ((contDiff_pregluingCutoff.comp_contDiffOn (hs.mono hsub).neg).smul hvψ)
    apply h.congr
    intro p _
    simp only [preglue, comp_apply, sub_zero, zero_add, Pi.add_apply,
      Pi.smul_apply', Pi.neg_apply]
  have hinv : ContMDiffOn 𝓘(ℝ, Z) I ∞
      (fun p ↦ ψ.symm (preglue (fun _ ↦ 0) (ψ ∘ u) (ψ ∘ v) (R p) (z p))) neck :=
    ψ.symm.contMDiffOn.comp hw.contMDiffOn fun p hp ↦ (hneck p hp.1 hp.2).2.2
  intro p hp
  by_cases hl : (z p).1 < -1
  · apply (hu p hp).congr_of_eventuallyEq_of_mem ?_ hp
    exact ((hs.continuousOn p hp).eventually_lt continuousWithinAt_const hl).mono fun q hq ↦
      chartPreglue_left ψ.toOpenPartialHomeomorph u v hq.le
  by_cases hr : 1 < (z p).1
  · apply (hv p hp).congr_of_eventuallyEq_of_mem ?_ hp
    exact (continuousWithinAt_const.eventually_lt (hs.continuousOn p hp) hr).mono fun q hq ↦
      chartPreglue_right ψ.toOpenPartialHomeomorph u v hq.le
  have hpN : p ∈ neck := ⟨hp, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hlocal : neck ∈ 𝓝[S] p := by
    have hlo := continuousWithinAt_const.eventually_lt (hs.continuousOn p hp)
      (by linarith : -2 < (z p).1)
    have hhi := (hs.continuousOn p hp).eventually_lt continuousWithinAt_const
      (by linarith : (z p).1 < 2)
    filter_upwards [self_mem_nhdsWithin, hlo, hhi] with q hq hqlo hqhi
    exact ⟨hq, abs_le.mpr ⟨hqlo.le, hqhi.le⟩⟩
  have h := (hinv p hpN).congr
    (fun q hq ↦ chartPreglue_inverse_on_sources ψ.toOpenPartialHomeomorph u v
      (hneck q hq.1 hq.2).1 (hneck q hq.1 hq.2).2.1)
    (chartPreglue_inverse_on_sources ψ.toOpenPartialHomeomorph u v
      (hneck p hpN.1 hpN.2).1 (hneck p hpN.1 hpN.2).2.1)
  exact h.mono_of_mem_nhdsWithin hlocal

end JainFirst.Unconditional.ContinuationEquationContinuity
