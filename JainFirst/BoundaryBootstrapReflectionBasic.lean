/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import JainFirst.BoundaryBootstrapMeasure

public import TauCeti.Analysis.Sobolev.Local.Basic
public import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Twisted reflection across a straight edge

The reflection of a map is unchanged in the open upper half-plane and is composed
with a fixed real linear map in the lower half-plane. Its values on the null real
axis are set to zero. This file supplies its elementary algebra and integrability.

Selected from Tau Ceti's `Analysis.Complex.LaplaceReflection`.
-/

public noncomputable section

open Complex MeasureTheory Set TopologicalSpace Filter InnerProductSpace LineDeriv
open scoped ComplexConjugate Distributions Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The reflection of `ξ : ℂ → V` across the real axis twisted by `R`: it is `ξ z` for
`0 < im z`, `R (ξ (conj z))` for `im z < 0`, and `0` on the real axis, a null set. -/
def twistedReflection (R : V →L[ℝ] V) (ξ : ℂ → V) (z : ℂ) : V :=
  {w : ℂ | 0 < w.im}.indicator ξ z + R ({w : ℂ | 0 < w.im}.indicator ξ (conj z))

variable {R : V →L[ℝ] V} {ξ f g : ℂ → V} {z : ℂ}

/-- Above the real axis the twisted reflection of `ξ` is `ξ`. -/
@[simp]
theorem twistedReflection_of_im_pos (hz : 0 < z.im) : twistedReflection R ξ z = ξ z := by
  have hz' : conj z ∉ {w : ℂ | 0 < w.im} := by simpa using hz.le
  have hz'' : z ∈ {w : ℂ | 0 < w.im} := mem_ofPred.2 hz
  rw [twistedReflection, indicator_of_mem hz'', indicator_of_notMem hz', map_zero, add_zero]

/-- Below the real axis the twisted reflection of `ξ` is `R` applied to `ξ` at the mirror
point. -/
@[simp]
theorem twistedReflection_of_im_neg (hz : z.im < 0) :
    twistedReflection R ξ z = R (ξ (conj z)) := by
  have hz' : z ∉ {w : ℂ | 0 < w.im} := not_lt.2 hz.le
  have hz'' : conj z ∈ {w : ℂ | 0 < w.im} := by simpa using hz
  rw [twistedReflection, indicator_of_notMem hz', indicator_of_mem hz'', zero_add]

/-- On the real axis the twisted reflection of `ξ` is `0`. -/
@[simp]
theorem twistedReflection_of_im_eq_zero (hz : z.im = 0) : twistedReflection R ξ z = 0 := by
  have hz' : z ∉ {w : ℂ | 0 < w.im} := by simp [hz]
  have hz'' : conj z ∉ {w : ℂ | 0 < w.im} := by simp [hz]
  rw [twistedReflection, indicator_of_notMem hz', indicator_of_notMem hz'', map_zero, add_zero]

/-- The defining formula of the twisted reflection. -/
theorem twistedReflection_def (R : V →L[ℝ] V) (ξ : ℂ → V) (z : ℂ) :
    twistedReflection R ξ z =
      {w : ℂ | 0 < w.im}.indicator ξ z + R ({w : ℂ | 0 < w.im}.indicator ξ (conj z)) :=
  (rfl)

/-- The twisted reflection by `0` is the cutoff to the open upper half-plane. -/
@[simp]
theorem twistedReflection_zero_left (ξ : ℂ → V) :
    twistedReflection 0 ξ = {w : ℂ | 0 < w.im}.indicator ξ := by
  ext z
  rw [twistedReflection_def, zero_apply, add_zero]

/-- The twisted reflection of `0` is `0`. -/
@[simp]
theorem twistedReflection_zero_right (R : V →L[ℝ] V) : twistedReflection R (0 : ℂ → V) = 0 := by
  ext z
  simp only [twistedReflection_def, indicator_zero', Pi.zero_apply, map_zero, add_zero]

/-- The twisted reflection is additive in the reflected function. -/
theorem twistedReflection_add (R : V →L[ℝ] V) (ξ η : ℂ → V) :
    twistedReflection R (ξ + η) = twistedReflection R ξ + twistedReflection R η := by
  ext z
  simp only [twistedReflection_def, indicator_add', Pi.add_apply, map_add]
  abel

/-- The twisted reflection commutes with negation. -/
theorem twistedReflection_neg (R : V →L[ℝ] V) (ξ : ℂ → V) :
    twistedReflection R (-ξ) = -twistedReflection R ξ := by
  ext z
  simp only [twistedReflection_def, indicator_neg', Pi.neg_apply, map_neg, neg_add]

/-- The twisted reflection commutes with subtraction. -/
theorem twistedReflection_sub (R : V →L[ℝ] V) (ξ η : ℂ → V) :
    twistedReflection R (ξ - η) = twistedReflection R ξ - twistedReflection R η := by
  rw [sub_eq_add_neg, twistedReflection_add, twistedReflection_neg, sub_eq_add_neg]

/-- The twisted reflection commutes with real scalar multiplication. -/
theorem twistedReflection_smul (R : V →L[ℝ] V) (c : ℝ) (ξ : ℂ → V) :
    twistedReflection R (c • ξ) = c • twistedReflection R ξ := by
  ext z
  simp only [twistedReflection_def, Pi.smul_def, indicator_const_smul_apply, map_smul, smul_add]

/-- For an involution `R`, the twisted reflection intertwines `conj` with `R`. -/
theorem twistedReflection_conj (hR : Function.Involutive R) (ξ : ℂ → V) (z : ℂ) :
    twistedReflection R ξ (conj z) = R (twistedReflection R ξ z) := by
  rw [twistedReflection_def, twistedReflection_def, RCLike.conj_conj, map_add, hR, add_comm]

/-- On the closed upper half-plane the twisted reflection of `ξ` agrees almost everywhere with
`ξ`, since the real axis is a null set. -/
theorem twistedReflection_ae_eq_restrict (R : V →L[ℝ] V) (ξ : ℂ → V) :
    twistedReflection R ξ =ᵐ[volume.restrict {z : ℂ | 0 ≤ z.im}] ξ := by
  have hm : MeasurableSet {z : ℂ | 0 ≤ z.im} := measurableSet_le measurable_const measurable_im
  have hne : ∀ᵐ z : ℂ, z.im ≠ 0 := Complex.ae_im_ne_zero
  filter_upwards [ae_restrict_mem hm, ae_restrict_of_ae hne] with z hz hz'
  exact twistedReflection_of_im_pos (lt_of_le_of_ne (mem_ofPred.1 hz) hz'.symm)

/-- The reflection twisted by `R` that keeps the values of `ξ` on the real axis, `ξ` on the closed
upper half-plane and `R (ξ (conj z))` below it, agrees almost everywhere with
`TauCeti.twistedReflection R ξ`, which vanishes on the null real axis. -/
theorem ite_conj_ae_eq_twistedReflection (R : V →L[ℝ] V) (ξ : ℂ → V) :
    (fun z ↦ if 0 ≤ z.im then ξ z else R (ξ (conj z))) =ᵐ[volume] twistedReflection R ξ := by
  filter_upwards [Complex.ae_im_ne_zero] with z hz
  rcases hz.lt_or_gt with hz | hz
  · simp [twistedReflection_of_im_neg hz, not_le.2 hz]
  · simp [twistedReflection_of_im_pos hz, hz.le]

/-- The open upper half-plane `{z | 0 < im z}`. -/
private abbrev upper : Set ℂ := {z : ℂ | 0 < z.im}

private theorem measurableSet_upper : MeasurableSet upper :=
  measurableSet_lt measurable_const Complex.measurable_im

omit [NormedSpace ℝ V] in
/-- A function locally integrable on `s` up to the real axis, cut off to the open upper
half-plane, is locally integrable on `s`. -/
private theorem locallyIntegrableOn_indicator_upper {s : Set ℂ} {f : ℂ → V}
    (hf : LocallyIntegrableOn f (s ∩ {z | 0 ≤ z.im})) :
    LocallyIntegrableOn (upper.indicator f) s :=
  LocallyIntegrableOn.indicator_of_closure (by rwa [closure_setOfPred_lt_im])
    measurableSet_upper.nullMeasurableSet

/-- **Local integrability of the twisted reflection.** If `ξ` is locally integrable on `s` up to
the real axis, its twisted reflection is locally integrable on the conjugation-invariant set
`s`. -/
theorem locallyIntegrableOn_twistedReflection {s : Set ℂ} (hs : ∀ z ∈ s, conj z ∈ s)
    (R : V →L[ℝ] V) (hξ : LocallyIntegrableOn ξ (s ∩ {z | 0 ≤ z.im})) :
    LocallyIntegrableOn (twistedReflection R ξ) s := by
  have h := locallyIntegrableOn_indicator_upper hξ
  have hc : LocallyIntegrableOn (fun z ↦ upper.indicator ξ (conj z)) s := by
    simpa only [conjCLE_apply] using h.comp_continuousLinearEquiv_of_mapsTo conjCLE
      (fun z hz ↦ by simpa only [conjCLE_apply] using hs z hz)
  exact h.add (R.locallyIntegrableOn_comp hc)

/-- **Measurability of the twisted reflection.** If `f` is almost everywhere strongly measurable on
`s` up to the real axis, its twisted reflection is almost everywhere strongly measurable on the
conjugation-invariant set `s`. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.twistedReflection {s : Set ℂ}
    (hs : ∀ z ∈ s, conj z ∈ s) (R : V →L[ℝ] V)
    (hf : AEStronglyMeasurable f (volume.restrict (s ∩ {z | 0 ≤ z.im}))) :
    AEStronglyMeasurable (twistedReflection R f) (volume.restrict s) := by
  have hsub : upper ∩ s ⊆ s ∩ {z | 0 ≤ z.im} := fun z hz => ⟨hz.2, (mem_ofPred.1 hz.1).le⟩
  have hg : AEStronglyMeasurable (upper.indicator f) (volume.restrict s) := by
    refine (aestronglyMeasurable_indicator_iff measurableSet_upper).2 ?_
    rw [Measure.restrict_restrict measurableSet_upper]
    exact hf.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hconj : MeasurePreserving (conjLIE : ℂ → ℂ) (volume.restrict ((conjLIE : ℂ → ℂ) ⁻¹' s))
      (volume.restrict s) :=
    conjLIE.measurePreserving.restrict_preimage_emb conjLIE.toHomeomorph.measurableEmbedding s
  have hgc := ((R.continuous.comp_aestronglyMeasurable hg).comp_measurePreserving
    hconj).mono_measure (Measure.restrict_mono (fun z hz => by simpa using hs z hz) le_rfl)
  -- The defining formula: the cutoff plus `R` of the cutoff at the conjugate point.
  rw [funext (twistedReflection_def R f)]
  exact hg.add (by simpa only [Function.comp_def, conjLIE_apply] using hgc)


end TauCeti
