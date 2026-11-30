module

public import JainFirst.Floer.MinimalDiscSimplicityConformalSection
import TauCeti.Analysis.Complex.Conformal.Area
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Regular coverage of a comparison curve

A holomorphic map covers almost all of its image by regular preimages. The area inequality
shows directly that its critical values have measure zero, including when the map is constant
on a component. Thus the conformal-section construction only needs almost-everywhere coverage
of the comparison source, without a separate regular-value hypothesis.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped Topology

namespace JainFirst.Floer

/-- The critical values of a holomorphic function on an open set have planar measure zero.
No connectedness or nonconstancy assumption is needed. -/
theorem volume_image_criticalPoints_eq_zero {p : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hp : DifferentiableOn ℂ p U) :
    volume (p '' {z ∈ U | deriv p z = 0}) = 0 := by
  have hreg : IsOpen {z ∈ U | deriv p z ≠ 0} :=
    (hp.analyticOnNhd hU).deriv.continuousOn.isOpen_inter_preimage
      hU isOpen_compl_singleton
  have hcrit : MeasurableSet {z ∈ U | deriv p z = 0} := by
    convert hU.measurableSet.diff hreg.measurableSet using 1
    ext z
    simp
  have hle := volume_image_le_lintegral_enorm_deriv_sq (f := p)
    (s := {z ∈ U | deriv p z = 0})
    (fun z hz ↦ (hp z hz.1).differentiableAt (hU.mem_nhds hz.1)) hcrit
  have hzero : (∫⁻ z in {z ∈ U | deriv p z = 0}, ‖deriv p z‖ₑ ^ 2) = 0 := by
    calc
      _ = ∫⁻ _ in {z ∈ U | deriv p z = 0}, (0 : ENNReal) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem hcrit] with z hz
        simp [hz.2]
      _ = 0 := by simp
  exact le_antisymm (hle.trans_eq hzero) bot_le

/-- The values admitting a regular preimage in an open holomorphic domain form an open set. -/
theorem isOpen_image_regularPoints {p : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hp : DifferentiableOn ℂ p U) :
    IsOpen (p '' {z ∈ U | deriv p z ≠ 0}) := by
  have hreg : IsOpen {z ∈ U | deriv p z ≠ 0} :=
    (hp.analyticOnNhd hU).deriv.continuousOn.isOpen_inter_preimage
      hU isOpen_compl_singleton
  refine isOpen_iff_mem_nhds.2 ?_
  rintro y ⟨z, hz, rfl⟩
  have hmap := ((hp.analyticOnNhd hU) z hz.1).hasStrictDerivAt.map_nhds_eq hz.2
  rw [← hmap]
  exact Filter.image_mem_map (hreg.mem_nhds hz)

/-- Almost-everywhere coverage by a holomorphic map implies almost-everywhere coverage by
its regular preimages. -/
theorem volume_sdiff_image_regularPoints_eq_zero {p : ℂ → ℂ} {U t : Set ℂ}
    (hU : IsOpen U) (hp : DifferentiableOn ℂ p U)
    (hcover : volume (t \ p '' U) = 0) :
    volume (t \ p '' {z ∈ U | deriv p z ≠ 0}) = 0 := by
  apply measure_mono_null (t := (t \ p '' U) ∪ p '' {z ∈ U | deriv p z = 0})
  · rintro z ⟨hzt, hzreg⟩
    by_cases hz : z ∈ p '' U
    · obtain ⟨w, hw, rfl⟩ := hz
      refine Or.inr ⟨w, ⟨hw, ?_⟩, rfl⟩
      by_contra hd
      exact hzreg ⟨w, ⟨hw, hd⟩, rfl⟩
    · exact Or.inl ⟨hzt, hz⟩
  · exact measure_union_null hcover (volume_image_criticalPoints_eq_zero hU hp)

/-- Almost-everywhere coverage of a source with null boundary gives an injective holomorphic
section on a full-measure open subset of that source. -/
theorem exists_conformal_section_ae_of_image_cover {p : ℂ → ℂ} {U t : Set ℂ}
    (hU : IsOpen U) (hp : DifferentiableOn ℂ p U)
    (hboundary : volume (t \ interior t) = 0) (hcover : volume (t \ p '' U) = 0) :
    ∃ (s : Set ℂ) (f : ℂ → ℂ), IsOpen s ∧ s ⊆ t ∧ volume (t \ s) = 0 ∧
      DifferentiableOn ℂ f s ∧ InjOn f s ∧ MapsTo f s U ∧ EqOn (p ∘ f) id s := by
  let T := interior t ∩ p '' {z ∈ U | deriv p z ≠ 0}
  have hT : IsOpen T := isOpen_interior.inter (isOpen_image_regularPoints hU hp)
  have hfull : volume (t \ T) = 0 := by
    apply measure_mono_null (t :=
      (t \ interior t) ∪ (t \ p '' {z ∈ U | deriv p z ≠ 0}))
    · intro z hz
      by_cases hi : z ∈ interior t
      · exact Or.inr ⟨hz.1, fun hr ↦ hz.2 ⟨hi, hr⟩⟩
      · exact Or.inl ⟨hz.1, hi⟩
    · exact measure_union_null hboundary (volume_sdiff_image_regularPoints_eq_zero hU hp hcover)
  obtain ⟨s, f, hs, hsT, hnull, hf, hinj, hmap, heq⟩ :=
    exists_conformal_section_ae_of_regular_fibres hU hT hp inter_subset_right
  refine ⟨s, f, hs, hsT.trans (inter_subset_left.trans interior_subset), ?_,
    hf, hinj, hmap, heq⟩
  apply measure_mono_null (t := (t \ T) ∪ (T \ s))
  · intro z hz
    by_cases hzT : z ∈ T
    · exact Or.inr ⟨hzT, hz.2⟩
    · exact Or.inl ⟨hz.1, hzT⟩
  · exact measure_union_null hfull hnull

end JainFirst.Floer
