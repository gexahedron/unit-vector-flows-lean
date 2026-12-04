module

public import JainFirst.Unconditional.StageRegularity.Interfaces
public import JainFirst.Native.StripAnalysis.DecayingMembership
public import JainFirst.Native.StripAnalysis.DifferenceDecay
import all JainFirst.Native.StripAnalysis.AmbientWeightedTopology
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Strip

/-!
# The weighted carrier of a mixed chord stratum (package R, part 1)

Mixed-stage analogue of `RoundGraphPhysicalWeightedCarrier.lean`
(`exists_roundGraphPhysicalWeightedCarrier`) and of the private end-chord lemma of
`RoundGraphRelativeResidual.lean`.

* `contDiffOn_mixedStageChordAmbient`: a chord of the reference `mixedStageRoundData a` at a
  stage, read on the closed strip through its time parameter and the sphere-product inclusion, is
  smooth (the common end profile of a chord stratum).
* `stripEndDecay_mono_rate`: an all-order exponential tail estimate toward the end profiles at a
  rate `r` holds at every smaller rate.
* `exists_mixedStagePhysicalWeightedCarrier`: compatible cores `maps z` of one stage with common
  smooth end profiles and all-order exponential decay toward them at a rate **depending on `z`**,
  strictly above `δ`, have `L⁴` weighted ambient jets against one `C¹` reference (one of the maps),
  and the topology induced by the parameter and the weighted jet is second countable. The rate of
  a difference of two maps is the smaller of their two rates (the only change from the template,
  whose rate is common to all maps).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.StageRegularity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 160000

local notation "Point" => (ℝ × ℝ)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- A chord of the mixed-stage reference datum, read on the closed strip through its time
parameter in the sphere-product inclusion, is smooth. -/
theorem contDiffOn_mixedStageChordAmbient {V E : Type} [Fintype E] [DecidableEq E]
    (G : Graph V E) (a : Dart E → Vec3) {s : Finset E}
    (g : mixedStageChord G (mixedStageRoundData a) s) :
    ContDiffOn ℝ ∞ (fun w : Point ↦ sphereProductInclusion (Dart E) (g.val (chordParameter w.2)))
      Floer.closedStrip := by
  have hσ := SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))
  let f (w : Point) := chordFlow (mixedStageRoundData a) 0 w.2 (g.val chordStart)
  have ht : ContMDiff 𝓘(ℝ, Point) 𝓘(ℝ) ∞ (Prod.snd : Point → ℝ) :=
    (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : Point → ℝ)).contMDiff
  have hf : ContMDiff 𝓘(ℝ, Point) (sphereProductModel (Dart E)) ∞ f :=
    (chordFlow_contMDiff (mixedStageRoundData a) hσ).comp
      (((contMDiff_const (c := (0 : ℝ))).prodMk ht).prodMk (contMDiff_const (c := g.val chordStart)))
  refine (((sphereProductInclusion_contMDiff (Dart E)).comp hf).contDiff).contDiffOn.congr ?_
  intro w hw
  change sphereProductInclusion (Dart E) (g.val (chordParameter w.2)) =
    sphereProductInclusion (Dart E) (f w)
  congr 1
  rw [← chord_eq_flow (mixedStageRoundData a) hσ g (chordParameter w.2)]
  change chordFlow (mixedStageRoundData a) 0 (chordParameter w.2 : ℝ) (g.val chordStart) =
    chordFlow (mixedStageRoundData a) 0 w.2 (g.val chordStart)
  rw [show (chordParameter w.2 : ℝ) = w.2 from
    congrArg Subtype.val (projIcc_of_mem zero_le_one hw)]

/-- An all-order exponential tail estimate toward the end profiles at the rate `r` holds at every
smaller rate `r' ≤ r`, with the same constants. -/
theorem stripEndDecay_mono_rate {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Point → F) (ends : Bool → Point → F) {r r' : ℝ} (hr : r' ≤ r)
    (h : ∀ (out : Bool) (k : ℕ), ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ w ∈ Floer.closedStrip,
      (if out then w.1 ≤ -R else R ≤ w.1) →
      ‖iteratedFDerivWithin ℝ k (f - ends out) Floer.closedStrip w‖ ≤
        C * Real.exp (-r * |w.1|)) :
    ∀ (out : Bool) (k : ℕ), ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ w ∈ Floer.closedStrip,
      (if out then w.1 ≤ -R else R ≤ w.1) →
      ‖iteratedFDerivWithin ℝ k (f - ends out) Floer.closedStrip w‖ ≤
        C * Real.exp (-r' * |w.1|) := by
  intro out k
  obtain ⟨C, R, hC, hR, hb⟩ := h out k
  refine ⟨C, R, hC, hR, fun w hw hw' ↦ (hb w hw hw').trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
  rw [neg_mul, neg_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)

/-- **Weighted carrier with a rate per map.** On compatible cores of one stage with common smooth
end profiles `ends` and, for each `z`, all-order exponential decay toward them at some rate
strictly above `δ`, one `C¹` reference gives `L⁴` weighted ambient jets of every map, and the
topology induced by the parameter and the weighted jet is second countable, with both continuous.
The reference is one of the maps (any, if `Z` is nonempty). -/
theorem exists_mixedStagePhysicalWeightedCarrier {V E Z P₀ : Type} [Fintype E] [DecidableEq E]
    (G : Graph V E) [TopologicalSpace P₀] [SecondCountableTopology P₀] {s : Finset E}
    (param : Z → P₀) (maps : Z → MixedStageCompatibleCoreMap G s) {δ : ℝ}
    (ends : Bool → Point → (Dart E → Vec3))
    (hEnds : ∀ out, ContDiffOn ℝ ∞ (ends out) Floer.closedStrip)
    (hDecay : ∀ z : Z, ∃ rate : ℝ, δ < rate ∧ ∀ (out : Bool) (k : ℕ),
      ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ w ∈ Floer.closedStrip,
        (if out then w.1 ≤ -R else R ≤ w.1) →
        ‖iteratedFDerivWithin ℝ k
          (sphereProductInclusion (Dart E) ∘ stripMap (maps z).map - ends out)
          Floer.closedStrip w‖ ≤ C * Real.exp (-rate * |w.1|)) :
    ∃ reference : Point → (Dart E → Vec3), ContDiffOn ℝ 1 reference Floer.closedStrip ∧
      ∃ hMem : ∀ z, MemLp (ambientStripJet (sphereProductInclusion (Dart E)) reference δ
          (maps z).map) 4 (volume.restrict Floer.openStrip),
        let weighted (z : Z) := (hMem z).toLp
          (ambientStripJet (sphereProductInclusion (Dart E)) reference δ (maps z).map)
        letI := TopologicalSpace.induced (fun z ↦ (param z, weighted z)) inferInstance
        SecondCountableTopology Z ∧ Continuous param ∧ Continuous weighted := by
  classical
  let i := sphereProductInclusion (Dart E)
  have hSmooth (z : Z) : ContDiffOn ℝ ∞ (i ∘ stripMap (maps z).map) Floer.closedStrip :=
    ((sphereProductInclusion_contMDiff (Dart E)).comp_contMDiffOn (maps z).smooth).contDiffOn
  have hMember : ∃ reference : Point → (Dart E → Vec3),
      ContDiffOn ℝ 1 reference Floer.closedStrip ∧
      ∀ z, MemLp (ambientStripJet i reference δ (maps z).map) 4
        (volume.restrict Floer.openStrip) := by
    rcases isEmpty_or_nonempty Z with hZ | hZ
    · exact ⟨fun _ ↦ 0, contDiffOn_const, fun z ↦ (hZ.false z).elim⟩
    · let z₀ := Classical.choice hZ
      let reference := i ∘ stripMap (maps z₀).map
      refine ⟨reference, (hSmooth z₀).of_le (by simp), fun z ↦ ?_⟩
      obtain ⟨r, hr, hD⟩ := hDecay z
      obtain ⟨r₀, hr₀, hD₀⟩ := hDecay z₀
      let rate := min r r₀
      have hRate : δ < rate := lt_min hr hr₀
      let e := i ∘ stripMap (maps z).map - reference
      have he : ContDiffOn ℝ 1 e Floer.closedStrip :=
        ((hSmooth z).sub (hSmooth z₀)).of_le (by simp)
      obtain ⟨C, R, hC, hR, hNear⟩ := exists_strip_firstJet_decay_of_jets e rate
        (exists_stripDifference_jet_decay _ _ ends (hSmooth z) (hSmooth z₀) hEnds rate
          (stripEndDecay_mono_rate _ ends (min_le_left r r₀) hD)
          (stripEndDecay_mono_rate _ ends (min_le_right r r₀) hD₀))
      change MemLp (stripJet δ e) 4 (volume.restrict Floer.openStrip)
      refine memLp_stripJet_of_exp_decay hRate e he (C := C) (R := R) ?_ 4
      intro w hw hR'
      let d := fderivWithin ℝ e Floer.closedStrip w
      have h₁ : ‖d (1, 0)‖ ≤ ‖d‖ := (d.le_opNorm _).trans_eq (by simp [Prod.norm_def])
      have h₂ : ‖d (0, 1)‖ ≤ ‖d‖ := (d.le_opNorm _).trans_eq (by simp [Prod.norm_def])
      have hJet : ‖e w‖ + ‖d‖ ≤ C * Real.exp (-(rate * |w.1|)) := by
        simpa only [neg_mul] using hNear w hw hR'
      rw [norm_prod_le_iff, norm_prod_le_iff]
      exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans hJet,
        h₁.trans ((le_add_of_nonneg_left (norm_nonneg _)).trans hJet),
        h₂.trans ((le_add_of_nonneg_left (norm_nonneg _)).trans hJet)⟩
  obtain ⟨reference, hReference, hMem⟩ := hMember
  let weighted (z : Z) := (hMem z).toLp (ambientStripJet i reference δ (maps z).map)
  let chart (z : Z) := (param z, weighted z)
  let _ : TopologicalSpace Z := TopologicalSpace.induced chart inferInstance
  have hChart : Continuous chart := continuous_induced_dom
  exact ⟨reference, hReference, hMem, secondCountableTopology_induced_ambientStripJet
    param i reference δ (fun z ↦ (maps z).map) hMem, continuous_fst.comp hChart,
    continuous_snd.comp hChart⟩

end JainFirst.Unconditional.StageRegularity
