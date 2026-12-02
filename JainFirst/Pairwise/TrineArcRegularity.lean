module

public import JainFirst.Pairwise.TrineArcSection
public import JainFirst.Pairwise.TrineArcComplexCoordinates
public import JainFirst.Pairwise.TrineArcTranslation
public import JainFirst.Pairwise.TrineArcTubeFrameBounds
public import JainFirst.Pairwise.TrineArcTubeTangents
import all JainFirst.Pairwise.TrineArcSection

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer NativeInterface.V2
open Native.StripAnalysis (stripPiPlanes)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "μ" => (volume.restrict openStrip : Measure Point)

section Arc

variable (other negative : Bool) (ε : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 ≤ δ)

local notation "W" => StripW1p δ trineArcPlanes 4

local notation "T" => trineArcSpatialStripTube other negative ε hε δ hδ
local notation "c" => trineArcSectionChart other negative ε hε δ hδ
local notation "D" => trineArcLinearization other negative ε hε δ hδ
local notation "input" => globalArcChord other ε true
local notation "output" => globalArcChord other ε false

/-- At a positive weight, the chart meets all native full-state requirements
with the actual trine and equator branes. -/
theorem trineArcSectionChart_realized (hδpos : 0 < δ) :
    (c).SectionRealized (globalData ε) input output (trineArcBrane false) (trineArcBrane true) := by
  exact (T).spatialSectionChart_realized_of_residual
    (trineArcBackground negative ε hε) univ isOpen_univ
    (fun _ : ℝ × Fibre ↦ trineArcPrincipal) (trineArcDisplacement ε) contDiffOn_const
    (contDiff_trineArcDisplacement ε).contDiffOn (globalData ε) input output
    (trineArcBrane false) (trineArcBrane true)
    (trineArcBrane_support false) (trineArcBrane_support true) hδpos
    (trineArcBackground_mem negative ε hε)
    (trineArcSectionChart_core_residual other negative ε hε δ hδ)
    (fun b hb s v ↦ trineArcSpatialStripTube_frame_mem_tangentAt other negative ε hε δ hδ
      false b ((T).core_subset_region hb) s v)
    (fun b hb s v ↦ trineArcSpatialStripTube_frame_mem_tangentAt other negative ε hε δ hδ
      true b ((T).core_subset_region hb) s v)
    (exists_trineArcSpatialStripTube_frameBounds other negative ε hε δ hδ)

private theorem trineArcLinearization_kills_translation (b : W)
    (hb : (b.val : Point → Fibre × Fibre × Fibre) =ᵐ[μ]
      stripJet δ (fun w : Point ↦ arcSpeed negative ε w.1 • trineArcAxisDirection)) :
    (D) b = 0 := by
  apply Lp.ext
  have hopen : IsOpen (openStrip : Set Point) := isOpen_Ioo.preimage continuous_snd
  filter_upwards [trineArcLinearization_ae other negative ε hε δ hδ b, hb,
    ae_restrict_mem hopen.measurableSet, Lp.coeFn_zero Fibre 4 μ] with w hD hjet hw hzero
  rw [hzero, hD, hjet, stripJet_arcTranslation δ negative ε trineArcAxisDirection
    w ⟨hw.1.le, hw.2.le⟩]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_zero, map_zero, add_zero, map_smul,
    trineArcTangentPart_axisDirection]
  rw [neg_smul, smul_neg, smul_comm (ε * Real.tanh (ε * w.1)) (Real.exp (δ * |w.1|)),
    neg_add_cancel]
  rfl

private theorem trineArcTranslationJet_eqOn :
    let velocity := fun w : Point ↦ (c).frame 0 w
      (mfderiv IP I₃ (stripMap ((c).map 0)) w (1, 0))
    EqOn (stripJet δ velocity)
      (stripJet δ (fun w : Point ↦ arcSpeed negative ε w.1 • trineArcAxisDirection))
      Floer.closedStrip := by
  intro velocity
  have h : EqOn velocity (fun w : Point ↦ arcSpeed negative ε w.1 • trineArcAxisDirection)
      Floer.closedStrip :=
    fun w hw ↦ trineArcSectionChart_translation other negative ε hε δ hδ w hw
  intro w hw
  simp only [stripJet, h hw, fderivWithin_congr' h hw]

end Arc

/-- For all four native arcs and every sufficiently small nonnegative weight,
the derivative of the actual strip equation is Fredholm and onto of index one.
Its entire kernel is the nonzero velocity of strip translation. -/
theorem exists_trineArcLinearization_regular {ε : ℝ} (hε : 0 < ε) (hπ : 2 * ε ≤ Real.pi) :
    ∃ η > 0, ∀ (δ : ℝ) (hδ : 0 ≤ δ), δ < η → ∀ other negative : Bool,
      let c := trineArcSectionChart other negative ε hε δ hδ
      let D := trineArcLinearization other negative ε hε δ hδ
      ∃ b : StripW1p δ c.planes 4,
        c.map 0 = (globalArcStrip other negative ε hε).map ∧
        (0 < δ → c.SectionRealized (globalData ε) (globalArcChord other ε true)
          (globalArcChord other ε false) (trineArcBrane false) (trineArcBrane true)) ∧
        c.sectionMap 0 = 0 ∧ HasFDerivAt c.sectionMap D 0 ∧
        (b.val : Point → Fibre × Fibre × Fibre) =ᵐ[μ]
          stripJet δ (fun w ↦ c.frame 0 w (mfderiv IP I₃ (stripMap (c.map 0)) w (1, 0))) ∧
        b ≠ 0 ∧ D.IsFredholm ∧ Surjective D ∧ D.index = 1 ∧ D.ker = ℝ ∙ b := by
  obtain ⟨η, hη, hregular⟩ := trineArc_regular hε hπ
  refine ⟨min η ε, lt_min hη hε, ?_⟩
  intro δ hδ hsmall other negative c D
  obtain ⟨hweight, htranslation⟩ := lt_min_iff.mp hsmall
  have hmaps : ∀ side s, MapsTo trineArcComplexCoordinates (trineArcPlanes side s)
      (stripPiPlanes trineArcScalarPlanes side s) :=
    fun side s v hv ↦ (trineArcComplexCoordinates_mem_planes side s v).2 hv
  have hmaps' : ∀ side s, MapsTo trineArcComplexCoordinates.symm
      (stripPiPlanes trineArcScalarPlanes side s) (trineArcPlanes side s) := by
    intro side s v hv
    apply (trineArcComplexCoordinates_mem_planes side s (trineArcComplexCoordinates.symm v)).1
    change trineArcComplexCoordinates (trineArcComplexCoordinates.symm v) ∈
      (stripPiPlanes trineArcScalarPlanes side s : Set (Fin 3 → ℂ))
    rw [trineArcComplexCoordinates.apply_symm_apply]
    exact hv
  obtain ⟨hFredholm, hSurj, hIndex⟩ := hregular δ hδ hweight trineArcComplexCoordinates
    trineArcPlanes hmaps hmaps' D (by
      intro b
      filter_upwards [trineArcLinearization_ae other negative ε hε δ hδ b] with w hw i
      change D b w = _ at hw
      rw [hw]
      exact trineArcComplexCoordinates_jet ε w.1 (b.val w).1 (b.val w).2.1 (b.val w).2.2 i)
  obtain ⟨b, hb, hjet⟩ := exists_arcTranslationVector negative hε hδ htranslation
    trineArcPlanes trineArcAxisDirection trineArcAxisDirection_ne_zero trineArcAxisDirection_mem
  have hbD : D b = 0 :=
    trineArcLinearization_kills_translation other negative ε hε δ hδ b hjet
  have hvel : (b.val : Point → Fibre × Fibre × Fibre) =ᵐ[μ]
      stripJet δ (fun w ↦ c.frame 0 w (mfderiv IP I₃ (stripMap (c.map 0)) w (1, 0))) := by
    have hopen : IsOpen (openStrip : Set Point) := isOpen_Ioo.preimage continuous_snd
    filter_upwards [hjet, ae_restrict_mem hopen.measurableSet] with w hj hw
    exact hj.trans ((trineArcTranslationJet_eqOn other negative ε hε δ hδ)
      ⟨hw.1.le, hw.2.le⟩).symm
  have := hFredholm.finite_ker
  have hdim : Module.finrank ℝ D.ker = 1 := by
    rw [ContinuousLinearMap.index_of_surjective D hSurj] at hIndex
    exact_mod_cast hIndex
  have hmem : b ∈ D.ker := LinearMap.mem_ker.mpr hbD
  have hker : D.ker = ℝ ∙ b :=
    (Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem b D.ker).mpr hmem)
      (by rw [hdim, finrank_span_singleton hb])).symm
  exact ⟨b, trineArcSectionChart_map_zero other negative ε hε δ hδ,
    trineArcSectionChart_realized other negative ε hε δ hδ,
    trineArcSectionChart_sectionMap_zero other negative ε hε δ hδ,
    trineArcSectionChart_hasFDerivAt_zero other negative ε hε δ hδ,
    hvel, hb, hFredholm, hSurj, hIndex, hker⟩

end JainFirst.Pairwise.TrineAmbient
