module

public import JainFirst.Pairwise.TrineArcRegularity
public import JainFirst.Pairwise.TrinePrescribedArcs
public import JainFirst.NativeInterface.V2.StripSectionChartRelative
import all JainFirst.Pairwise.TrineArcSection
import all JainFirst.NativeInterface.V2.Strips

/-!
# Native arc regularity for data retaining the local models

The compactified tube around an explicit arc can be restricted to any open
neighbourhood of the clean circles. On this smaller state domain, every
prescribed datum with the same Hamiltonian and local complex structure has
the same actual nonlinear residual. Its realized section therefore retains
the explicit Fredholm derivative, surjectivity and translation kernel.

The state domain is chosen before the prescribed datum. In particular, the
same local section works throughout a family whose data retain the model
on one common neighbourhood; no regularity of the other strips is assumed.
-/

@[expose] public noncomputable section

open Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold ZeroAtInfty

namespace JainFirst.Pairwise.TrineAmbient

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "μ" => (volume.restrict openStrip : Measure Point)

section LocalRegion

variable (other negative : Bool) (ε : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 ≤ δ)

local notation "W" => StripW1p δ trineArcPlanes 4
local notation "T" => trineArcSpatialStripTube other negative ε hε δ hδ

private theorem exists_trineArcTube_radius_in_open
    (U : Set TrineProduct) (hU : IsOpen U)
    (hclean : globalTrine ∩ globalEquators ⊆ U) :
    ∃ r > 0, r ≤ (T).radius ∧ ∀ (q : Square) (v : Fibre),
      ‖v‖ < r → (T).compactTube (q, v) ∈ U := by
  let V : Set (Square × Fibre) :=
    (univ ×ˢ ball 0 (T).radius) ∩ (T).compactTube ⁻¹' U
  have hV : IsOpen V :=
    (T).compactTube_continuous.isOpen_inter_preimage
      (isOpen_univ.prod isOpen_ball) hU
  have hzero : (univ : Set Square) ×ˢ ({0} : Set Fibre) ⊆ V := by
    rintro ⟨q, v⟩ ⟨_, hv⟩
    change v = 0 at hv
    subst v
    refine ⟨⟨mem_univ _, by simpa using (T).radius_pos⟩, ?_⟩
    change (T).compactTube (q, 0) ∈ U
    rw [← (T).map_zero q, trineArcSpatialStripTube_map_zero]
    exact hclean (globalArcMap_boundaries other negative ε hε q)
  obtain ⟨A, B, _, hB, hA, h0B, hAB⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hV hzero
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hB 0 (h0B (mem_singleton 0))
  refine ⟨min r (T).radius, lt_min hr (T).radius_pos, min_le_right _ _, ?_⟩
  intro q v hv
  exact (hAB ⟨hA (mem_univ q), hball (by
    simpa only [mem_ball, dist_zero_right] using (lt_of_lt_of_le hv (min_le_left _ _)))⟩).2

/-- Shrinking the actual weighted state domain puts every nearby strip map
inside an arbitrary open neighbourhood of the clean intersection. -/
theorem exists_trineArcLocalRegion (U : Set TrineProduct) (hU : IsOpen U)
    (hclean : globalTrine ∩ globalEquators ⊆ U) :
    ∃ N : Set W, IsOpen N ∧ 0 ∈ N ∧ N ⊆ (T).region ∧
      ∀ b ∈ N, ∀ w ∈ Floer.closedStrip, stripMap ((T).map b) w ∈ U := by
  obtain ⟨r, hr, hrT, htube⟩ :=
    exists_trineArcTube_radius_in_open other negative ε hε δ hδ U hU hclean
  let N : Set W := {b | ‖(T).value b‖ < r}
  have hsub : N ⊆ (T).region := by
    intro b hb
    rw [(T).region_eq_fullBoundedValue_preimage]
    change (T).fullBoundedValue b ∈ ball 0 (T).radius
    rw [mem_ball, dist_zero_right, (T).norm_fullBoundedValue]
    exact lt_of_lt_of_le hb hrT
  refine ⟨N, isOpen_lt (T).value.continuous.norm continuous_const,
    by simpa [N] using hr, hsub, ?_⟩
  intro b hb w hw
  rw [(T).stripMap_eq_tube (hsub hb) hw, ← (T).compactTube_pullback]
  apply htube
  exact ((T).value b).toBCF.norm_coe_le_norm ⟨w, hw⟩ |>.trans_lt hb

end LocalRegion

section PrescribedSection

variable (D : StripData trineProductForm) (ε : ℝ)
  (hH : ∀ t p, D.hamiltonian (t, p) = globalHamiltonian ε p)
  (other negative : Bool) (hε : 0 < ε) (δ : ℝ) (hδ : 0 ≤ δ)

local notation "W" => StripW1p δ trineArcPlanes 4
local notation "c₀" => trineArcSectionChart other negative ε hε δ hδ

/-- The actual arc coordinates and completed section on a smaller state
domain, regarded as coordinates for the prescribed datum. -/
def prescribedTrineArcSectionChart (N : Set W) :
    StripSectionChart D (prescribedArcChord D ε hH other true)
      (prescribedArcChord D ε hH other false) 4 δ :=
  (c₀).withRelativeSection (prescribedArcChord D ε hH other true)
    (prescribedArcChord D ε hH other false) N (c₀).sectionMap

/-- Equality of the actual Hamiltonian and local complex structure gives
equality of the geometric residual, not merely of an auxiliary operator. -/
theorem prescribedTrineArc_residual_eq
    (hH : ∀ t p, D.hamiltonian (t, p) = globalHamiltonian ε p)
    (U : Set TrineProduct)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, ∀ v : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t, p) v = globalStructure p v)
    (m : C(Square, TrineProduct)) {w : Point} (hw : w ∈ Floer.closedStrip)
    (hm : stripMap m w ∈ U) :
    stripResidual D m w = stripResidual (globalData ε) m w := by
  unfold stripResidual
  rw [prescribed_stripTimeDerivative D ε hH,
    hJ w.2 hw (stripMap m w) hm, globalData_structure]

/-- A source restriction of the known arc section is fully realized for
the prescribed datum whenever its actual maps stay in the frozen region. -/
theorem prescribedTrineArcSectionChart_realized
    (hδpos : 0 < δ) (U : Set TrineProduct)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, ∀ v : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t, p) v = globalStructure p v)
    (N : Set W) (hN : IsOpen N) (hsub : N ⊆ (c₀).region)
    (himage : ∀ b ∈ N, ∀ w ∈ Floer.closedStrip, stripMap ((c₀).map b) w ∈ U) :
    (prescribedTrineArcSectionChart D ε hH other negative hε δ hδ N).SectionRealized
      D (prescribedArcChord D ε hH other true) (prescribedArcChord D ε hH other false)
      (trineArcBrane false) (trineArcBrane true) := by
  have hc := trineArcSectionChart_realized other negative ε hε δ hδ hδpos
  have hSmooth : ContDiffOn ℝ ∞ (c₀).sectionMap (c₀).region := hc.2.2.2.2.2.2.2.1
  apply (c₀).withRelativeSection_realized
    (prescribedArcChord D ε hH other true) (prescribedArcChord D ε hH other false)
    (trineArcBrane false) (trineArcBrane true) hc N hN hsub (c₀).sectionMap
    (hSmooth.mono hsub)
  intro b hb
  have hres := (hc.2.2.2.2.2.2.2.2.2.1 b hb.1).2
  have hopen : MeasurableSet openStrip := (isOpen_Ioo.preimage continuous_snd).measurableSet
  filter_upwards [hres, ae_restrict_mem hopen] with w hres hw
  rw [prescribedTrineArc_residual_eq D ε hH U hJ ((c₀).map b)
    ⟨hw.1.le, hw.2.le⟩ (himage b hb.2 w ⟨hw.1.le, hw.2.le⟩)]
  exact hres

end PrescribedSection

/-- Uniform native regularity of all four prescribed arcs. The positive
weight threshold is independent of the prescribed datum, and each actual
state region is chosen before that datum. Only equality with the local
model on the given neighbourhood is required. -/
theorem exists_prescribedTrineArcLinearization_regular
    {ε : ℝ} (hε : 0 < ε) (hπ : 2 * ε ≤ Real.pi)
    (U : Set TrineProduct) (hU : IsOpen U)
    (hclean : globalTrine ∩ globalEquators ⊆ U) :
    ∃ η > 0, ∀ (δ : ℝ) (hδ : 0 < δ), δ < η → ∀ other negative : Bool,
      ∃ N : Set (StripW1p δ trineArcPlanes 4), IsOpen N ∧ 0 ∈ N ∧
        ∀ (D : StripData trineProductForm)
          (hH : ∀ t p, D.hamiltonian (t, p) = globalHamiltonian ε p)
          (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, ∀ v : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) v = globalStructure p v),
        let c := prescribedTrineArcSectionChart D ε hH other negative hε δ hδ.le N
        let A := trineArcLinearization other negative ε hε δ hδ.le
        ∃ b : StripW1p δ c.planes 4,
          c.SectionRealized D (prescribedArcChord D ε hH other true)
            (prescribedArcChord D ε hH other false) (trineArcBrane false) (trineArcBrane true) ∧
          0 ∈ c.core ∧
          c.map 0 = (prescribedArcStrip D ε hH
            (fun t ht p hp v ↦ hJ t ht p (hclean hp) v) other negative hε).map ∧
          c.sectionMap 0 = 0 ∧ HasFDerivAt c.sectionMap A 0 ∧
          (b.val : Point → Fibre × Fibre × Fibre) =ᵐ[μ]
            stripJet δ (fun w ↦ c.frame 0 w (mfderiv IP I₃ (stripMap (c.map 0)) w (1, 0))) ∧
          b ≠ 0 ∧ A.IsFredholm ∧ Surjective A ∧ A.index = 1 ∧ A.ker = ℝ ∙ b := by
  obtain ⟨η, hη, hregular⟩ := exists_trineArcLinearization_regular hε hπ
  refine ⟨η, hη, ?_⟩
  intro δ hδ hsmall other negative
  obtain ⟨N, hN, hzero, hsub, himage⟩ :=
    exists_trineArcLocalRegion other negative ε hε δ hδ.le U hU hclean
  refine ⟨N, hN, hzero, ?_⟩
  intro D hH hJ c A
  obtain ⟨b, hmap, _, hzeroSection, hderiv, hvelocity, hb, hFredholm, hSurj, hIndex, hKer⟩ :=
    hregular δ hδ.le hsmall other negative
  refine ⟨b, ?_, ?_, hmap, hzeroSection, hderiv, hvelocity, hb, hFredholm, hSurj, hIndex, hKer⟩
  · exact prescribedTrineArcSectionChart_realized D ε hH other negative hε δ hδ.le
      hδ U hJ N hN hsub himage
  · exact ⟨(trineArcSpatialStripTube other negative ε hε δ hδ.le).zero_mem_core, hzero⟩

end JainFirst.Pairwise.TrineAmbient
