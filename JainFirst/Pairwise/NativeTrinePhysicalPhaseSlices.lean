module

public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSlicesPhysical
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSlicesIndependence
public import JainFirst.Pairwise.TrineHeightGluingSplicedFinite

/-!
Physical two-phase slices on the literal local-trine splice sources.
One fixed reference chart proves that the original component tubular
inverse extends over all aligned displacements admitted at either
plateau. The actual splice and the original source identifications are
unchanged. No inverse transversality or nonlinear uniqueness is asserted.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 Native.StripAnalysis GluingProjectionGauge

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "IP" => 𝓘(ℝ, Point)
local notation "IF" => 𝓘(ℝ, Fibre)
local notation "Chart" => PartialDiffeomorph I₃ IF P Fibre ∞
local notation "PhaseChart" => PartialDiffeomorph (ModelWithCorners.prod IP IF) (ModelWithCorners.prod IP I₃)
  (Point × Fibre) (Point × P) ∞
local notation "hσ" => SmoothTwoForm.IsSymplectic.isNondegenerate isSymplectic_trineProductForm
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem shifted_openStrip {w : Point} (hw : w ∈ Floer.openStrip) (a : ℝ) :
    w - (a, 0) ∈ Floer.openStrip := by
  change (w - (a, 0)).2 ∈ Ioo (0 : ℝ) 1
  change w.2 ∈ Ioo (0 : ℝ) 1 at hw
  simpa only [Prod.snd_sub, sub_zero] using hw

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}

/-- The smooth compactly supported covector in the exact central frame
of the original component, with its tubular inverse extended to the
entire aligned plateau ball. -/
structure OriginalComponentPhase {i o : HamiltonianChord D globalTrine globalEquators}
    {q : IsolatedStrip i o} (A : TrineHeightIsolatedGluingData q δ) (r : ℝ) where
  test : InteriorPhaseTest Fibre
  translation_one :
    (∫ z, test.cutoff z * test.covector (trineSpatialNativeTranslationField
      A.representative A.transport z)) = 1
  chart : PhaseChart
  offset : ℝ
  alignment : Fibre ≃L[ℝ] Fibre
  tubular_graph : ∀ w ∈ tsupport test.cutoff, ∀ v ∈ ball (0 : Fibre) r,
    (w - (offset, 0), v) ∈ chart.source ∧
    chart (w - (offset, 0), v) =
      (w - (offset, 0), A.component.tube.tube (w, alignment v))

namespace OriginalComponentPhase

variable {i o : HamiltonianChord D globalTrine globalEquators}
  {q : IsolatedStrip i o} {A : TrineHeightIsolatedGluingData q δ} {r : ℝ}
  (K : OriginalComponentPhase A r)

def domain : Set C(Point, P) := physicalPhaseDomain K.test K.chart K.offset

def phase : C(Point, P) → ℝ := physicalPhase K.test K.chart K.offset K.alignment

theorem domain_open : IsOpen K.domain := isOpen_physicalPhaseDomain _ _ _

theorem phase_continuous : ContinuousOn K.phase K.domain :=
  continuousOn_physicalPhase _ _ _ _

theorem nativeDomain_open (a : ℝ) :
    IsOpen ((shiftedPhysicalMap a : C(ChordInterval × ChordInterval, P) → C(Point, P)) ⁻¹' K.domain) :=
  K.domain_open.preimage (continuous_shiftedPhysicalMap a)

theorem nativePhase_continuous (a : ℝ) :
    ContinuousOn (fun m : C(ChordInterval × ChordInterval, P) ↦ K.phase (shiftedPhysicalMap a m))
      (shiftedPhysicalMap a ⁻¹' K.domain) :=
  K.phase_continuous.comp (continuous_shiftedPhysicalMap a).continuousOn (fun _ hm ↦ hm)

theorem centre_in_domain (hr : 0 < r) :
    shiftedPhysicalMap (0 : ℝ) A.representative.map ∈ K.domain := by
  intro w hw
  obtain ⟨hSrc, hGraph⟩ := K.tubular_graph w hw 0 (mem_ball_self hr)
  have he : K.chart (w - (K.offset, 0), 0) =
      (w - (K.offset, 0), shiftedPhysicalMap 0 A.representative.map w) := by
    refine hGraph.trans (congrArg (fun y ↦ (w - (K.offset, 0), y)) ?_)
    rw [map_zero, trineSpatialTube_centre A.representative A.transport
      A.component.tube A.component.tube_literal]
    change stripMap A.representative.map w = stripMap A.representative.map (w - (0, 0))
    exact congrArg (stripMap A.representative.map) (sub_zero w).symm
  exact he ▸ K.chart.map_source hSrc

/-- Smoothness is measured in the exact central frame of the original
component tube. The resulting section of the dual is zero off the fixed
compact support of the scalar cutoff. -/
theorem covector_smooth_in_original_frame :
    ContDiff ℝ ∞ (fun z ↦ K.test.cutoff z • K.test.covector) :=
  K.test.smooth.smul contDiff_const

/-- The normalization reads the ordinary physical longitudinal
derivative in the very same centre frame of the retained component. -/
theorem physical_translation_one :
    (∫ z, K.test.cutoff z * K.test.covector
      ((A.component.tube.frame 0 z : Fibre ≃L[ℝ] Fibre)
        (mfderiv IP I₃ (stripMap A.representative.map) z (1, 0)))) = 1 := by
  calc
    _ = ∫ z, K.test.cutoff z * K.test.covector
        (trineSpatialNativeTranslationField A.representative A.transport z) := by
      apply integral_congr_ae
      filter_upwards with z
      by_cases hz : z ∈ Floer.openStrip
      · rw [trineSpatialNativeTranslationField_eq_mfderiv A.representative A.transport
          A.component.tube A.component.tube_literal hz]
      · have hk : K.test.cutoff z = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h ↦ hz (K.test.interior h))
        simp [hk]
    _ = 1 := K.translation_one

/-- It is the original component's own tubular coordinate, not just
some equal-value formula on solutions. -/
theorem inverse_coordinate (w : Point) (hw : w ∈ tsupport K.test.cutoff)
    (v : Fibre) (hv : v ∈ ball (0 : Fibre) r) :
    K.alignment (K.chart.symm
      (w - (K.offset, 0), A.component.tube.tube (w, K.alignment v))).2 = K.alignment v := by
  obtain ⟨hSrc, hRead⟩ := K.tubular_graph w hw v hv
  have hPointInv : K.chart.symm
      (w - (K.offset, 0), A.component.tube.tube (w, K.alignment v)) = (w - (K.offset, 0), v) :=
    (congrArg (fun y : Point × P ↦ K.chart.symm y) hRead).symm.trans (K.chart.left_inv hSrc)
  have he := congrArg (fun y : Point × Fibre ↦ K.alignment y.2) hPointInv
  exact he

/-- The fixed physical phase vanishes on the original map. -/
theorem phase_at_original_zero (hr : 0 < r) :
    K.phase (shiftedPhysicalMap 0 A.representative.map) = 0 := by
  change (∫ w in tsupport K.test.cutoff, K.test.cutoff w * K.test.covector
    (K.alignment (K.chart.symm
      (w - (K.offset, 0), shiftedPhysicalMap 0 A.representative.map w)).2)
      ∂(volume.restrict Floer.openStrip)) = 0
  calc
    _ = ∫ _w in tsupport K.test.cutoff, (0 : ℝ) ∂(volume.restrict Floer.openStrip) := by
      apply setIntegral_congr_fun (isClosed_tsupport K.test.cutoff).measurableSet
      intro w hw
      have he : shiftedPhysicalMap 0 A.representative.map w =
          A.component.tube.tube (w, K.alignment 0) := by
        rw [map_zero, trineSpatialTube_centre A.representative A.transport
          A.component.tube A.component.tube_literal]
        change stripMap A.representative.map (w - (0, 0)) = stripMap A.representative.map w
        exact congrArg (stripMap A.representative.map) (sub_zero w)
      change K.test.cutoff w * K.test.covector (K.alignment
        (K.chart.symm (w - (K.offset, 0), shiftedPhysicalMap 0 A.representative.map w)).2) = 0
      rw [he, K.inverse_coordinate w hw 0 (mem_ball_self hr)]
      simp
    _ = 0 := by simp

end OriginalComponentPhase

variable {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  (I : TrineHeightGluingInverseFamily L R ψ B)
  (S : TrineHeightGluingSplicedSourceData I) (hδ : 0 ≤ δ)

local notation "Planes" => chordSplicedPlanes D hσ ψ L.component.tube R.component.tube
  I.left_alignment I.right_alignment B
local notation "Packet" => TrineGluingNonlinearTubeData L.component R.component ψ B
  I.left_alignment I.right_alignment I.middle_data I.whole_data I.radius I.neighbourhood I.chart_radius

/-- The selected two fixed physical phases and their exact covectors on
the actual source at every later neck. -/
structure TrinePhysicalTwoPhaseSlices where
  left : OriginalComponentPhase L I.radius
  right : OriginalComponentPhase R I.radius
  neck : ℝ
  source_neck_le : S.neck ≤ neck
  left_agrees : left.alignment = I.left_alignment
  right_agrees : right.alignment = I.right_alignment
  pullback_left : ∀ (ℓ : ℝ), neck ≤ ℓ → ∀ (Z : Packet ℓ)
    (x : StripW1p δ (Planes ℓ) 4), x ∈ Z.tube.region →
      shiftedPhysicalMap ℓ (Z.tube.map x) ∈ left.domain ∧
        left.phase (shiftedPhysicalMap ℓ (Z.tube.map x)) =
          left.test.sourceFunctional hδ ℓ I.left_alignment x
  pullback_right : ∀ (ℓ : ℝ), neck ≤ ℓ → ∀ (Z : Packet ℓ)
    (x : StripW1p δ (Planes ℓ) 4), x ∈ Z.tube.region →
      shiftedPhysicalMap (-ℓ) (Z.tube.map x) ∈ right.domain ∧
        right.phase (shiftedPhysicalMap (-ℓ) (Z.tube.map x)) =
          right.test.sourceFunctional hδ (-ℓ) I.right_alignment x
  independent : ∀ (ℓ : ℝ), neck ≤ ℓ →
    let l : StripW1p δ (Planes ℓ) 4 →L[ℝ] ℝ := left.test.sourceFunctional hδ ℓ I.left_alignment
    let r : StripW1p δ (Planes ℓ) 4 →L[ℝ] ℝ := right.test.sourceFunctional hδ (-ℓ) I.right_alignment
    LinearIndependent ℝ ![l, r] ∧ IsClosed (l.ker ⊓ r.ker : Set (StripW1p δ (Planes ℓ) 4)) ∧
      Module.finrank ℝ (StripW1p δ (Planes ℓ) 4 ⧸ (l.ker ⊓ r.ker)) = 2
  left_dual_continuous : ∀ a : Ici S.neck, neck ≤ (a : ℝ) →
    Continuous (fun b : (S.gauges a).neighborhood ↦
      (left.test.sourceFunctional hδ (b.val : ℝ) I.left_alignment).comp
        (S.sourceEquiv hδ a b).toContinuousLinearMap)
  right_dual_continuous : ∀ a : Ici S.neck, neck ≤ (a : ℝ) →
    Continuous (fun b : (S.gauges a).neighborhood ↦
      (right.test.sourceFunctional hδ (-(b.val : ℝ)) I.right_alignment).comp
        (S.sourceEquiv hδ a b).toContinuousLinearMap)

private theorem exists_support_bound (K : InteriorPhaseTest Fibre) :
    ∃ B₀ : ℝ, ∀ w ∈ tsupport K.cutoff, |w.1| ≤ B₀ := by
  obtain ⟨B₀, hB⟩ := K.compact.isCompact.isBounded.subset_closedBall (0 : Point)
  refine ⟨B₀, fun w hw ↦ ?_⟩
  have hh := hB hw
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hh
  exact (le_max_left _ _).trans hh

private theorem actual_left_plateau (ℓ : ℝ) (Z : Packet ℓ) (w : Point)
    (hw : w ∈ Floer.openStrip) (hSmall : w.1 + 1 ≤ ℓ) (v : Fibre) :
    Z.tube.tube (w - (ℓ, 0), v) = L.component.tube.tube (w, I.left_alignment v) := by
  have hClosed : w - (ℓ, 0) ∈ Floer.closedStrip := Ioo_subset_Icc_self (shifted_openStrip hw ℓ)
  have hLeft : (w - (ℓ, 0)).1 ≤ -1 := by rw [Prod.fst_sub]; linarith
  have hs : (w - (ℓ, 0), v) ∈ Floer.closedStrip ×ˢ (univ : Set Fibre) :=
    ⟨hClosed, mem_univ _⟩
  rw [Z.literal hs, chordFlowSplicedTube_left D hσ ψ L.component.tube R.component.tube
      I.left_alignment I.right_alignment ℓ v hLeft, sub_add_cancel]

private theorem actual_right_plateau (ℓ : ℝ) (Z : Packet ℓ) (w : Point)
    (hw : w ∈ Floer.openStrip) (hSmall : 1 - w.1 ≤ ℓ) (v : Fibre) :
    Z.tube.tube (w - (-ℓ, 0), v) = R.component.tube.tube (w, I.right_alignment v) := by
  have hClosed : w - (-ℓ, 0) ∈ Floer.closedStrip := Ioo_subset_Icc_self (shifted_openStrip hw (-ℓ))
  have hRight : 1 ≤ (w - (-ℓ, 0)).1 := by rw [Prod.fst_sub]; linarith
  have he : w - (-ℓ, 0) - (ℓ, 0) = w := by
    apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring
  have hs : (w - (-ℓ, 0), v) ∈ Floer.closedStrip ×ˢ (univ : Set Fibre) :=
    ⟨hClosed, mem_univ _⟩
  rw [Z.literal hs, chordFlowSplicedTube_right D hσ ψ L.component.tube R.component.tube
      I.left_alignment I.right_alignment ℓ v hRight, he]

/-- Every retained isolated pair has its exact fixed-weight physical
two-phase slices on the full original tube regions along the neck ray. -/
theorem exists_trinePhysicalTwoPhaseSlices :
    Nonempty (TrinePhysicalTwoPhaseSlices I S hδ) := by
  obtain ⟨K, _, hK⟩ := exists_normalized_component_test L.representative L.transport
    L.component.tube L.component.tube_literal L.nonstationary
  obtain ⟨J, _, hJ⟩ := exists_normalized_component_test R.representative R.transport
    R.component.tube R.component.tube_literal R.nonstationary
  obtain ⟨bL, hbL⟩ := exists_support_bound K
  obtain ⟨bR, hbR⟩ := exists_support_bound J
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 I.eventual_inverse
  let N := max S.neck (max N₀ (max bL bR + 1))
  have hNS : S.neck ≤ N := le_max_left _ _
  have hN₀N : N₀ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hNLR : max bL bR + 1 ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  have hNLeft (w : Point) (hw : w ∈ tsupport K.cutoff) : w.1 + 1 ≤ N := by
    have hh := (le_abs_self w.1).trans ((hbL w hw).trans (le_max_left bL bR))
    linarith only [hh, hNLR]
  have hNRight (w : Point) (hw : w ∈ tsupport J.cutoff) : 1 - w.1 ≤ N := by
    have hh := (neg_le_abs w.1).trans ((hbR w hw).trans (le_max_right bL bR))
    linarith
  obtain ⟨Z₀⟩ := (hN₀ N hN₀N).1
  obtain ⟨C, hCSrc, hC⟩ := exists_augmentedTubeChart Z₀.tube
  let KL : OriginalComponentPhase L I.radius := {
    test := K
    translation_one := hK
    chart := C
    offset := N
    alignment := I.left_alignment
    tubular_graph := by
      intro w hw v hv
      refine ⟨?_, ?_⟩
      · rw [hCSrc, Z₀.radius_eq]
        exact ⟨shifted_openStrip (K.interior hw) N, hv⟩
      · rw [hC, augmentedTube,
          actual_left_plateau I N Z₀ w (K.interior hw) (hNLeft w hw) v] }
  let KR : OriginalComponentPhase R I.radius := {
    test := J
    translation_one := hJ
    chart := C
    offset := -N
    alignment := I.right_alignment
    tubular_graph := by
      intro w hw v hv
      refine ⟨?_, ?_⟩
      · rw [hCSrc, Z₀.radius_eq]
        exact ⟨shifted_openStrip (J.interior hw) (-N), hv⟩
      · rw [hC, augmentedTube,
          actual_right_plateau I N Z₀ w (J.interior hw) (hNRight w hw) v] }
  refine ⟨{
    left := KL
    right := KR
    neck := N
    source_neck_le := hNS
    left_agrees := rfl
    right_agrees := rfl
    pullback_left := ?_
    pullback_right := ?_
    independent := ?_
    left_dual_continuous := ?_
    right_dual_continuous := ?_ }⟩
  · intro ℓ hℓ Z x hx
    apply physicalPhase_pullback_of_plateau K C N I.left_alignment hδ Z.tube ℓ _ x hx
    intro w hw v hv
    have hv' : v ∈ ball (0 : Fibre) I.radius := Z.radius_eq ▸ hv
    have hData := KL.tubular_graph w hw v hv'
    exact ⟨hData.1, hData.2.trans (congrArg (fun y ↦ (w - (N, 0), y))
      (actual_left_plateau I ℓ Z w (K.interior hw) ((hNLeft w hw).trans hℓ) v).symm)⟩
  · intro ℓ hℓ Z x hx
    apply physicalPhase_pullback_of_plateau J C (-N) I.right_alignment hδ Z.tube (-ℓ) _ x hx
    intro w hw v hv
    have hv' : v ∈ ball (0 : Fibre) I.radius := Z.radius_eq ▸ hv
    have hData := KR.tubular_graph w hw v hv'
    exact ⟨hData.1, hData.2.trans (congrArg (fun y ↦ (w - (-N, 0), y))
      (actual_right_plateau I ℓ Z w (J.interior hw) ((hNRight w hw).trans hℓ) v).symm)⟩
  · intro ℓ hℓ
    apply K.sourceFunctional_independent J hδ ℓ (-ℓ) I.left_alignment I.right_alignment hK hJ
    intro z
    by_contra hn
    obtain ⟨hKL, hJR⟩ := mul_ne_zero_iff.mp hn
    have hSL := subset_tsupport _ hKL
    have hSR := subset_tsupport _ hJR
    have hleft := (hNLeft _ hSL).trans hℓ
    have hright := (hNRight _ hSR).trans hℓ
    simp only [Prod.fst_add] at hleft hright
    linarith
  · intro a _
    exact K.continuous_restricted_comp_sourceEquiv (S.gauges a) δ hδ
      (fun b ↦ (b.val : ℝ)) (continuous_subtype_val.comp continuous_subtype_val) I.left_alignment
  · intro a _
    exact J.continuous_restricted_comp_sourceEquiv (S.gauges a) δ hδ
      (fun b ↦ -(b.val : ℝ)) (continuous_subtype_val.comp continuous_subtype_val).neg I.right_alignment

/-- Restrict only the neck ray, without any change to the original
source coordinates, the fixed phases, or the boundaries of the tube regions. -/
def TrinePhysicalTwoPhaseSlices.restrictNeck
    (C : TrinePhysicalTwoPhaseSlices I S hδ) (N : ℝ) :
    TrinePhysicalTwoPhaseSlices I S hδ where
  left := C.left
  right := C.right
  neck := max C.neck N
  source_neck_le := C.source_neck_le.trans (le_max_left _ _)
  left_agrees := C.left_agrees
  right_agrees := C.right_agrees
  pullback_left := fun ℓ hℓ ↦ C.pullback_left ℓ ((le_max_left _ _).trans hℓ)
  pullback_right := fun ℓ hℓ ↦ C.pullback_right ℓ ((le_max_left _ _).trans hℓ)
  independent := fun ℓ hℓ ↦ C.independent ℓ ((le_max_left _ _).trans hℓ)
  left_dual_continuous := fun a ha ↦ C.left_dual_continuous a ((le_max_left _ _).trans ha)
  right_dual_continuous := fun a ha ↦ C.right_dual_continuous a ((le_max_left _ _).trans ha)

/-- Exact action for every member of the complete original carrier,
beyond the family's retained common source-identification neck, with
no reselection of the local datum, positive weight or right inverse. -/
theorem exists_trinePhysicalTwoPhaseSlices_on_original_family {rate : ℝ}
    (A : TrineHeightSourceGluingFiniteFamilyData D δ rate) (hδ : 0 ≤ δ) :
    ∀ b : TrineHeightBrokenConfigurations D,
      ∃ C : TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ,
        A.parameter_neck ≤ C.neck := by
  intro b
  obtain ⟨C⟩ := exists_trinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ
  exact ⟨TrinePhysicalTwoPhaseSlices.restrictNeck (A.branches b).inverse (A.source_data b) hδ
      C A.parameter_neck,
    le_max_right _ _⟩

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

/-- info: 'JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.OriginalComponentPhase.physical_translation_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.OriginalComponentPhase.physical_translation_one

/-- info: 'JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.OriginalComponentPhase.phase_at_original_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.OriginalComponentPhase.phase_at_original_zero

/-- info: 'JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.exists_trinePhysicalTwoPhaseSlices_on_original_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.exists_trinePhysicalTwoPhaseSlices_on_original_family
