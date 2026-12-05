module

public import JainFirst.Pairwise.NativeSelectedStageZeroGeometry
import all JainFirst.Pairwise.NativeSelectedStageZeroGeometry
public import JainFirst.Floer.V4.PairExistence.SpatialStripWeakCR
public import JainFirst.Floer.StripParameterInverse
import all JainFirst.Floer.StripCore
import all JainFirst.Native.BlockC2Geometry


/-!
# Recovery of every zero in the full retained proper-stage region

The unknown state is an arbitrary zero in the original retained section
region. Its literal continuous physical map is smooth on the entire closed
strip, satisfies the actual Hamiltonian equation, lies on both original
branes and has the full original chord ends. No smaller fibre ball or new
section, represented core, smoothness or energy premise is used.

Finite original energy and native quotient coverage remain separate actions.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.SelectedStageZero

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection JainFirst.NativePairedCompletedZero
open JainFirst.Native.Slice.Block (closedStrip_subset_closure)

set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "Pt" => Dt → UnitSphere
local notation "Iₛ" => sphereProductModel Dt
local notation "Fibre" => Dt → EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "σ" => sphereProductForm Dt
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic Dt)
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u

local instance nativeSelectedStageZeroRecoveryExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩


private theorem compact_side_of_finite
    {A : StripData σ} {stage : Finset E} {i o : mixedStageChord G A stage}
    (u : Strip A i o) (q : C(ChordInterval × ChordInterval, Pt))
    (hstart : ∀ t, q (chordStart, t) = u.map (chordStart, t))
    (hfinish : ∀ t, q (chordFinish, t) = u.map (chordFinish, t)) (side : Bool)
    (hfinite : ∀ s : ℝ, q (stripParameter s, if side then chordFinish else chordStart) ∈
      (if side then edgeStage stage else G.vertexConstraint)) (s : ChordInterval) :
    q (s, if side then chordFinish else chordStart) ∈
      (if side then edgeStage stage else G.vertexConstraint) := by
  have hbase (p : ChordInterval) :
      u.map (p, if side then chordFinish else chordStart) ∈
        (if side then edgeStage stage else G.vertexConstraint) := by
    cases side
    · exact u.atLower p
    · exact u.atUpper p
  by_cases hs₀ : (s : ℝ) = 0
  · rw [show s = chordStart from Subtype.ext hs₀, hstart]
    exact hbase chordStart
  by_cases hs₁ : (s : ℝ) = 1
  · rw [show s = chordFinish from Subtype.ext hs₁, hfinish]
    exact hbase chordFinish
  have hsI : (s : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne s.property.1 (Ne.symm hs₀), lt_of_le_of_ne s.property.2 hs₁⟩
  simpa only [stripParameter_finiteStripParameter s hsI] using hfinite (finiteStripParameter s)


private theorem completedPhysicalSection_coefficients
    {axes : Dt → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} (u : Strip A i o) {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ)
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian) :
    ∀ w ∈ Floer.openStrip, ∀ x ∈ ball (0 : Fibre) C.tube.radius,
      mixedStageCompatibleCoreSpatialPrincipal G φ axes (core u) A.complexStructure
          (C.background w, x) = C.tube.pairPrincipalInFrame A w x ∧
        mixedStageCompatibleCoreSpatialZerothResidual G φ axes (core u) A.complexStructure
          (C.background w, x) = C.tube.pairZerothResidualInFrame A w x := by
  intro w hw x hx
  rw [C.background_eq w (Ioo_subset_Icc_self hw)]
  have hDomain := full_coefficientDomain G φ axes u C.frame C.tube C.compactTube_eq w x hx
  exact ⟨mixedStageCompatibleCoreSpatialPrincipal_eq_pair G φ axes (core u) C.frame C.tube
      C.compactTube_eq A w (Ioo_subset_Icc_self hw) x hx hDomain,
    mixedStageCompatibleCoreSpatialZerothResidual_eq_pair G φ axes (core u) C.frame C.tube
      C.compactTube_eq A (mixedStageCompatibleCore_chordVectorField axes hH) w hw x hx hDomain⟩


private theorem completedPhysicalSection_feature_product_smooth
    {axes : Dt → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} (u : Strip A i o) {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) :
    ContDiffOn ℝ ∞ (fun q : Point × Fibre ↦ (C.background q.1, q.2))
      (Floer.closedStrip ×ˢ ball (0 : Fibre) C.tube.radius) := by
  have hbackground : ContDiffOn ℝ (∞ : ℕ∞ω)
      (C.background : Point → Jets) Floer.closedStrip :=
    background_smooth G axes u C.frame C.background C.background_eq
  have hfirst : ContDiffOn ℝ (∞ : ℕ∞ω)
      (Prod.fst : Point × Fibre → Point)
      (Floer.closedStrip ×ˢ ball (0 : Fibre) C.tube.radius) :=
    contDiff_fst.contDiffOn
  have hsecond : ContDiffOn ℝ (∞ : ℕ∞ω)
      (Prod.snd : Point × Fibre → Fibre)
      (Floer.closedStrip ×ˢ ball (0 : Fibre) C.tube.radius) :=
    contDiff_snd.contDiffOn
  have hleft : ContDiffOn ℝ (∞ : ℕ∞ω)
      (fun q : Point × Fibre ↦ C.background q.1)
      (Floer.closedStrip ×ˢ ball (0 : Fibre) C.tube.radius) :=
    hbackground.comp hfirst
      (fun (q : Point × Fibre) (hq : q ∈ Floer.closedStrip ×ˢ ball (0 : Fibre) C.tube.radius) ↦ hq.1)
  exact hleft.prodMk hsecond


private theorem completedPhysicalSection_base_zero
    {axes : Dt → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} (u : Strip A i o) {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ)
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian) :
    ∀ w ∈ Floer.closedStrip,
      mixedStageCompatibleCoreSpatialZerothResidual G φ axes (core u) A.complexStructure
        (C.background w, 0) = 0 := by
  have hi : EqOn
      (fun w ↦ mixedStageCompatibleCoreSpatialZerothResidual G φ axes (core u) A.complexStructure
        (C.background w, 0)) (fun _ ↦ 0) Floer.openStrip := by
    intro w hw
    change mixedStageCompatibleCoreSpatialZerothResidual G φ axes (core u) A.complexStructure
      (C.background w, 0) = 0
    rw [(completedPhysicalSection_coefficients G φ u C hH w hw 0
      (mem_ball_self C.tube.radius_pos)).2]
    exact C.tube.pairZerothResidualInFrame_eq_zero_of_strip A u C.map_zero hw
  have hc : ContinuousOn
      (fun w ↦ mixedStageCompatibleCoreSpatialZerothResidual G φ axes (core u) A.complexStructure
        (C.background w, 0)) Floer.closedStrip :=
    C.residual_smooth.continuousOn.comp (C.background.continuous.continuousOn.prodMk continuousOn_const)
      (fun w _ ↦ ⟨C.background_mem (subset_closure (mem_range_self w)),
        mem_ball_self C.tube.radius_pos⟩)
  exact hi.of_subset_closure hc continuousOn_const
    (fun _ hw ↦ Ioo_subset_Icc_self hw) closedStrip_subset_closure


private theorem sectionRealized_weight_pos
    {A : StripData σ} {stage : Finset E} {i o : mixedStageChord G A stage} {δ : ℝ}
    (c : StripSectionChart (I := Iₛ) (M := Pt) A i o 4 δ)
    (hc : c.SectionRealized A i o (graphBranes G φ Floer.V2.Label.vertex) (nativeStageBrane stage)) :
    0 < δ := hc.2.2.2.1


private theorem completedPhysicalSection_weight_pos
    {axes : Dt → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} (u : Strip A i o) {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) : 0 < δ :=
  sectionRealized_weight_pos G φ C.chart C.realized


private theorem completedPhysicalSection_chart_zero
    {axes : Dt → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} (u : Strip A i o) {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ)
    (b : StripW1p δ C.planes 4) (hz : C.chart.sectionMap b = 0) :
    C.tube.spatialSection C.background C.domain C.domain_open
      (mixedStageCompatibleCoreSpatialPrincipal G φ axes (core u) A.complexStructure)
      (mixedStageCompatibleCoreSpatialZerothResidual G φ axes (core u) A.complexStructure)
      C.principal_smooth C.residual_smooth b = 0 := hz


private theorem completedPhysicalSection_zero_weak
    {axes : Dt → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} (u : Strip A i o) {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ)
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (b : StripW1p δ C.planes 4) (hb : b ∈ C.chart.region) (hz : C.chart.sectionMap b = 0) :
    IsWeakCauchyRiemannOn 4 JainFirst.Native.StripAnalysis.complexClosedStrip
      (fun z x ↦ mixedStageCompatibleCoreSpatialPrincipal G φ axes (core u) A.complexStructure
        (C.background (z.re, z.im), x))
      (fun z x ↦ -mixedStageCompatibleCoreSpatialZerothResidual G φ axes (core u) A.complexStructure
        (C.background (z.re, z.im), x))
      (fun z ↦ C.tube.fullBoundedValue b (z.re, z.im)) := by
  have hδ : 0 < δ := (completedPhysicalSection_weight_pos G φ u C)
  have hbS : b ∈ C.tube.region := hb
  have hzero : C.tube.spatialSection C.background C.domain C.domain_open
      (mixedStageCompatibleCoreSpatialPrincipal G φ axes (core u) A.complexStructure)
      (mixedStageCompatibleCoreSpatialZerothResidual G φ axes (core u) A.complexStructure)
      C.principal_smooth C.residual_smooth b = 0 :=
    completedPhysicalSection_chart_zero G φ u C b hz
  exact C.tube.spatialSection_zero_isWeakCauchyRiemannOn
    C.background C.domain C.domain_open
    (mixedStageCompatibleCoreSpatialPrincipal G φ axes (core u) A.complexStructure)
    (mixedStageCompatibleCoreSpatialZerothResidual G φ axes (core u) A.complexStructure)
    C.principal_smooth C.residual_smooth hδ.le C.background_mem
    (completedPhysicalSection_base_zero G φ u C hH) b hbS hzero


private theorem completedPhysicalSection_region_norm
    {axes : Dt → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} (u : Strip A i o) {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ)
    (b : StripW1p δ C.planes 4) (hb : b ∈ C.chart.region) :
    ‖C.tube.fullBoundedValue b‖ < C.tube.radius := by
  have h : b ∈ C.tube.region := hb
  rw [C.tube.region_eq_fullBoundedValue_preimage, mem_preimage, mem_ball_zero_iff] at h
  exact h


private theorem completedPhysicalSection_finite_support
    {axes : Dt → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} (u : Strip A i o) {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ)
    (b : StripW1p δ C.planes 4) (hb : b ∈ C.chart.region) (side : Bool) (s : ℝ) :
    stripMap (C.tube.map b) (s, if side then 1 else 0) ∈
      range (boundaryEmbedding G φ stage side) := by
  let w : Point := (s, if side then 1 else 0)
  have hw : w ∈ Floer.closedStrip := by cases side <;> simp [w, Floer.closedStrip]
  have hδ : 0 < δ := (completedPhysicalSection_weight_pos G φ u C)
  have hbS : b ∈ C.tube.region := hb
  have hp := C.tube.value_mem_movingPlane_of_region hδ.le hbS side s hw
  have hread : C.tube.fullBoundedValue b w = C.tube.value b ⟨w, hw⟩ := by
    rw [C.tube.fullBoundedValue_apply]
    exact congrArg (C.tube.value b) (Subtype.ext (closedStripValuePoint_coe hw))
  rw [C.tube.stripMap_eq_tube_fullBoundedValue hbS hw]
  apply trace G φ axes u C.frame C.tube C.compactTube_eq side s (C.tube.fullBoundedValue b w)
  exact hread.symm ▸ hp


private theorem completedPhysicalSection_zero_bootstrap
    {axes : Dt → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} (u : Strip A i o) {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ)
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (b : StripW1p δ C.planes 4) (hb : b ∈ C.chart.region) (hz : C.chart.sectionMap b = 0) :
    ContDiffOn ℝ ∞ (C.tube.fullBoundedValue b : Point → Fibre) Floer.closedStrip ∧
      ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞ (stripMap (C.chart.map b)) Floer.closedStrip ∧
      (b.val : Point → Fibre × Fibre × Fibre) =ᵐ[(volume : Measure Point).restrict Floer.openStrip]
        stripJet δ (C.tube.fullBoundedValue b : Point → Fibre) ∧
      b ∈ C.chart.core ∧ (∀ w ∈ Floer.openStrip, stripResidual A (C.chart.map b) w = 0) := by
  let : IsManifold (mixedStageBoundaryBrane G φ stage false).model ∞
      (mixedStageBoundaryBrane G φ stage false).carrier :=
    (mixedStageBoundaryBrane_valid G φ stage false).1
  let : IsManifold (mixedStageBoundaryBrane G φ stage true).model ∞
      (mixedStageBoundaryBrane G φ stage true).carrier :=
    (mixedStageBoundaryBrane_valid G φ stage true).1
  let : (mixedStageBoundaryBrane G φ stage false).model.Boundaryless :=
    mixedStageBoundaryBrane_boundaryless G φ stage false
  let : (mixedStageBoundaryBrane G φ stage true).model.Boundaryless :=
    mixedStageBoundaryBrane_boundaryless G φ stage true
  exact completedWeakZero_regular
    (I₀ := (mixedStageBoundaryBrane G φ stage false).model)
    (N₀ := (mixedStageBoundaryBrane G φ stage false).carrier)
    (I₁ := (mixedStageBoundaryBrane G φ stage true).model)
    (N₁ := (mixedStageBoundaryBrane G φ stage true).carrier)
    (ambientGeometry axes A hH) C.tube hω
    (boundaryEmbedding G φ stage false) (boundaryEmbedding G φ stage true)
    (boundaryEmbedding_lagrangian G φ stage false) (boundaryEmbedding_lagrangian G φ stage true)
    (boundary_half_dimension G φ stage false) (boundary_half_dimension G φ stage true)
    (fun w x ↦ mixedStageCompatibleCoreSpatialPrincipal G φ axes (core u) A.complexStructure
      (C.background w, x))
    (fun w x ↦ mixedStageCompatibleCoreSpatialZerothResidual G φ axes (core u) A.complexStructure
      (C.background w, x))
    C.tube.radius C.tube.radius_pos le_rfl
    (C.principal_smooth.comp (completedPhysicalSection_feature_product_smooth G φ u C)
      (fun q hq ↦ ⟨C.background_mem (subset_closure (mem_range_self q.1)), hq.2⟩))
    (C.residual_smooth.comp (completedPhysicalSection_feature_product_smooth G φ u C)
      (fun q hq ↦ ⟨C.background_mem (subset_closure (mem_range_self q.1)), hq.2⟩))
    (completedPhysicalSection_coefficients G φ u C hH) (completedPhysicalSection_weight_pos G φ u C).le b hb
    (completedPhysicalSection_region_norm G φ u C b hb)
    (completedPhysicalSection_zero_weak G φ u C hH b hb hz)
    (fun s ↦ completedPhysicalSection_finite_support G φ u C b hb false s)
    (fun s ↦ completedPhysicalSection_finite_support G φ u C b hb true s)
    (physicalReadout G φ axes u C.frame C.tube C.compactTube_eq hH b hb)

/-- Every zero in the entire original completed section region has its
literal smooth physical map, the true equation, both full brane boundaries
and the original full ordered chord ends. -/

theorem completedPhysicalSection_zero_recovery
    {axes : Dt → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} (u : Strip A i o) {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ)
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (b : StripW1p δ C.planes 4) (hb : b ∈ C.chart.region) (hz : C.chart.sectionMap b = 0) :
    ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞ (stripMap (C.chart.map b)) Floer.closedStrip ∧
      (∀ w ∈ Floer.openStrip, stripResidual A (C.chart.map b) w = 0) ∧
      (∀ s : ChordInterval, C.chart.map b (s, chordStart) ∈ G.vertexConstraint) ∧
      (∀ s : ChordInterval, C.chart.map b (s, chordFinish) ∈ edgeStage stage) ∧
      (∀ t : ChordInterval, C.chart.map b (chordStart, t) = o.val t ∧
        C.chart.map b (chordFinish, t) = i.val t) := by
  obtain ⟨_, hsmooth, _, _, hEq⟩ := completedPhysicalSection_zero_bootstrap G φ u C hH b hb hz
  have hδ : 0 < δ := (completedPhysicalSection_weight_pos G φ u C)
  have hbS : b ∈ C.tube.region := hb
  have hstart := fun t ↦ (C.ends_fixed b t).1
  have hfinish := fun t ↦ (C.ends_fixed b t).2
  have hboundary (side : Bool) (s : ℝ) :
      C.tube.map b (stripParameter s, if side then chordFinish else chordStart) ∈
        (if side then edgeStage stage else G.vertexConstraint) := by
    let w : Point := (s, if side then 1 else 0)
    have hw : w ∈ Floer.closedStrip := by cases side <;> simp [w, Floer.closedStrip]
    have hp := C.tube.value_mem_movingPlane_of_region hδ.le hbS side s hw
    have ht : chordParameter (if side then (1 : ℝ) else 0) =
        (if side then chordFinish else chordStart) := by
      cases side <;> apply Subtype.ext <;> norm_num [projIcc]
    have htrace := trace G φ axes u C.frame C.tube C.compactTube_eq side s
      (C.tube.value b ⟨w, hw⟩) hp
    have hmap := C.tube.stripMap_eq_tube hbS hw
    change C.tube.map b (stripParameter s, chordParameter (if side then 1 else 0)) = _ at hmap
    rw [ht] at hmap
    rw [hmap]
    cases side
    · change C.tube.tube (w, C.tube.value b ⟨w, hw⟩) ∈
        (graphBranes G φ Floer.V2.Label.vertex).support at htrace
      rwa [graphBranes_support] at htrace
    · change C.tube.tube (w, C.tube.value b ⟨w, hw⟩) ∈ (nativeStageBrane stage).support at htrace
      rwa [nativeStageBrane_support] at htrace
  exact ⟨hsmooth, hEq,
    compact_side_of_finite G u (C.chart.map b) hstart hfinish false (hboundary false),
    compact_side_of_finite G u (C.chart.map b) hstart hfinish true (hboundary true),
    fun t ↦ ⟨(hstart t).trans (u.atOutput t), (hfinish t).trans (u.atInput t)⟩⟩

/-- The arbitrary-zero recovery action for exactly the selected section of
the supplied member, weight, stage and centre. No new section is selected. -/

theorem selectedSection_zero_recovery
    {axes : Dt → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (family : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ family δ) {stage : Finset E} (hs : stage ≠ ∅)
    {i o : mixedStageChord G (family.data stage) stage} (u : Strip (family.data stage) i o)
    (b : StripW1p δ (selectedSection G φ family hw hs u).planes 4)
    (hb : b ∈ (selectedSection G φ family hw hs u).chart.region)
    (hz : (selectedSection G φ family hw hs u).chart.sectionMap b = 0) :
    ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞
      (stripMap ((selectedSection G φ family hw hs u).chart.map b)) Floer.closedStrip ∧
      (∀ w ∈ Floer.openStrip,
        stripResidual (family.data stage) ((selectedSection G φ family hw hs u).chart.map b) w = 0) ∧
      (∀ s : ChordInterval, (selectedSection G φ family hw hs u).chart.map b
        (s, chordStart) ∈ G.vertexConstraint) ∧
      (∀ s : ChordInterval, (selectedSection G φ family hw hs u).chart.map b
        (s, chordFinish) ∈ edgeStage stage) ∧
      (∀ t : ChordInterval, (selectedSection G φ family hw hs u).chart.map b
        (chordStart, t) = o.val t ∧ (selectedSection G φ family hw hs u).chart.map b
        (chordFinish, t) = i.val t) := by
  have hHeight : HeightStage G stage := by
    refine ⟨hs, ?_⟩
    rintro ⟨rfl, hd⟩
    exact (@IsEmpty.false _ (hw.2.2 hd) i).elim
  exact completedPhysicalSection_zero_recovery G φ u (selectedSection G φ family hw hs u)
    (family.height stage hHeight) b hb hz


end JainFirst.Pairwise.SelectedStageZero
