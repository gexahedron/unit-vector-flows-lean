module

public import JainFirst.Analysis.RegionalZeroActionCurve
public import JainFirst.Analysis.SmoothRegionalPhaseFixing
public import JainFirst.Pairwise.NativeSelectedStageSmoothTranslation
public import JainFirst.Pairwise.NativeSelectedStageActualPhase
import all JainFirst.Unconditional.SelectedSection.Interfaces
import all JainFirst.Unconditional.SelectedEndJets.Interfaces
import all JainFirst.NativeInterface.V2.StripSpaces
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import Mathlib.Topology.ContinuousMap.Compact

/-! True original-frame translation orbits at every nearby zero of the
same retained selected section, with a smooth local phase fixing. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedStageCoverage

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.SelectedTranslation
open JainFirst.Unconditional.SelectedEndJets JainFirst.Unconditional.StageRegularity
open JainFirst.Pairwise.NativeSelectedStageShift JainFirst.Pairwise.NativeSelectedStageQuotient
open JainFirst.Pairwise.NativeSelectedStageSmooth

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local instance coverageOrbitExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem section_smooth
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
    {i o : HamiltonianChord A L₀ L₁} {δ : ℝ} {lower upper : BraneData I M}
    (c : StripSectionChart A i o 4 δ) (h : c.SectionRealized A i o lower upper) :
    ContDiffOn ℝ ∞ c.sectionMap c.region := h.2.2.2.2.2.2.2.1

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => D → UnitSphere
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Ambient" => D → Vec3
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Maps" => C(Square,Pt)
local notation "σ" => sphereProductForm D
local notation "ι" => sphereProductInclusion D
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

local instance coverageOrbitManifold : IsManifold (sphereProductModel D) ∞ Pt := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : D, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

/-- The SAME section and supplied phase have genuine original raw
translation orbits at every zero of one open ambient neighbourhood.
The full smooth action also supplies one jointly smooth phase fixing. -/
theorem exists_selectedStage_nearbyShiftOrbits
    {axes : D → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {stage : Finset E} (hs : stage ≠ ∅) {i o : mixedStageChord G (P.data stage) stage}
    (u : Strip (P.data stage) i o)
    (Q : ActualPhase (selectedSection G φ P hw hs u) (selectedOrbit G φ P hw hs u))
    (hOn : Surjective (selectedSection G φ P hw hs u).linearization) :
    let C := selectedSection G φ P hw hs u
    ∃ T : SmoothRegionalZeroAction C.chart.sectionMap C.linearization C.chart.region
        C.chart_centre.2.2 C.chart.map compactStripShift,
      Nonempty (SmoothRegionalPhaseFixing T Q.slice) ∧
      ∃ N : Set (StripW1p δ C.planes 4), IsOpen N ∧ 0 ∈ N ∧ N ⊆ Q.window ∧
        ∀ b ∈ N, C.chart.sectionMap b = 0 →
          ∃ orbit : StripW1p δ C.planes 4,
            (orbit.val : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
              stripJet δ (fun z ↦ C.chart.frame b z
                (mfderiv 𝓘(ℝ,Point) (sphereProductModel D) (stripMap (C.chart.map b)) z (1,0))) ∧
            Q.slice orbit ≠ 0 ∧ (fderiv ℝ C.chart.sectionMap b) orbit = 0 := by
  intro C
  let : CompleteSpace (StripW1p δ C.planes 4) := Submodule.topologicalClosure.completeSpace _
  let : CompleteSpace (StripW1p δ (selectedSection G φ P hw hs u).chart.planes 4) :=
    Submodule.topologicalClosure.completeSpace _
  refine Exists.elim (selectedSection_smoothLocalTranslation G φ P hw hs u hOn) fun T hT ↦ ?_
  have hTDeriv := hT.2
  have hFix : Nonempty (SmoothRegionalPhaseFixing T Q.slice) :=
    T.exists_smoothRegionalPhaseFixing Q.slice (selectedOrbit G φ P hw hs u)
      hTDeriv Q.slice_normalized
  refine Exists.elim (T.exists_regionalShiftCurves C.tube.region_isOpen) fun N₀ hN₀Spec ↦ ?_
  have hN₀ := hN₀Spec.1
  have hN₀0 := hN₀Spec.2.1
  have hN₀R := hN₀Spec.2.2.1
  have hCurves := hN₀Spec.2.2.2
  let m := MixedStageCompatibleCoreMap.ofStrip G u
  refine Exists.elim
    (exists_mixedStageCompatibleCoreSpatialRecovery G φ axes m C.frame C.tube.radius_pos)
    fun ρ hρSpec ↦ Exists.elim hρSpec fun U hUSpec ↦ Exists.elim hUSpec fun R hRSpec ↦ ?_
  have hρ := hRSpec.1
  have hU := hRSpec.2.1
  have hFeat := hRSpec.2.2.1
  have hR := hRSpec.2.2.2.1
  have hRecover := hRSpec.2.2.2.2.2
  let inclusion : C(Pt,Ambient) := ⟨ι,(sphereProductInclusion_contMDiff D).continuous⟩
  let close : Set Maps := inclusion.comp ⁻¹' ball (inclusion.comp u.map) (ρ / 4)
  have hClose : IsOpen close := isOpen_ball.preimage (ContinuousMap.continuous_postcomp inclusion)
  let positive : Set Maps := {v | 0 < deriv (fun a ↦ Q.phase a v) 0}
  have hPositive : IsOpen positive := isOpen_Ioi.preimage
    (Q.phase_deriv_continuous.comp (continuous_const.prodMk continuous_id))
  let K := N₀ ∩ Q.window
  have hK : IsOpen K := hN₀.inter Q.window_open
  have hKR : K ⊆ C.chart.region := fun _ hk ↦ hN₀R hk.1
  let N := K ∩ C.chart.map ⁻¹' (close ∩ positive)
  have hN : IsOpen N := (C.tube.continuousOn_map.mono hKR).isOpen_inter_preimage hK
    (hClose.inter hPositive)
  have hN0 : (0 : StripW1p δ C.planes 4) ∈ N := by
    refine ⟨⟨hN₀0,Q.window_zero⟩,?_,?_⟩
    · change inclusion.comp (C.chart.map 0) ∈ ball (inclusion.comp u.map) (ρ / 4)
      rw [C.chart_centre.2.1]
      exact mem_ball_self (by positivity)
    · change 0 < deriv (fun a ↦ Q.phase a (C.chart.map 0)) 0
      rw [C.chart_centre.2.1,Q.phase_slope.deriv]
      exact zero_lt_one
  refine Exists.elim (memberEndJets_of_stageWeight G φ P hw stage hs i o) fun rate hRateSpec ↦ ?_
  have hRate := hRateSpec.2.1
  have hEnd := hRateSpec.2.2.2.1
  refine ⟨T,hFix,N,hN,hN0,fun _ hb ↦ hb.1.2,?_⟩
  intro b hb hz
  have hbR : b ∈ C.chart.region := hKR hb.1
  refine Exists.elim (hCurves b hb.1.1 hz) fun g hgSpec ↦ ?_
  have hg0 : g 0 = b := hgSpec.1
  have hgSmooth : ContDiffAt ℝ ∞ g 0 := hgSpec.2.1
  have hg := hgSpec.2.2
  refine Exists.elim (exists_nativeStrip_of_selectedZero G φ P hw hs u b hbR hz) fun v hv ↦ ?_
  have hgNear : ∀ᶠ a : ℝ in 𝓝 0, g a ∈ Q.window :=
    hgSmooth.continuousAt.preimage_mem_nhds
      (Q.window_open.mem_nhds (show g 0 ∈ Q.window from hg0.symm ▸ hb.1.2))
  have hShiftCont : Continuous (fun a : ℝ ↦ inclusion.comp (compactStripShift a v.map)) :=
    (ContinuousMap.continuous_postcomp inclusion).comp (continuous_nativeShiftMaps G v)
  have hAt0 : inclusion.comp (compactStripShift 0 v.map) ∈
      ball (inclusion.comp u.map) (ρ / 2) := by
    rw [compactStripShift_zero,hv]
    exact ball_subset_ball (by linarith : ρ / 4 ≤ ρ / 2) hb.2.1
  have hNear : ∀ᶠ a : ℝ in 𝓝 0, ∀ z ∈ Floer.closedStrip,
      ‖ι (stripMap v.map (z + (a,0))) - ι (stripMap u.map z)‖ ≤ ρ / 2 := by
    have he := hShiftCont.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hAt0)
    filter_upwards [he] with a ha
    intro z _
    let q : Square := (stripParameter z.1,chordParameter z.2)
    have hh := (ContinuousMap.dist_apply_le_dist
      (f := inclusion.comp (compactStripShift a v.map)) (g := inclusion.comp u.map) q).trans_lt
      (mem_ball.mp ha)
    have hShift : stripMap (compactStripShift a v.map) z = stripMap v.map (z + (a,0)) := by
      rw [stripMap_compactStripShift]
      exact congrArg (stripMap v.map) (Prod.ext rfl (by simp only [Prod.snd_add, add_zero]))
    change dist (ι (stripMap (compactStripShift a v.map) z)) (ι (stripMap u.map z)) < ρ / 2 at hh
    rw [hShift,dist_eq_norm] at hh
    exact hh.le
  have hFamily : ∀ᶠ a : ℝ in 𝓝 0, g a ∈ C.tube.region ∧
      C.tube.map (g a) = compactStripShift a v.map ∧
      ∀ z ∈ Floer.closedStrip,
        ‖ι (stripMap v.map (z + (a,0))) - ι (stripMap u.map z)‖ ≤ ρ / 2 := by
    filter_upwards [hg,hNear] with a ha hnear
    refine ⟨ha.1,?_,hnear⟩
    rw [hv]
    exact ha.2.2
  refine Exists.elim (exists_mixedStagePhysicalShiftDerivative G φ axes (P.data stage)
    u v C.frame hw.1.le hRate (fun y _ ↦ hEnd y)
    C.tube C.compactTube_eq C.background C.background_eq hρ U hU hFeat R hR hRecover g hFamily)
    fun orbit hOrbit ↦ ?_
  have hDeriv := hOrbit.1
  have hRaw := hOrbit.2
  have hSmooth : ContDiffOn ℝ ∞ C.chart.sectionMap C.chart.region := section_smooth C.chart C.realized
  have hFD : HasFDerivAt C.chart.sectionMap (fderiv ℝ C.chart.sectionMap b) b :=
    ((hSmooth b hbR).contDiffAt (C.tube.region_isOpen.mem_nhds hbR)).differentiableAt
      (by simp) |>.hasFDerivAt
  have hSec := hFD.comp_hasDerivAt_of_eq 0 hDeriv hg0.symm
  have hSec0 : HasDerivAt (C.chart.sectionMap ∘ g) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : StripLp (E := Fibre) 4)).congr_of_eventuallyEq
      (hg.mono fun _ ha ↦ ha.2.1)
  have hPhase : HasDerivAt (fun a ↦ Q.phase a (C.chart.map b)) (Q.slice orbit) 0 := by
    apply (Q.slice.hasFDerivAt.comp_hasDerivAt 0 hDeriv).congr_of_eventuallyEq
    filter_upwards [hg,hgNear] with a ha hq
    rw [Q.phase_shift,← ha.2.2]
    exact Q.reads_slice (g a) hq
  have hPair : 0 < Q.slice orbit := hPhase.deriv ▸ hb.2.2
  refine ⟨orbit,?_,ne_of_gt hPair,hSec.unique hSec0⟩
  rw [hg0,hv] at hRaw
  exact hRaw

end JainFirst.Pairwise.NativeSelectedStageCoverage
