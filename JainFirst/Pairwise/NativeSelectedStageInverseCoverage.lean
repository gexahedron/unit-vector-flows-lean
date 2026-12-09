module

public import JainFirst.Unconditional.StageRegularity.Readout.WeightedCoverage
public import JainFirst.Unconditional.SelectedSection.ConsumerFit
public import JainFirst.Unconditional.SelectedEndJets.Interfaces
public import JainFirst.Native.StripAnalysis.DifferenceDecay
public import JainFirst.Native.StripAnalysis.DecayingMembership
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation
import all JainFirst.Pairwise.MixedStageCompatibleCoreMap
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialPlanes
import all JainFirst.Unconditional.SelectedSection.Interfaces
import all JainFirst.NativeInterface.V2.Strips
import all Mathlib.MeasureTheory.Function.LpSpace.Basic
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all Mathlib.Basic.Real.Basic

/-! Native map neighbourhoods are covered by the original completed tube.
The common original chord profiles cancel before applying the same growing
weight. The finite inverse and reverse trace are those of the retained tube. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedStageInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis JainFirst.Analysis
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.SelectedEndJets
open JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "σ" => sphereProductForm D
local notation "ι" => sphereProductInclusion D
local notation "μ" => (volume.restrict openStrip : Measure Point)

local instance inverseCoverageExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section AbstractRealization

variable {F H M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {i o : HamiltonianChord A L₀ L₁} {δ : ℝ} {lower upper : BraneData I M}

/-- Project the core inclusion before instantiating the large retained chart. -/
private theorem coreSubset_of_sectionRealized (c : StripSectionChart A i o 4 δ)
    (h : c.SectionRealized A i o lower upper) : c.core ⊆ c.region :=
  h.2.2.2.2.2.1

/-- Project the exact physical residual formula at an abstract chart. -/
private theorem coreResidual_of_sectionRealized (c : StripSectionChart A i o 4 δ)
    (h : c.SectionRealized A i o lower upper) (b : StripW1p δ c.planes 4) (hb : b ∈ c.core) :
    (c.sectionMap b : Point → F) =ᵐ[μ]
      (fun z ↦ Real.exp (δ * |z.1|) • c.frame b z (stripResidual A (c.map b) z)) :=
  (h.2.2.2.2.2.2.2.2.2.1 b hb).2

/-- The actual Hamiltonian equation makes the represented core state a
zero; all chart operations remain abstract during this proof. -/
private theorem section_zero_of_chart_actual_map (c : StripSectionChart A i o 4 δ)
    (h : c.SectionRealized A i o lower upper) (v : Strip A i o)
    (b : StripW1p δ c.planes 4) (hb : b ∈ c.core) (hm : c.map b = v.map) :
    c.sectionMap b = 0 := by
  have hAE := coreResidual_of_sectionRealized c h b hb
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [hAE,ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
    with z hz hzOpen
  have he : stripResidual A (c.map b) z = 0 := by
    rw [hm]
    exact v.equation z hzOpen
  simpa only [he,map_zero,smul_zero,Pi.zero_apply] using hz

end AbstractRealization

/-- Every two actual strips with the same original chords have a difference
in the unchanged growing weighted first-jet space. -/
theorem ambientDifference_memLp {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {δ rate : ℝ} (hδ : δ < rate)
    (hEnd : AmbientEndJets G A stage i o rate) (u v : Strip A i o) :
    MemLp (stripJet δ (fun z : Point ↦ ι (stripMap v.map z) - ι (stripMap u.map z))) 4 μ := by
  let f : Point → Ambient := ι ∘ stripMap v.map
  let g : Point → Ambient := ι ∘ stripMap u.map
  let ends (out : Bool) (z : Point) := ι ((if out then o else i).val (chordParameter z.2))
  have hf : ContDiffOn ℝ ∞ f Floer.closedStrip :=
    ((sphereProductInclusion_contMDiff D).comp_contMDiffOn v.smooth).contDiffOn
  have hg : ContDiffOn ℝ ∞ g Floer.closedStrip :=
    ((sphereProductInclusion_contMDiff D).comp_contMDiffOn u.smooth).contDiffOn
  have hends (out : Bool) : ContDiffOn ℝ ∞ (ends out) Floer.closedStrip :=
    (((sphereProductInclusion_contMDiff D).comp_contMDiffOn
      (if out then o else i).property.2.2.1).contDiffOn).comp contDiffOn_snd (fun _ hz ↦ hz)
  have hcut (w : Strip A i o) (out : Bool) (k : ℕ) := hEnd w out k
  have hbound (w : Strip A i o) (out : Bool) (k : ℕ) :
      ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ z ∈ Floer.closedStrip,
        (if out then z.1 ≤ -R else R ≤ z.1) →
        ‖iteratedFDerivWithin ℝ k ((ι ∘ stripMap w.map) - ends out) Floer.closedStrip z‖ ≤
          C * Real.exp (-rate * |z.1|) := by
    obtain ⟨C,R,hC,hR,hb⟩ := hcut w out k
    exact ⟨C,R,hC,hR,fun z hz hs ↦ hb z.1 z.2 hz hs⟩
  obtain ⟨B,R,_,_,hB⟩ := exists_strip_firstJet_decay_of_jets (f-g) rate
    (exists_stripDifference_jet_decay f g ends hf hg hends rate (hbound v) (hbound u))
  apply memLp_stripJet_of_exp_decay hδ (f-g) ((hf.sub hg).of_le (by simp)) (C := B) (R := R) ?_ 4
  intro z hz hR
  let L := fderivWithin ℝ (f-g) Floer.closedStrip z
  have hds : ‖L (1,0)‖ ≤ ‖L‖ := by simpa [Prod.norm_def] using L.le_opNorm (1,0)
  have hdt : ‖L (0,1)‖ ≤ ‖L‖ := by simpa [Prod.norm_def] using L.le_opNorm (0,1)
  have hv : ‖(f-g) z‖ ≤ ‖(f-g) z‖ + ‖L‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hD : ‖L‖ ≤ ‖(f-g) z‖ + ‖L‖ := le_add_of_nonneg_left (norm_nonneg _)
  exact (max_le hv (max_le (hds.trans hD) (hdt.trans hD))).trans
    (by simpa only [neg_mul] using hB z hz hR)

/-- Uniform native closeness, together with actual weighted membership
(derived above for original same-ended strips), produces a smooth-core
state in the unchanged retained tube. No weighted smallness is required. -/
theorem exists_nativeNear_state {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} (u : Strip A i o) {δ : ℝ} (hδ : 0 ≤ δ)
    (C : CompletedPhysicalSection G φ axes u δ) :
    ∃ ε > (0 : ℝ), ∀ v : Strip A i o,
      (∀ q : Square, ‖ι (v.map q) - ι (u.map q)‖ < ε) →
      MemLp (stripJet δ (fun z : Point ↦ ι (stripMap v.map z) - ι (stripMap u.map z))) 4 μ →
      ∃ b : StripW1p δ C.planes 4, b ∈ C.chart.core ∧ C.chart.map b = v.map := by
  let m := MixedStageCompatibleCoreMap.ofStrip G u
  let a := mixedStageCompatibleCoreSpatialFeatures G axes m C.frame
  let χ := mixedStageCompatibleCoreSpatialFeatureMap G axes m C.frame
  obtain ⟨ρ,U,Q,hρ,hU,hKU,hQ,hzero,hRecover⟩ :=
    exists_mixedStageCompatibleCoreSpatialRecovery G φ axes m C.frame (half_pos C.tube.radius_pos)
  have hWide (q : Square) (y : Pt) (hy : ‖ι y - ι (m.map q)‖ < ρ) :
      Q (a q, ι y - ι (m.map q)) ∈ ball (0 : Fibre) C.tube.radius ∧
      mixedStageCompatibleCoreSpatialCompactTube G φ axes m C.frame
        (q,Q (a q, ι y - ι (m.map q))) = y :=
    ⟨ball_subset_ball (half_le_self C.tube.radius_pos.le) (hRecover q y hy).1,
      (hRecover q y hy).2⟩
  obtain ⟨ε,hε,_,hTrace⟩ := exists_mixedStageCompatibleCoreSpatialRecovery_boundary_radius
    G φ axes m C.frame C.tube C.compactTube_eq hρ Q hKU hQ.continuousOn hzero hWide
  obtain ⟨K,_,hCoord⟩ := exists_stripCoordinateJet_bound hU
    (isCompact_range (mixedStageCompatibleCoreSpatialFeatures G axes m C.frame).continuous) hKU hρ
    (contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes m C.frame)
    (fun z _ ↦ mem_range_self (stripParameter z.1,chordParameter z.2))
    (show 0 ≤ 2 * ‖C.background‖ by positivity)
    (fun _ hz ↦ norm_fderivWithin_mixedStageCompatibleCoreSpatialFeatureMap_le G axes m C.frame
      C.background C.background_eq hz)
    Q hQ (fun z _ ↦ hzero (stripParameter z.1,chordParameter z.2))
  let near := min (ρ/2) ε
  refine ⟨near,lt_min (half_pos hρ) hε,fun v hClose hDiff ↦ ?_⟩
  let w := MixedStageCompatibleCoreMap.ofStrip G v
  let e (z : Point) := ι (stripMap v.map z) - ι (stripMap u.map z)
  have he : ContDiffOn ℝ ∞ e Floer.closedStrip :=
    (((sphereProductInclusion_contMDiff D).comp_contMDiffOn v.smooth).contDiffOn).sub
      (((sphereProductInclusion_contMDiff D).comp_contMDiffOn u.smooth).contDiffOn)
  have hClose' (z : Point) : ‖e z‖ < near := hClose (stripParameter z.1,chordParameter z.2)
  let ξ (z : Point) := Q (χ z,e z)
  obtain ⟨hξ,hJetBound⟩ := hCoord e he
    (fun z _ ↦ (hClose' z).le.trans (min_le_left _ _))
  have hp₀ : chordParameter 0 = chordStart := projIcc_of_mem _ chordStart.property
  have hp₁ : chordParameter 1 = chordFinish := projIcc_of_mem _ chordFinish.property
  have hplanes (s : ℝ) : ξ (s,0) ∈ C.planes false s ∧ ξ (s,1) ∈ C.planes true s := by
    have h₀ := hTrace false s (w.map (stripParameter s,chordStart))
      (mixedStageCompatibleCoreMap_map_mem_boundaryBrane φ w false (stripParameter s))
    have h₁ := hTrace true s (w.map (stripParameter s,chordFinish))
      (mixedStageCompatibleCoreMap_map_mem_boundaryBrane φ w true (stripParameter s))
    have h₀' : ‖e (s,0)‖ < ε := by
      apply lt_of_lt_of_le (hClose' (s,0))
      exact min_le_right _ _
    have h₁' : ‖e (s,1)‖ < ε := by
      apply lt_of_lt_of_le (hClose' (s,1))
      exact min_le_right _ _
    constructor
    · change Q (a (stripParameter s,chordParameter 0),e (s,0)) ∈
        mixedStageCompatibleCoreSpatialPlanes G φ axes m C.frame false s
      rw [hp₀]
      change Q (a (stripParameter s,chordStart),
        ι (w.map (stripParameter s,chordStart)) - ι (m.map (stripParameter s,chordStart))) ∈
          mixedStageCompatibleCoreSpatialPlanes G φ axes m C.frame false s
      apply h₀
      change ‖ι (v.map (stripParameter s,chordStart)) - ι (u.map (stripParameter s,chordStart))‖ < ε
      simpa only [e,stripMap,hp₀] using h₀'
    · change Q (a (stripParameter s,chordParameter 1),e (s,1)) ∈
        mixedStageCompatibleCoreSpatialPlanes G φ axes m C.frame true s
      rw [hp₁]
      change Q (a (stripParameter s,chordFinish),
        ι (w.map (stripParameter s,chordFinish)) - ι (m.map (stripParameter s,chordFinish))) ∈
          mixedStageCompatibleCoreSpatialPlanes G φ axes m C.frame true s
      apply h₁
      change ‖ι (v.map (stripParameter s,chordFinish)) - ι (u.map (stripParameter s,chordFinish))‖ < ε
      simpa only [e,stripMap,hp₁] using h₁'
  obtain ⟨b,hbJet,_⟩ := exists_stripW1p_of_coordinateJet_bound δ C.planes 4 (by norm_num)
    ξ hξ hplanes hDiff (hJetBound δ)
  have hRecovered (z : Point) (hz : z ∈ Floer.closedStrip) :
      ξ z ∈ ball (0 : Fibre) (C.tube.radius/2) ∧ C.tube.tube (z,ξ z) = stripMap v.map z := by
    have h := hRecover (stripParameter z.1,chordParameter z.2) (stripMap v.map z)
      ((hClose' z).trans_le ((min_le_left _ _).trans (half_le_self hρ.le)))
    change ξ z ∈ ball (0 : Fibre) (C.tube.radius/2) ∧
      mixedStageCompatibleCoreSpatialCompactTube G φ axes m C.frame
        ((stripParameter z.1,chordParameter z.2),ξ z) = stripMap v.map z at h
    rw [← C.compactTube_eq,C.tube.compactTube_pullback] at h
    exact h
  have hbRegion : b ∈ C.tube.region := by
    rw [C.tube.region_eq_fullBoundedValue_preimage]
    change C.tube.fullBoundedValue b ∈ ball (0 : (Point →ᵇ Fibre)) C.tube.radius
    apply mem_ball_zero_iff.mpr
    have hv : ‖C.tube.fullBoundedValue b‖ ≤ C.tube.radius/2 := by
      apply (BoundedContinuousFunction.norm_le (half_pos C.tube.radius_pos).le).mpr
      intro z
      rw [C.tube.fullBoundedValue_apply,C.tube.value_smooth ξ b hξ hbJet]
      exact (mem_ball_zero_iff.mp (hRecovered _ (closedStripValuePoint z).property).1).le
    exact hv.trans_lt (half_lt_self C.tube.radius_pos)
  have hbCore : b ∈ C.tube.core :=
    C.tube.mem_core_of_fullBoundedValue_contDiffOn hδ hbRegion
      (hξ.congr (fun z hz ↦ C.tube.fullBoundedValue_smooth ξ b hξ hbJet hz))
  exact ⟨b,hbCore,C.tube.map_eq_of_smooth_representative b hbRegion ξ hξ hbJet v.map
    (fun z hz ↦ (hRecovered z hz).2)⟩

/-- A state in the retained smooth core representing an actual strip is
an exact zero of the original Hamiltonian section, with no zero-H change. -/
theorem section_zero_of_actual_map {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) (v : Strip A i o)
    (b : StripW1p δ C.planes 4) (hb : b ∈ C.chart.core) (hm : C.chart.map b = v.map) :
    C.chart.sectionMap b = 0 := by
  exact section_zero_of_chart_actual_map C.chart C.realized v b hb hm

/-- Every sufficiently native-close actual same-ended strip is an exact
zero of this retained completed section at the original weight. -/
theorem exists_nativeNear_actual_zero {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} (u : Strip A i o) {δ rate : ℝ}
    (hδ : 0 ≤ δ) (hδr : δ < rate) (hEnd : AmbientEndJets G A stage i o rate)
    (C : CompletedPhysicalSection G φ axes u δ) :
    ∃ ε > (0 : ℝ), ∀ v : Strip A i o,
      (∀ q : Square, ‖ι (v.map q) - ι (u.map q)‖ < ε) →
      ∃ b : StripW1p δ C.planes 4,
        b ∈ C.chart.region ∧ C.chart.map b = v.map ∧ C.chart.sectionMap b = 0 := by
  obtain ⟨ε,hε,hState⟩ := exists_nativeNear_state G φ u hδ C
  refine ⟨ε,hε,fun v hv ↦ ?_⟩
  obtain ⟨b,hb,hm⟩ := hState v hv (ambientDifference_memLp G hδr hEnd u v)
  exact ⟨b,coreSubset_of_sectionRealized C.chart C.realized hb,hm,
    section_zero_of_actual_map G φ C v b hb hm⟩

end JainFirst.Pairwise.NativeSelectedStageInverse
