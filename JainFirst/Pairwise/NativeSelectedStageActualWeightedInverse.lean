module

public import JainFirst.Pairwise.NativeSelectedStageInverseCoverage
public import JainFirst.Pairwise.NativeSelectedStageInverseTopology
public import JainFirst.Unconditional.SelectedEndJets.ConsumerFit
import all JainFirst.Unconditional.SelectedSection.Interfaces
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import Mathlib.Topology.ContinuousMap.Compact

/-! Continuous recovery of nearby actual strips of the selected original
ordinary-stage family in its exact retained completed section. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedStageInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.SelectedEndJets
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Ambient" => (D → Vec3)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Maps" => C(Square,Pt)
local notation "σ" => sphereProductForm D
local notation "ι" => sphereProductInclusion D

local instance actualWeightedInverseExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local instance actualWeightedInverseManifold : IsManifold (sphereProductModel D) ∞ Pt :=
  TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

/-- Transport pointwise ambient coverage to one open native compact-map
neighbourhood, before specializing any large completed chart. -/
private theorem native_map_neighbourhood_of_coverage
    {X Y M W T : Type*} [MetricSpace M] [NormedAddCommGroup W] [Zero Y]
    (physical : X → C(Square,M)) (sec : X → Y) (K : Set X)
    (maps : T → C(Square,M)) (u : T) (incl : C(M,W)) {ε : ℝ} (hε : 0 < ε)
    (hSolve : ∀ v : T, (∀ q : Square, ‖incl (maps v q) - incl (maps u q)‖ < ε) →
      ∃ b : X, b ∈ K ∧ physical b = maps v ∧ sec b = 0) :
    ∃ U : Set C(Square,M), IsOpen U ∧ maps u ∈ U ∧
      ∀ m ∈ U, (∃ v : T, maps v = m) →
        ∃ b : X, b ∈ K ∧ physical b = m ∧ sec b = 0 := by
  let U := incl.comp ⁻¹' ball (incl.comp (maps u)) ε
  refine ⟨U,isOpen_ball.preimage (ContinuousMap.continuous_postcomp incl),mem_ball_self hε,?_⟩
  intro m hm hActual
  obtain ⟨v,hv⟩ := hActual
  have hεm : incl.comp (maps v) ∈ ball (incl.comp (maps u)) ε := hv.symm ▸ hm
  have hClose (q : Square) : ‖incl (maps v q) - incl (maps u q)‖ < ε := by
    have hh := (ContinuousMap.dist_apply_le_dist
      (f := incl.comp (maps v)) (g := incl.comp (maps u)) q).trans_lt (mem_ball.mp hεm)
    change dist (incl (maps v q)) (incl (maps u q)) < ε at hh
    simpa only [dist_eq_norm] using hh
  obtain ⟨b,hb,hbmap,hZero⟩ := hSolve v hClose
  exact ⟨b,hb,hbmap.trans hv,hZero⟩

/-- Pure topology: an embedded zero carrier and actual-map coverage
produce one continuous inverse. Keep every chart operation abstract. -/
private theorem actual_inverse_of_embedding_and_coverage
    {X Y M : Type*} [TopologicalSpace X] [TopologicalSpace M] [Zero X] [Zero Y]
    (physical : X → M) (sec : X → Y) (K : Set X) (centre : M) (Actual : M → Prop)
    (V : Set M) (hV : IsOpen V) (hV0 : centre ∈ V)
    (hEmbed : IsEmbedding (fun b : {b : X // b ∈ K ∧ physical b ∈ V ∧ sec b = 0} ↦ physical b.val))
    (U : Set M) (hU : IsOpen U) (hU0 : centre ∈ U)
    (hCover : ∀ m ∈ U, Actual m → ∃ b : X, b ∈ K ∧ physical b = m ∧ sec b = 0)
    (hZeroK : (0 : X) ∈ K) (hZeroMap : physical 0 = centre) (hZeroSec : sec 0 = 0) :
    ∃ O : Set M, IsOpen O ∧ centre ∈ O ∧
      ∃ read : {m : M // m ∈ O ∧ Actual m} → X,
        Continuous read ∧ (∀ m, m.val = centre → read m = 0) ∧
        ∀ m, read m ∈ K ∧ physical (read m) = m.val ∧ sec (read m) = 0 ∧
          ∀ b : X, b ∈ K → physical b = m.val → sec b = 0 → read m = b := by
  let O := V ∩ U
  let A₀ : Set M := {m | m ∈ O ∧ Actual m}
  let S := {b : X // b ∈ K ∧ physical b ∈ V ∧ sec b = 0}
  let map (b : S) := physical b.val
  have hMap (m : A₀) : ∃ b : S, map b = m.val := by
    obtain ⟨b,hb,hm,hz⟩ := hCover m.val m.property.1.2 m.property.2
    exact ⟨⟨b,hb,hm.symm ▸ m.property.1.1,hz⟩,hm⟩
  let lift (m : A₀) : S := Classical.choose (hMap m)
  have hLift (m : A₀) : map (lift m) = m.val := Classical.choose_spec (hMap m)
  have hEq : map ∘ lift = (Subtype.val : A₀ → M) := funext hLift
  have hInd : IsEmbedding map := hEmbed
  have hCont : Continuous lift := hInd.isInducing.continuous_iff.2 (hEq.symm ▸ continuous_subtype_val)
  have hUnique (m : A₀) (b : X) (hb : b ∈ K) (hm : physical b = m.val) (hz : sec b = 0) :
      (lift m).val = b := by
    let b' : S := ⟨b,hb,hm.symm ▸ m.property.1.1,hz⟩
    exact congrArg Subtype.val (hInd.injective ((hLift m).trans hm.symm) : lift m = b')
  refine ⟨O,hV.inter hU,⟨hV0,hU0⟩,Subtype.val ∘ lift,
    continuous_subtype_val.comp hCont,?_,?_⟩
  · intro m hm
    exact hUnique m 0 hZeroK (hZeroMap.trans hm.symm) hZeroSec
  intro m
  exact ⟨(lift m).property.1,hLift m,(lift m).property.2.2,hUnique m⟩

/-- The actual same-ended native maps in a genuine open neighbourhood
lift continuously, through zero, to zeros in this exact completed section.
The full retained region is used in the inverse uniqueness statement. -/
theorem exists_completedPhysicalSection_actualWeightedInverse
    {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} (u : Strip A i o) {δ rate : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ : δ < rate)
    (C : CompletedPhysicalSection G φ axes u δ) (hFred : C.linearization.IsFredholm)
    (hEnds : AmbientEndJets G A stage i o rate) :
    ∃ O : Set Maps, IsOpen O ∧ u.map ∈ O ∧
      ∃ read : {m : Maps // m ∈ O ∧ ∃ v : Strip A i o, v.map = m} → StripW1p δ C.planes 4,
        Continuous read ∧ (∀ m, m.val = u.map → read m = 0) ∧
        ∀ m, read m ∈ C.chart.region ∧ C.chart.map (read m) = m.val ∧ C.chart.sectionMap (read m) = 0 ∧
          ∀ b : StripW1p δ C.planes 4, b ∈ C.chart.region →
            C.chart.map b = m.val → C.chart.sectionMap b = 0 → read m = b := by
  obtain ⟨V,hV,hV0,hEmbed⟩ :=
    exists_nativeZeroTopology G φ C hδ₀ hFred
  obtain ⟨ε,hε,hSolve⟩ := exists_nativeNear_actual_zero G φ u hδ₀ hδ hEnds C
  let incl : C(Pt,Ambient) := ⟨ι,continuous_pi fun d ↦ (continuous_apply d).subtype_val⟩
  obtain ⟨U,hU,hU0,hCover⟩ := native_map_neighbourhood_of_coverage C.chart.map C.chart.sectionMap
    C.chart.region (fun v : Strip A i o ↦ v.map) u incl hε hSolve
  exact actual_inverse_of_embedding_and_coverage C.chart.map C.chart.sectionMap C.chart.region u.map
    (fun m ↦ ∃ v : Strip A i o, v.map = m) V hV hV0 hEmbed U hU hU0 hCover
    C.tube.zero_mem_region C.chart_centre.2.1 C.chart_centre.2.2


/-- Full selected-stage action. The family P, its one StageWeight δ, the
original datum and chords, and the selected frame/tube/region/section all
remain literal. No inverse, weighted closeness or zero-H datum is supplied. -/
theorem exists_nativeSelectedStage_actualWeightedInverse {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o) :
    let C := selectedSection G φ P hw hs u
    ∃ O : Set Maps, IsOpen O ∧ u.map ∈ O ∧
      ∃ read : {m : Maps // m ∈ O ∧ ∃ v : Strip (P.data s) i o, v.map = m} →
          StripW1p δ C.planes 4,
        Continuous read ∧ (∀ m, m.val = u.map → read m = 0) ∧
        ∀ m, read m ∈ C.chart.region ∧ C.chart.map (read m) = m.val ∧ C.chart.sectionMap (read m) = 0 ∧
          ∀ b : StripW1p δ C.planes 4, b ∈ C.chart.region →
            C.chart.map b = m.val → C.chart.sectionMap b = 0 → read m = b := by
  obtain ⟨rate,_,hδr,_,hAmbient,_⟩ := memberEndJets_of_stageWeight G φ P hw s hs i o
  exact exists_completedPhysicalSection_actualWeightedInverse G φ u hw.1.le hδr
    (selectedSection G φ P hw hs u) (selectedSection_fredholm G φ P hw hs u).1 hAmbient

end JainFirst.Pairwise.NativeSelectedStageInverse
