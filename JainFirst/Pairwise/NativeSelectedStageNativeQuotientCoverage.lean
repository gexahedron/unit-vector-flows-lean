module

public import JainFirst.Analysis.RepresentedZeroQuotientRestriction
public import JainFirst.Native.StripSlicedZeroCoordinates
public import JainFirst.Native.StripQuotientChartRetainedSlice
public import JainFirst.Native.StripCenterRegularNeighborhood
public import JainFirst.Pairwise.NativeSelectedStageNearbyShiftOrbit
public import JainFirst.Pairwise.NativeSelectedStageRepresentedQuotient
import all JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedSliceCarrier
import all JainFirst.Unconditional.SelectedSection.Interfaces
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.NativeInterface.V2.Strips
import Mathlib.Topology.ContinuousMap.Compact

/-! Smooth native quotient charts covering every original proper-stage
orbit, retaining the selected section and the one supplied phase slice. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedStageCoverage

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.SelectedTranslation
open JainFirst.Unconditional.StageRegularity JainFirst.Pairwise.NativeSelectedStageSmooth
open JainFirst.Pairwise.NativeSelectedStageQuotient

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => D → UnitSphere
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Square" => ChordInterval × ChordInterval
local notation "Maps" => C(Square,Pt)
local notation "σ" => sphereProductForm D
local notation "B₀" => graphBranes G φ JainFirst.Floer.V2.Label.vertex

local instance coverageExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance coverageManifold : IsManifold (sphereProductModel D) ∞ Pt := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : D, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

private theorem native_map_injective
    {A : StripData σ} {stage : Finset E} {i o : mixedStageChord G A stage} :
    Injective (fun v : Strip A i o ↦ v.map) := by
  intro v w h
  cases v
  cases w
  cases h
  rfl

/-- One complete native smooth slice at the supplied original centre.
The same phase and slice are retained, and the smooth finite slice and
phase fixer are constructed, rather than supplied as premises. -/
def SelectedNativeQuotientChartAt
    {axes : D → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {stage : Finset E} (hs : stage ≠ ∅) {i o : mixedStageChord G (P.data stage) stage}
    (u : Strip (P.data stage) i o) (hn : u.Nonstationary) : Prop :=
  let C := selectedSection G φ P hw hs u
  ∃ (Q : ActualPhase C (selectedOrbit G φ P hw hs u))
    (T : SmoothRegionalZeroAction C.chart.sectionMap C.linearization C.chart.region
      C.chart_centre.2.2 C.chart.map compactStripShift)
    (N : Set (StripW1p δ C.planes 4)) (c : StripChart (P.data stage) i o 4 δ),
    IsOpen N ∧ 0 ∈ N ∧ N ⊆ C.chart.region ∧
      c.toStripSectionChart = C.chart.restrict N ∧ HEq c.slice Q.slice ∧
      c.Realized (P.data stage) i o B₀ (nativeStageBrane stage) ∧
      stripPoint (P.data stage) i o ⟨u,hn⟩ ∈ c.quotientChart.target ∧
      Nonempty (SmoothRegionalPhaseFixing T Q.slice) ∧
      ∃ hz : c.sectionMap 0 = 0,
        let fs : c.slice.ker → StripLp (E := Fibre) 4 := fun b ↦ c.sectionMap b.val
        let Ds := (fderiv ℝ c.sectionMap 0).comp c.slice.ker.subtypeL
        FiniteDimensional ℝ Ds.ker ∧
          Nonempty (RegularZeroCoordinates fs Ds (Subtype.val ⁻¹' c.region) hz)

/-- Every regular nonstationary centre of the original member has a
literal realized quotient chart restricting exactly its retained C.
All nearby-zero orbits, indices and native representatives are proved. -/
theorem selectedSection_nativeQuotientChart
    {axes : D → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {stage : Finset E} (hs : stage ≠ ∅) {i o : mixedStageChord G (P.data stage) stage}
    (u : Strip (P.data stage) i o) (hn : u.Nonstationary)
    (hOn : Surjective (selectedSection G φ P hw hs u).linearization) :
    SelectedNativeQuotientChartAt G φ P hw hs u hn := by
  let C := selectedSection G φ P hw hs u
  let State := StripW1p δ C.planes 4
  let Native := {v : Strip (P.data stage) i o // v.Nonstationary}
  let v₀ : Native := ⟨u,hn⟩
  let m (v : Native) : Maps := v.val.map
  refine Exists.elim (exists_selectedStage_representedQuotient G φ P hw hs u hn)
    fun Q hQ ↦ Exists.elim hQ fun Nbh hNbhSpec ↦ Exists.elim hNbhSpec fun O hOSpec ↦ ?_
  have hNbh := hOSpec.1
  have huNbh := hOSpec.2.1
  have hO := hOSpec.2.2.1
  refine Exists.elim hOSpec.2.2.2.2.2 fun H hH ↦ ?_
  let B := mixedStageCobordismRelativePhaseWeightedCarrier Q.window Nbh
    C.chart.sectionMap Q.slice C.chart.map m
  refine Exists.elim (exists_selectedStage_nearbyShiftOrbits G φ P hw hs u Q hOn)
    fun T hT ↦ Exists.elim hT.2 fun Norbit hNorbitSpec ↦ ?_
  have hFix := hT.1
  have hNorbit := hNorbitSpec.1
  have hNorbit0 := hNorbitSpec.2.1
  have hNorbitQ := hNorbitSpec.2.2.1
  have hOrbit := hNorbitSpec.2.2.2
  refine Exists.elim
    (C.chart.exists_open_regular_neighborhood_of_center C.realized C.tube.zero_mem_region
      (C.hasFDerivAt.fderiv.symm ▸ (selectedSection_fredholm G φ P hw hs u).1)
      (C.hasFDerivAt.fderiv.symm ▸ hOn)) fun Nreg hNregSpec ↦ ?_
  have hNreg := hNregSpec.1
  have hNreg0 := hNregSpec.2.1
  have hReg := hNregSpec.2.2.2
  have hMapInd : IsInducing (fun v : Strip (P.data stage) i o ↦ v.map) := IsInducing.induced _
  have hmInd : IsInducing m := hMapInd.comp (IsInducing.induced _)
  refine Exists.elim (hmInd.isOpen_iff.mp hNbh) fun Ω hΩSpec ↦ ?_
  have hΩ := hΩSpec.1
  have hΩNbh := hΩSpec.2
  refine Exists.elim hn fun s hs₁ ↦ Exists.elim hs₁ fun s' hs₂ ↦
    Exists.elim hs₂ fun t hDistinct ↦ ?_
  let distinct : Set Maps := {f | f (stripParameter s,t) ≠ f (stripParameter s',t)}
  have hDistinctOpen : IsOpen distinct :=
    isOpen_ne_fun (continuous_eval_const _) (continuous_eval_const _)
  let K := Norbit ∩ Nreg
  have hK : IsOpen K := hNorbit.inter hNreg
  have hKR : K ⊆ C.chart.region := fun _ hb ↦ Q.window_region (hNorbitQ hb.1)
  let N := K ∩ C.chart.map ⁻¹' (Ω ∩ distinct)
  have hN : IsOpen N := (C.tube.continuousOn_map.mono hKR).isOpen_inter_preimage hK
    (hΩ.inter hDistinctOpen)
  have hN0 : (0 : State) ∈ N := by
    refine ⟨⟨hNorbit0,hNreg0⟩,?_,?_⟩
    · rw [C.chart_centre.2.1]
      exact show m v₀ ∈ Ω from (show v₀ ∈ m ⁻¹' Ω from hΩNbh.symm ▸ huNbh)
    · change C.chart.map 0 (stripParameter s,t) ≠ C.chart.map 0 (stripParameter s',t)
      rw [C.chart_centre.2.1]
      exact hDistinct
  have hNR : N ⊆ C.chart.region := fun _ hb ↦ hKR hb.1
  let Z := {b : State // b ∈ N ∧ C.chart.sectionMap b = 0}
  let rep (b : Z) : Strip (P.data stage) i o :=
    (exists_nativeStrip_of_selectedZero G φ P hw hs u b.val (hNR b.property.1) b.property.2).choose
  have hRepMap (b : Z) : (rep b).map = C.chart.map b.val :=
    (exists_nativeStrip_of_selectedZero G φ P hw hs u b.val (hNR b.property.1) b.property.2).choose_spec
  have hRepNon (b : Z) : (rep b).Nonstationary := by
    change ∃ (a a' : ℝ) (t : ChordInterval),
      (rep b).map (stripParameter a,t) ≠ (rep b).map (stripParameter a',t)
    rw [hRepMap]
    exact ⟨s,s',t,b.property.1.2.2⟩
  let r (b : Z) : Native := ⟨rep b,hRepNon b⟩
  have hrMap (b : Z) : (r b).val.map = C.chart.map b.val := hRepMap b
  have hrNbh (b : Z) : r b ∈ Nbh := by
    rw [← hΩNbh]
    change (r b).val.map ∈ Ω
    rw [hrMap]
    exact b.property.1.2.1
  have hB (x : State) (hx : x ∈ N) : x ∈ B ↔ C.chart.sectionMap x = 0 ∧ Q.slice x = 0 := by
    constructor
    · intro hb
      change x ∈ Q.window ∧ C.chart.sectionMap x = 0 ∧ Q.slice x = 0 ∧
        ∃ v ∈ Nbh, C.chart.map x = m v at hb
      exact ⟨hb.2.1,hb.2.2.1⟩
    · rintro ⟨hz,hslice⟩
      let b : Z := ⟨x,hx,hz⟩
      change x ∈ Q.window ∧ C.chart.sectionMap x = 0 ∧ Q.slice x = 0 ∧
        ∃ v ∈ Nbh, C.chart.map x = m v
      exact ⟨hNorbitQ hx.1.1,hz,hslice,r b,hrNbh b,(hrMap b).symm⟩
  let Zs := {b : Q.slice.ker // b.val ∈ N ∧ C.chart.sectionMap b.val = 0}
  let repr (b : Zs) := r ⟨b.val.val,b.property⟩
  have hQuotient : IsOpenEmbedding
      (fun b : Zs ↦ stripPoint (P.data stage) i o (repr b)) := by
    have h : IsOpenEmbedding (fun b : Zs ↦
        (H ⟨b.val.val,(hB _ b.property.1).2 ⟨b.property.2,b.val.property⟩⟩).val) :=
      isOpenEmbedding_representedZeroQuotient (X := State) C.chart.sectionMap Q.slice N hN B hB
        O hO H
    have he : (fun b : Zs ↦
        (H ⟨b.val.val,(hB _ b.property.1).2 ⟨b.property.2,b.val.property⟩⟩).val) =
        (fun b : Zs ↦ stripPoint (P.data stage) i o (repr b)) := by
      funext b
      exact hH _ (repr b) (hrNbh ⟨b.val.val,b.property⟩) (hrMap ⟨b.val.val,b.property⟩).symm
    exact (congrArg IsOpenEmbedding he).mp h
  have hCentre : v₀ ∈ range repr := by
    let b₀ : Zs := ⟨0,hN0,C.chart_centre.2.2⟩
    refine ⟨b₀,Subtype.ext ?_⟩
    apply native_map_injective G
    exact (hrMap ⟨b₀.val.val,b₀.property⟩).trans C.chart_centre.2.1
  let c₀ := C.chart.restrict N
  have hRealized : c₀.SectionRealized (P.data stage) i o B₀ (nativeStageBrane stage) :=
    C.realized.restrict hN hNR
  refine Exists.elim
    (c₀.exists_realized_stripChart_retaining_slice (P.data stage) i o Q.slice hRealized v₀ repr
      hCentre (fun b ↦ hrMap ⟨b.val.val,b.property⟩) hQuotient
      (fun b hb hz ↦ hOrbit b hb.1.1 hz) (fun b hb _ ↦ hReg b hb.1.2)) fun c hcSpec ↦ ?_
  have hc := hcSpec.1
  have hSlice := hcSpec.2.1
  have hReal := hcSpec.2.2.1
  have hTarget := hcSpec.2.2.2
  have hc0 : (0 : StripW1p δ c.planes 4) ∈ c.region := by
    rw [hc]
    exact hN0
  have hczero : c.sectionMap 0 = 0 := by
    rw [hc]
    exact C.chart_centre.2.2
  have hCoordinates := c.exists_sliced_regularZeroCoordinates hReal hc0 hczero
  exact ⟨Q,T,N,c,hN,hN0,hNR,hc,hSlice,hReal,hTarget,hFix,hczero,hCoordinates⟩

/-- The SAME supplied all-strip-regular member has the complete native
smooth slice at every nonstationary proper-stage centre. -/
theorem selectedMember_nativeQuotientCharts
    {axes : D → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    (hRegular : AllStripsRegular G φ P hw) :
    ∀ (stage : Finset E) (hs : stage ≠ ∅) (i o : mixedStageChord G (P.data stage) stage)
      (u : Strip (P.data stage) i o) (hn : u.Nonstationary),
      SelectedNativeQuotientChartAt G φ P hw hs u hn := by
  intro stage hs i o u hn
  exact selectedSection_nativeQuotientChart G φ P hw hs u hn (hRegular stage hs i o u)

set_option linter.unusedVariables false in
/-- Every point of every literal proper-stage native translation
quotient is covered by an actual realized chart at the original weight. -/
theorem selectedMember_nativeQuotientCoverage
    {axes : D → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    (hRegular : AllStripsRegular G φ P hw) :
    ∀ (stage : Finset E) (hs : stage ≠ ∅) (i o : mixedStageChord G (P.data stage) stage)
      (q : StripModuli i o), ∃ c : StripChart (P.data stage) i o 4 δ,
        c.Realized (P.data stage) i o B₀ (nativeStageBrane stage) ∧ q ∈ c.quotientChart.target := by
  intro stage hs i o q
  refine Quotient.inductionOn q ?_
  intro u
  obtain ⟨_,_,_,c,_,_,_,_,_,hReal,hTarget,_⟩ :=
    selectedMember_nativeQuotientCharts G φ P hw hRegular stage hs i o u.val u.property
  exact ⟨c,hReal,hTarget⟩

end JainFirst.Pairwise.NativeSelectedStageCoverage
