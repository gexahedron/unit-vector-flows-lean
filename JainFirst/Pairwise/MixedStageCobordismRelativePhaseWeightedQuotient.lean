module

public import JainFirst.Pairwise.MixedStageCobordismRelativeActualPhase
public import JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedActualInverse
public import JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedSliceCarrier
import all JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedSliceCarrier
public import JainFirst.Native.StripLocalPhaseQuotient
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Pairwise.CobordismFixedBoundaryNativeSectionOps
import Mathlib.Topology.ContinuousMap.Compact

/-! The genuine local topological translation quotient of actual nearby
fixed zero-H strips is an open neighbourhood modelled by the exact
linear phase-zero carrier of their original weighted chart. The
quotient and topology are unchanged, and no weak-zero converse or
smooth quotient is asserted. -/

public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 40000

local notation "Square" => ChordInterval × ChordInterval

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
  (F : CobordismFixedBoundaryAmbientFrame i u.map)
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}

local notation "Point" => ℝ × ℝ
local notation "Maps" => C(Square,M)
local notation "planes[" h₀ "," h₁ "]" => cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame h₀ h₁
local notation "NativeStrips" => Subtype (fun v : Strip A input output ↦ Floer.Strip.Nonstationary v)
local notation "Moduli" => Floer.StripModuli input output
local notation "ds" => ((1,0) : Point)
local notation "ν" => (volume.restrict openStrip : Measure Point)

local instance mixedStageCobordismRelativePhaseWeightedQuotientP4 : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

local notation "Features" => (CobordismFixedBoundaryFeatures E W)
local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)

local instance mixedStageCobordismRelativePhaseWeightedQuotientFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E
local instance mixedStageCobordismRelativePhaseWeightedQuotientOperatorFinite : FiniteDimensional ℝ (E →L[ℝ] W) :=
  ContinuousLinearMap.finiteDimensional
local instance mixedStageCobordismRelativePhaseWeightedQuotientFeatureFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Features) := ContinuousLinearMap.finiteDimensional
local instance mixedStageCobordismRelativePhaseWeightedQuotientJetsProper : ProperSpace Jets :=
  FiniteDimensional.proper ℝ Jets

set_option backward.isDefEq.respectTransparency true in
omit [I.Boundaryless] [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
  [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
private theorem phaseWeightedQuotient_centreZero {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes) : C.sectionMap 0 = 0 := by
  unfold CobordismFixedBoundarySpatialSectionData.sectionMap
  have H := SpatialStripTube.spatialSection_zero (E := E) (H := H) (M := M) (Z := Jets)
    (I := I) (δ := δ) (planes := planes) C.S C.background C.U C.U_open
    C.principal C.zerothResidual C.principal_smooth C.zerothResidual_smooth
  exact H

omit [I.Boundaryless] [FiniteDimensional ℝ E] [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
  [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
private theorem phaseWeightedQuotient_nativeStripMap_isEmbedding :
    IsEmbedding (fun v : NativeStrips ↦ v.val.map) := by
  have h : IsEmbedding (fun v : Strip A input output ↦ v.map) := by
    refine ⟨⟨rfl⟩,?_⟩
    intro g k h
    cases g
    cases k
    cases h
    rfl
  exact h.comp IsEmbedding.subtypeVal

/-- An open neighbourhood of the reference orbit in the literal original
translation quotient is homeomorphic to its actual linear phase-zero
weighted carrier. This is the same normalized phase, chart, completed
equation and original representative map; nothing is asserted about
nonactual completed zeros or smoothness of the quotient. -/
theorem exists_mixedStageCobordismRelativePhaseWeightedQuotient
    (hZero : ∀ t y, A.hamiltonian (t,y) = 0)
    (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
    (h₀ : ∀ s, u.map (s,chordStart) ∈ range j₀) (h₁ : ∀ s, u.map (s,chordFinish) ∈ range j₁)
    {δ rate : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ < rate)
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes[h₀,h₁])
    (hFred : C.linearization.IsFredholm)
    (x : Bool → M)
    (hEnds : ∀ (v : Strip A input output) (b : Bool),
      CobordismFixedBoundaryEndReadoutJets I (stripMap v.map) (x b) b rate)
    (hn : u.Nonstationary)
    (orbit : StripW1p δ planes[h₀,h₁] 4) (hNe : orbit ≠ 0)
    (hRaw : (orbit.val : Point → E × E × E) =ᵐ[ν]
      stripJet δ (fun z ↦ (F.frame (stripParameter z.1,chordParameter z.2)).symm
        (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z ds))) :
    ∃ (P : MixedStageCobordismRelativeActualPhase u C orbit) (V : Set NativeStrips) (O : Set Moduli),
      IsOpen V ∧ (⟨u,hn⟩ : NativeStrips) ∈ V ∧ IsOpen O ∧ stripPoint A input output ⟨u,hn⟩ ∈ O ∧
      let B := mixedStageCobordismRelativePhaseWeightedCarrier P.window V C.sectionMap P.slice
        C.S.map (fun v : NativeStrips ↦ v.val.map)
      (0 : StripW1p δ planes[h₀,h₁] 4) ∈ B ∧
        ∃ H : B ≃ₜ O, ∀ (b : B) (v : NativeStrips), v ∈ V → C.S.map b.val = v.val.map →
          (H b).val = stripPoint A input output v := by
  obtain ⟨P⟩ := exists_mixedStageCobordismRelativeActualPhase u C hδ₀ orbit hNe hRaw
  obtain ⟨U,hU,huU,read,hRead,hReadSpec⟩ :=
    exists_mixedStageCobordismRelativePhaseWeightedActualInverse u F hZero hRange₀ hRange₁
      h₀ h₁ hδ₀ hδ C hFred x hEnds
  let v₀ : NativeStrips := ⟨u,hn⟩
  let m (v : NativeStrips) : Maps := v.val.map
  have hm : IsEmbedding m := phaseWeightedQuotient_nativeStripMap_isEmbedding (A := A)
    (input := input) (output := output)
  let V₁ := m ⁻¹' U
  have hV₁ : IsOpen V₁ := hU.preimage hm.continuous
  let Actual : Set Maps := {m₀ | m₀ ∈ U ∧ ∃ v : Strip A input output, v.map = m₀}
  let toActual (v : V₁) : Actual := ⟨m v.val,v.property,v.val.val,rfl⟩
  have hA : Continuous toActual :=
    (hm.continuous.comp continuous_subtype_val).subtype_mk (fun v : V₁ ↦ (toActual v).property)
  let R₁ (v : V₁) := read (toActual v)
  have hR₁ : Continuous R₁ := hRead.comp hA
  let v₁ : V₁ := ⟨v₀,huU⟩
  have hCentre : C.sectionMap 0 = 0 := phaseWeightedQuotient_centreZero u F C
  have hR0 : R₁ v₁ = 0 :=
    (hReadSpec (toActual v₁)).2.2.2 0 C.S.zero_mem_region C.centre hCentre
  let U₀ : Set V₁ := R₁ ⁻¹' P.window
  let V₀ : Set NativeStrips := Subtype.val '' U₀
  have hV₀ : IsOpen V₀ := hV₁.isOpenMap_subtype_val U₀ (P.window_open.preimage hR₁)
  have hv₀ : v₀ ∈ V₀ := by
    refine ⟨v₁,?_,rfl⟩
    change R₁ v₁ ∈ P.window
    rw [hR0]
    exact P.window_zero
  have hD₀ : 0 < deriv (fun a ↦ P.phase a u.map) 0 := by
    rw [P.phase_slope.deriv]
    exact zero_lt_one
  obtain ⟨V,hV,hVu,hVV₀,hQuot⟩ := exists_stripPhase_openSlice A input output v₀
    P.phase P.phase_continuous P.phase_deriv_continuous P.phase_zero hD₀ P.phase_shift V₀ hV₀ hv₀
  have hSub : V ⊆ V₁ := by
    intro v hv
    obtain ⟨w,_,rfl⟩ := hVV₀ hv
    exact w.property
  let toV₁ (v : V) : V₁ := ⟨v.val,hSub v.property⟩
  let R (v : V) := R₁ (toV₁ v)
  have hR : Continuous R := hR₁.comp
    (continuous_subtype_val.subtype_mk (fun v : V ↦ (toV₁ v).property))
  have hWin (v : V) : R v ∈ P.window := by
    obtain ⟨w,hw,he⟩ := hVV₀ v.property
    have e : toV₁ v = w := Subtype.ext he.symm
    change R₁ (toV₁ v) ∈ P.window
    rw [e]
    exact hw
  have hSpec (v : V) : R v ∈ P.window ∧ C.S.map (R v) = m v.val ∧ C.sectionMap (R v) = 0 ∧
      ∀ b ∈ P.window, C.S.map b = m v.val → C.sectionMap b = 0 → R v = b := by
    have H := hReadSpec (toActual (toV₁ v))
    exact ⟨hWin v,H.2.1,H.2.2.1,fun b hb hbm hZ ↦ H.2.2.2 b (P.window_region hb) hbm hZ⟩
  obtain ⟨O,hO,hq₀,H,hH⟩ := exists_mixedStageCobordismRelativePhaseWeightedSliceHomeomorph
    P.window V C.sectionMap P.slice C.S.map m (P.phase 0) (stripPoint A input output)
    v₀ hVu P.phase_zero (C.S.continuousOn_map.mono P.window_region)
    hm P.reads_slice R hR hSpec hQuot
  refine ⟨P,V,O,hV,hVu,hO,hq₀,?_,H,hH⟩
  change (0 : StripW1p δ planes[h₀,h₁] 4) ∈ P.window ∧ C.sectionMap 0 = 0 ∧ P.slice 0 = 0 ∧
    ∃ v ∈ V, C.S.map 0 = m v
  exact ⟨P.window_zero,hCentre,map_zero P.slice,v₀,hVu,C.centre⟩

end JainFirst.Pairwise
