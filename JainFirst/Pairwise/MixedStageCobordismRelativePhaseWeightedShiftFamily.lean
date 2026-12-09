module

public import JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedActualInverse
public import JainFirst.Floer.StripLongitudinalShift
import all JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedQuotient

/-! The exact original weighted chart continuously lifts the genuine
physical longitudinal translation of one fixed zero-H strip. The
lifting is inside any chosen open state neighbourhood of its centre. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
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

local instance mixedStageCobordismRelativePhaseWeightedShiftFamilyP4 : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

/-- The actual weighted inverse supplies a continuous lifted curve of the
true physical translations through the original zero, with all
sufficiently small translations in the specified original chart window. -/
theorem exists_mixedStageCobordismRelativePhaseWeightedShiftFamily
    (hZero : ∀ t y, A.hamiltonian (t,y) = 0)
    (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
    (h₀ : ∀ s, u.map (s,chordStart) ∈ range j₀) (h₁ : ∀ s, u.map (s,chordFinish) ∈ range j₁)
    {δ rate : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ < rate)
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes[h₀,h₁])
    (hFred : C.linearization.IsFredholm)
    (x : Bool → M)
    (hEnds : ∀ (v : Strip A input output) (b : Bool),
      CobordismFixedBoundaryEndReadoutJets I (stripMap v.map) (x b) b rate)
    (window : Set (StripW1p δ planes[h₀,h₁] 4)) (hWindow : IsOpen window) (h0 : 0 ∈ window) :
    ∃ f : ℝ → StripW1p δ planes[h₀,h₁] 4, f 0 = 0 ∧ ContinuousAt f 0 ∧
      ∀ᶠ a in 𝓝 (0 : ℝ), f a ∈ window ∧ f a ∈ C.S.region ∧
        C.S.map (f a) = compactStripShift a u.map ∧ C.sectionMap (f a) = 0 := by
  obtain ⟨U,hU,huU,read,hRead,hSpec⟩ :=
    exists_mixedStageCobordismRelativePhaseWeightedActualInverse u F hZero hRange₀ hRange₁
      h₀ h₁ hδ₀ hδ C hFred x hEnds
  let m (a : ℝ) : Maps := compactStripShift a u.map
  have hm : Continuous m := Floer.continuous_compactStripShift.comp (continuous_id.prodMk continuous_const)
  let V := m ⁻¹' U
  have hV : IsOpen V := hU.preimage hm
  have hv₀ : (0 : ℝ) ∈ V := by
    change compactStripShift 0 u.map ∈ U
    rwa [compactStripShift_zero]
  let Actual : Set Maps := {m₀ | m₀ ∈ U ∧ ∃ v : Strip A input output, v.map = m₀}
  let toActual (a : V) : Actual := ⟨m a.val,a.property,u.longitudinalShift a.val,
    u.longitudinalShift_map a.val⟩
  have ha : Continuous toActual :=
    (hm.comp continuous_subtype_val).subtype_mk (fun a : V ↦ (toActual a).property)
  classical
  let f (a : ℝ) := if h : a ∈ V then read (toActual ⟨a,h⟩) else 0
  have hf₀ : f 0 = 0 := by
    change (if h : (0 : ℝ) ∈ V then read (toActual ⟨0,h⟩) else 0) = 0
    rw [dite_eq_left hv₀]
    exact (hSpec (toActual ⟨0,hv₀⟩)).2.2.2 0 C.S.zero_mem_region
      (C.centre.trans (compactStripShift_zero u.map).symm) (phaseWeightedQuotient_centreZero u F C)
  have hc : ContinuousOn f V := continuousOn_iff_continuous_domRestrict.2 (by
    change Continuous (fun a : V ↦ f a.val)
    have h := hRead.comp ha
    convert h using 1
    funext a
    exact dite_eq_left a.property)
  have hC₀ : ContinuousAt f 0 := hc.continuousAt (hV.mem_nhds hv₀)
  refine ⟨f,hf₀,hC₀,?_⟩
  have hW : ∀ᶠ a in 𝓝 (0 : ℝ), f a ∈ window := hC₀.eventually
    (hWindow.mem_nhds (hf₀.symm ▸ h0))
  filter_upwards [hV.mem_nhds hv₀,hW] with a ha hWa
  have H := hSpec (toActual ⟨a,ha⟩)
  refine ⟨hWa,?_⟩
  have hfa : f a = read (toActual ⟨a,ha⟩) := dite_eq_left ha
  rw [hfa]
  exact ⟨H.1,H.2.1,H.2.2.1⟩

end JainFirst.Pairwise
