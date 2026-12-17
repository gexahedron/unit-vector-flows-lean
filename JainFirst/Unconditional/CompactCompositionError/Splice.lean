module

public import JainFirst.Unconditional.ContinuationPreglueResidual.Compact
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all TauCeti.Geometry.Symplectic.Floer.Pregluing

/-! The compact composition square uses both actual components translated by opposite neck lengths and the original chord-flow chart. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactCompositionError

open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width

variable {E H M V A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {γ : C(ChordInterval, M)}

  (C : ChordFlowCoordinates P L₀ L₁ γ V)
  (a b : C(Square, M))

def formula (T : ℝ) (z : Point) : M :=
  C.flow z.2 (StripGluing.chartPreglue C.chart.toOpenPartialHomeomorph
    (C.straight a) (C.straight b) T z)

theorem formula_left {T : ℝ} {z : Point} (h : z.1 ≤ -1) :
    formula C a b T z = stripMap a (z + (T, 0)) := by
  unfold formula
  rw [StripGluing.chartPreglue_left _ _ _ h]
  unfold ChordFlowCoordinates.straight
  have h2 : (z + (T, 0)).2 = z.2 := by simp
  rw [h2, C.flow_back]

theorem formula_right {T : ℝ} {z : Point} (h : 1 ≤ z.1) :
    formula C a b T z = stripMap b (z - (T, 0)) := by
  unfold formula
  rw [StripGluing.chartPreglue_right _ _ _ h]
  unfold ChordFlowCoordinates.straight
  have h2 : (z - (T, 0)).2 = z.2 := by simp
  rw [h2, C.flow_back]

def raw (T : ℝ) : Square → M :=
  compactifyStrip (formula C a b T) (compactStripShift T a) (compactStripShift (-T) b)

open scoped Classical in
def splice (T : ℝ) : C(Square, M) :=
  if h : Continuous (raw C a b T) then ⟨raw C a b T,h⟩ else a

structure Good (T : ℝ) : Prop where
  continuous : Continuous (raw C a b T)
  read : ∀ z ∈ closedStrip, stripMap (splice C a b T) z = formula C a b T z
  smooth : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (splice C a b T)) closedStrip
  chart : ∀ z ∈ Icc (-2 : ℝ) 2 ×ˢ Width,
    C.straight a (z + (T,0)) ∈ C.chart.source ∧
    C.straight b (z - (T,0)) ∈ C.chart.source ∧
    cutoffCoordinate C a b T z ∈ C.chart.target

theorem eventually_good
    (ha : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap a) closedStrip)
    (hb : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap b) closedStrip)
    (h₁ : ∀ t, a (chordFinish, t) = γ t)
    (h₂ : ∀ t, b (chordStart, t) = γ t) :
    ∀ᶠ T in atTop, Good C a b T := by
  have hh := C.eventually_spliceGood (C.straight a) (C.straight b)
    (C.straight_smooth a ha) (C.straight_smooth b hb)
    (C.tendsto_straight_atTop a h₁) (C.tendsto_straight_atBot b h₂)
  have ht : Tendsto (fun T : ℝ ↦ T * 2) atTop atTop :=
    tendsto_id.atTop_mul_const two_pos
  filter_upwards [ht.eventually hh] with T h
  simp only [mul_div_cancel_right₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at h
  have hs : ContMDiffOn 𝓘(ℝ, Point) I ∞ (formula C a b T) closedStrip := by
    have hc := (h.1 0).mono (show closedStrip ⊆ Band from fun z hz ↦ ⟨mem_univ _, hz⟩)
    unfold formula
    simpa only [Prod.mk_zero_zero, add_zero] using hc
  have hl : ∀ z ∈ closedStrip, z.1 ≤ -1 →
      formula C a b T z = stripMap (compactStripShift T a) z := by
    intro z _ hleft
    rw [formula_left C a b hleft,stripMap_compactStripShift]
    exact congrArg (stripMap a) (Prod.ext rfl (add_zero _))
  have hr : ∀ z ∈ closedStrip, 1 ≤ z.1 →
      formula C a b T z = stripMap (compactStripShift (-T) b) z := by
    intro z _ hright
    rw [formula_right C a b hright,stripMap_compactStripShift]
    exact congrArg (stripMap b) (Prod.ext (sub_eq_add_neg _ _) (sub_zero _))
  have hcont : Continuous (raw C a b T) := continuous_compactifyStrip hs.continuousOn hl hr
  have hread : ∀ z ∈ closedStrip, stripMap (splice C a b T) z = formula C a b T z := by
    intro z hz
    rw [splice, dite_eq_left hcont]
    exact compactifyStrip_stripParameter _ _ _ hz
  exact ⟨hcont,hread,hs.congr hread,h.2⟩

end JainFirst.Unconditional.CompactCompositionError
