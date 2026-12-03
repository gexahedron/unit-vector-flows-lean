module

public import JainFirst.Analysis.ContinuousActionPhase
public import JainFirst.Native.StripLocalPhaseQuotient
import all JainFirst.Native.StripShiftQuotientTopology
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.Data

/-!
# Actual local phases on every native nonstationary strip quotient

Translation freeness and compact-open continuity construct the scalar
phase, including its nonzero shift derivative. Large-shift separation
then makes the nearby phase-zero solution space an open chart of the
original native quotient. The construction includes every nearby native
solution and requires no regularity or index hypothesis.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Square" => (ChordInterval × ChordInterval)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}

/-- Every actual nonstationary strip supplies its own simple phase in the
original compact-open map topology. The phase and its shift derivative
are jointly continuous for all compactified maps. -/
theorem Strip.exists_actualShiftPhase (u : Strip A input output) (hu : u.Nonstationary) :
    ∃ F : ℝ → C(Square, M) → ℝ,
      Continuous (uncurry F) ∧
      Continuous (fun p : ℝ × C(Square, M) ↦ deriv (fun r ↦ F r p.2) p.1) ∧
      (∀ a m, DifferentiableAt ℝ (fun r ↦ F r m) a) ∧
      F 0 u.map = 0 ∧ 0 < deriv (fun r ↦ F r u.map) 0 ∧
      ∀ a m, F a m = F 0 (compactStripShift a m) := by
  apply JainFirst.Analysis.exists_continuous_action_phase compactStripShift
    continuous_compactStripShift compactStripShift_zero compactStripShift_add u.map
  intro h
  exact one_ne_zero ((u.compactStripShift_eq_self_iff hu 1).1 h)

end JainFirst.Floer

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 125000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (A : PairData (form := form)) {L₀ L₁ : Set M}
  (input output : Chord A L₀ L₁)

local notation "N" => Subtype (fun u : NativeInterface.Strip input output ↦ Floer.Strip.Nonstationary u)
local notation "Square" => (Floer.ChordInterval × Floer.ChordInterval)

/-- In every prescribed open native neighbourhood of a nonstationary
strip, an actual scalar phase selects an open chart of the original
translation quotient. Its source is the entire nearby phase-zero
solution space, with the original compact-open topology. -/
theorem exists_actualStripPhaseQuotientChart (u : N)
    (W₀ : Set N) (hW₀ : IsOpen W₀) (hu₀ : u ∈ W₀) :
    ∃ F : ℝ → C(Square, M) → ℝ,
      Continuous (uncurry F) ∧
      Continuous (fun p : ℝ × C(Square, M) ↦ deriv (fun r ↦ F r p.2) p.1) ∧
      (∀ a m, DifferentiableAt ℝ (fun r ↦ F r m) a) ∧
      F 0 u.val.map = 0 ∧ 0 < deriv (fun r ↦ F r u.val.map) 0 ∧
      (∀ a m, F a m = F 0 (Floer.compactStripShift a m)) ∧
      ∃ W : Set N, IsOpen W ∧ u ∈ W ∧ W ⊆ W₀ ∧
        ∃ e : OpenPartialHomeomorph
          ↥(W ∩ {v : N | F 0 v.val.map = 0}) (StripModuli input output),
          e.source = univ ∧
          (∀ v, e v = stripPoint A input output v.val) ∧
          stripPoint A input output u ∈ e.target := by
  obtain ⟨F, hF, hD, hDiff, hF₀, hD₀, hShift⟩ :=
    u.val.exists_actualShiftPhase u.property
  obtain ⟨W, hW, huW, hWW₀, hEmbedding⟩ :=
    exists_stripPhase_openSlice A input output u F hF hD hF₀ hD₀ hShift W₀ hW₀ hu₀
  let Z := ↥(W ∩ {v : N | F 0 v.val.map = 0})
  let q : Z → StripModuli input output := fun v ↦ stripPoint A input output v.val
  let z₀ : Z := ⟨u, huW, hF₀⟩
  let : Nonempty Z := ⟨z₀⟩
  let e := hEmbedding.toOpenPartialHomeomorph q
  refine ⟨F, hF, hD, hDiff, hF₀, hD₀, hShift, W, hW, huW, hWW₀, e, ?_, ?_, ?_⟩
  · exact hEmbedding.toOpenPartialHomeomorph_source q
  · intro v
    exact congrFun (hEmbedding.toOpenPartialHomeomorph_apply q) v
  · change q z₀ ∈ (hEmbedding.toOpenPartialHomeomorph q).target
    rw [hEmbedding.toOpenPartialHomeomorph_target q]
    exact mem_range_self z₀

/-- The phase charts cover every point of the complete native translation
quotient. No selection by index, regularity or energy is made. -/
theorem exists_actualStripPhaseQuotientChart_atEveryOrbit
    (q : StripModuli input output) :
    ∃ (F : ℝ → C(Square, M) → ℝ) (W : Set N),
      Continuous (uncurry F) ∧ IsOpen W ∧
      ∃ e : OpenPartialHomeomorph
        ↥(W ∩ {v : N | F 0 v.val.map = 0}) (StripModuli input output),
        e.source = univ ∧ q ∈ e.target ∧
        ∀ v, e v = stripPoint A input output v.val := by
  obtain ⟨u, hu⟩ := Quotient.exists_rep q
  obtain ⟨F, hF, _, _, _, _, _, W, hW, _, _, e, hsource, hmap, htarget⟩ :=
    exists_actualStripPhaseQuotientChart A input output u univ isOpen_univ (mem_univ _)
  refine ⟨F, W, hF, hW, e, hsource, ?_, hmap⟩
  exact hu ▸ htarget

end JainFirst.NativeInterface.V2
