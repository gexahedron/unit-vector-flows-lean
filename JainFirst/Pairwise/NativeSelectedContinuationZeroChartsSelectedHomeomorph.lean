module

public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsHomeomorph
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmChartData

/-! Thin same-chart attachment to the exact proof-emitting section producer.
The mathematical inverse-topology input pertains to the derivative L emitted
with this very section and physical tube, not to an independently selected
chart or a derivative in parameter directions. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationZeroCharts

open Floer Floer.V4 JainFirst.Analysis JainFirst.Native.StripAnalysis NativeInterface.V2
open JainFirst.Unconditional.ContinuationData JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => ChordInterval × ChordInterval
local notation "Λ" => HilbertParameters

variable {E H M A Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set M}

local notation "W" => StripW1p δ planes 4
local notation "Y" => StripLp (E := E) 4
local notation "Maps" => C(Square, M)
local notation "Values" => (Point →ᵇ E)

variable {S : SpatialStripTube I (M := M) δ planes}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K} {a₀ : Λ}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
  (u : ContinuationStrip (family.data a₀) lower upper input output) (ι : C(M,A))
  {Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := E) 4}
  {L : StripW1p δ planes 4 →L[ℝ] StripLp (E := E) 4}
  (Cav : ContinuationSectionCoefficients (Z := Z) S family a₀ Ψ L)

omit [NormedSpace ℝ A] in
include Cav in
/-- Same-chart exact attachment: only the closed range and finite kernel
of the retained fixed-state derivative are needed. Both original comparison
producers output the common Cav type with the identical Ψ and L. -/
theorem exists_continuation_nativeZero_homeomorph_of_sameChart
    (hδ : 0 ≤ δ) (hMap : S.map 0 = u.map)
    (hClosed : IsClosed (L.range : Set Y)) (hFinite : FiniteDimensional ℝ L.ker)
    (hRecover : ∀ r > (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ a (v : ContinuationStrip (family.data a) lower upper input output),
        (∀ z ∈ Floer.closedStrip, ‖ι (stripMap v.map z) - ι (stripMap u.map z)‖ ≤ η) →
        ∃ x ∈ S.region, ‖S.fullBoundedValue x‖ < r ∧ S.map x = v.map ∧ Ψ (x,a) = 0)
    (hNative : ∀ x ∈ S.region, ∀ a, Ψ (x,a) = 0 →
      ∃ v : ContinuationStrip (family.data a) lower upper input output, v.map = S.map x)
    (hRead : ∃ (r : ℝ) (O : Set Maps), 0 < r ∧ IsOpen O ∧ u.map ∈ O ∧
      ∃ read : O → Values, Continuous read ∧
        ∀ x ∈ S.region, ‖S.fullBoundedValue x‖ < r → ∀ hx : S.map x ∈ O,
          read ⟨S.map x,hx⟩ = S.fullBoundedValue x) :
    ∃ (N : Set (W × Λ)) (P : Set (Λ × Maps)), IsOpen N ∧ (0,a₀) ∈ N ∧
      IsOpen P ∧ (a₀,u.map) ∈ P ∧
      ∃ e : {x : W × Λ // x ∈ N ∧ Ψ x = 0} ≃ₜ
        {q : Λ × Maps // q ∈ P ∧
          ∃ v : ContinuationStrip (family.data q.1) lower upper input output, v.map = q.2},
      ∀ x, (e x).val = (x.val.2, S.map x.val.1) := by
  rw [Cav.section_eq] at hRecover hNative ⊢
  rw [Cav.linearization_eq] at hClosed hFinite
  exact S.exists_continuation_nativeZero_homeomorph_of_closedRange_finiteKer family a₀ u ι
    Cav.background Cav.domain Cav.domain_open Cav.principal Cav.zeroth
    Cav.principal_smooth Cav.zeroth_smooth hδ hMap Cav.background_mem hClosed hFinite
    hRecover hNative hRead

end JainFirst.Pairwise.NativeSelectedContinuationZeroCharts
