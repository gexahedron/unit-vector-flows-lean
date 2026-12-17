module

public import JainFirst.Unconditional.FixedContinuationEnergy.CorrectedDifference
import all JainFirst.Floer.ContinuationEnds
import all JainFirst.Pairwise.ContinuationFullWindowArea

/-! The curvature allowance applies to the whole fixed-index set. No
choice of a base solution is needed if this set is empty. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationEnergy

open Floer Floer.V4 Analysis NativeInterface.V2 ContinuationData ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => ChordInterval × ChordInterval
local notation "S" => Floer.closedStrip

theorem bounded_of_common_value {X : Type} (P : X → Prop) (e c : X → ℝ)
    {B : ℝ} (hb : ∀ x, P x → -B ≤ c x)
    (he : ∀ x y, P x → P y → e x + c x = e y + c y) :
    ∃ C : ℝ, ∀ x, P x → e x ≤ C := by
  by_cases h : ∃ x, P x
  · obtain ⟨y,hy⟩ := h
    refine ⟨e y + c y + B,fun x hx ↦ ?_⟩
    linarith [hb x hx, he x y hx hy]
  exact ⟨0,fun x hx ↦ False.elim (h ⟨x,hx⟩)⟩

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {O : Type} {L : O → Set M} {a b : O} {input output : C(ChordInterval, M)}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [CompactSpace M] [FiniteDimensional ℝ E] in
theorem curvature_le_cost (D : ContinuationData form) (F : C(Square,M)) :
    |curvatureTerm D F| ≤ ∫ z in openStrip, |D.curvature z (stripMap F z)| := by
  simpa only [Real.norm_eq_abs,curvatureTerm] using
    (norm_integral_le_integral_norm (μ := volume.restrict openStrip)
      (fun z ↦ D.curvature z (stripMap F z)))

theorem bounded_of_zero_difference
    (ι : SmoothEmbedding I 𝓘(ℝ, V) ∞ M V)
    (hω : form.IsNondegenerate)
    {A : PolygonClass (TopCat.of M) L →ₗ[ℤ] ℝ} (hA : ReadsArea L form A)
    (hi : ContMDiffOn 𝓘(ℝ) I ∞ (input ∘ chordParameter) Width)
    (ho : ContMDiffOn 𝓘(ℝ) I ∞ (output ∘ chordParameter) Width)
    {R : ℝ} {Hm Hp : ℝ → M → ℝ} (hends : D.CylindricalEnds R Hm Hp)
    (hHm : Continuous (uncurry Hm)) (hHp : Continuous (uncurry Hp))
    (P : ContinuationStrip D (fun _ ↦ L a) (fun _ ↦ L b) input output → Prop)
    {δ : ℝ} (hj : ∀ u, P u → ContinuationStripFullEndJets u δ)
    (hz : ∀ u v, P u → P v →
      A (signedSquareClass L a b u.map u.atLower u.atUpper -
        signedSquareClass L a b v.map v.atLower v.atUpper) = 0) :
    ∃ C : ℝ, ∀ u, P u → u.energy ≤ C := by
  obtain ⟨B,_,hB⟩ := D.exists_curvature_cost_bound hends isCompact_univ
  apply bounded_of_common_value P (fun u ↦ u.energy) (fun u ↦ curvatureTerm D u.map) (B := B)
  · intro u _
    exact (abs_le.mp ((curvature_le_cost D u.map).trans
      (hB (stripMap u.map) (fun _ _ ↦ mem_univ _)))).1
  intro u v hu hv
  apply sub_eq_zero.mp
  exact (corrected_difference ι hω hA u v hi ho (hj u hu) (hj v hv) hends hHm hHp).symm.trans
    (hz u v hu hv)

end JainFirst.Unconditional.FixedContinuationEnergy
