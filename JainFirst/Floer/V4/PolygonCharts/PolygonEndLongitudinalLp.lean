module

public import JainFirst.Floer.V4.PolygonCharts.PolygonEndFirstJet
public import JainFirst.Floer.V4.PolygonCharts.ChordFlowRawLongitudinal
public import JainFirst.Floer.V4.PolygonCharts.HalfStripLongitudinalLp
import all JainFirst.Floer.Cards.ClassInvariantEnds

/-! Actual flow-straightened first-jet decay gives square-integrability of the original longitudinal derivative. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {E H M O V W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L) (hform : form.IsNondegenerate)
  {n : ℕ} (X : Fin (n + 1) → O) (d : PolygonDomain n)
  {labels : Fin (n + 1) → Set M} {ends : Fin (n + 1) → C(ChordInterval, M)}
  (u : Polygon (D.polygonData n X d) labels ends) (i : Fin (n + 1))

local notation "P" => 𝓘(ℝ, ℝ × ℝ)
local notation "B" => D.stripDataAtEnd X i
local notation "e" => StripLikeEnd.toFun (PolygonData.endChart (D.polygonData n X d) i)
local notation "v" => chordFlowRawEnd B (u.toFun ∘ e)
local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) (Icc (0 : ℝ) 1)

include hform in
theorem memLp_polygonEnd_longitudinal_of_chartDecay
    (ψ : PartialDiffeomorph I 𝓘(ℝ,V) M V ∞)
    {L₀ L₁ : Set M} (g : HamiltonianChord B L₀ L₁) (hg : ends i = g.val)
    (hx : g.val chordStart ∈ ψ.source) (hzero : ψ (g.val chordStart) = 0)
    {r : M → W} (hr : ContMDiff I 𝓘(ℝ,W) ∞ r)
    {γ C : ℝ} (hγ : 0 < γ)
    (hJet : ∀ᶠ s : ℝ in endFilter (decide (i = 0)), ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖fderivWithin ℝ (ψ ∘ v) S (s,t)‖ ≤ C * Real.exp (-(γ * |s|))) :
    MemLp (fun q : ℝ × ℝ ↦ fderiv ℝ (r ∘ u.toFun ∘ e) q (1,0)) 2
      ((volume : Measure (ℝ × ℝ)).restrict (interior (endHalfStrip (decide (i = 0))))) := by
  obtain ⟨K,hK,hTransfer⟩ := exists_chordFlowRawEnd_longitudinal_bound B hform ψ hx hzero hr
    (eventually_contMDiffAt_polygonEnd D X d u i)
    (polygonEndFlow_tendsto D hform X d u i g hg)
  let he := (D.polygonData n X d).endChart i
  let f := r ∘ u.toFun ∘ he.toFun
  have hSmooth : ContDiffOn ℝ ∞ f (endHalfStrip (decide (i = 0))) :=
    (hr.comp_contMDiffOn (u.smooth.comp he.smooth.contMDiffOn he.mapsTo_surface)).contDiffOn
  apply memLp_halfStrip_longitudinal_of_exp_decay (decide (i = 0)) f (hSmooth.of_le (by simp))
    hγ (C := K*C) _ 2
  filter_upwards [hTransfer,hJet] with s hs hdec t ht
  let D₀ := fderivWithin ℝ (ψ ∘ v) S (s,t)
  have hDir : ‖D₀ (1,0)‖ ≤ ‖D₀‖ := (D₀.le_opNorm _).trans_eq (by simp [Prod.norm_def])
  exact (hs t ht).trans ((mul_le_mul_of_nonneg_left (hDir.trans (hdec t ht)) hK).trans_eq (mul_assoc _ _ _).symm)

end JainFirst.Floer.V4
