module

public import JainFirst.Floer.V4.PolygonCharts.HalfStripReflectionPolygonC1
public import JainFirst.Floer.V4.PolygonCharts.PolygonEndLongitudinalLp

/-! Square-integrability of the original negative polygon longitudinal jet. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {E H M O F₀ H₀ N₀ F₁ H₁ N₁ W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L) (hD : D.MatchesEnds) (hform : form.IsSymplectic)
  {n : ℕ} (X : Fin (n + 1) → O) (d : PolygonDomain n)
  {labels : Fin (n + 1) → Set M} {ends : Fin (n + 1) → C(ChordInterval, M)}
  (u : Polygon (D.polygonData n X d) labels ends) (i : Fin (n + 1))

local notation "P" => 𝓘(ℝ, ℝ × ℝ)
local notation "B" => D.stripDataAtEnd X i
local notation "e" => StripLikeEnd.toFun (PolygonData.endChart (D.polygonData n X d) i)
local notation "v" => chordFlowRawEnd B (u.toFun ∘ e)
local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) (Icc (0 : ℝ) 1)

include hD

/-- The actual polygon equation, finite energy, selected nondegenerate chord
and original two brane sides give square-integrable physical longitudinal jets on the output end. -/
theorem memLp_polygonEnd_negative_longitudinal (hi : i = 0)
    {i₀ : N₀ → M} {i₁ : N₁ → M} {J : SmoothAlmostComplexStructure I M}
    (hcomp : form.Compatible J)
    (hnd : NativeInterface.V2.NondegeneratePair (I₀ := I₀) (I₁ := I₁)
      B hform.isNondegenerate i₀ i₁ (chordFlow B 0))
    (g : HamiltonianChord B (range i₀) (range i₁)) (hg : ends i = g.val)
    (hLower : ∀ s ≤ (-1 : ℝ), u.toFun (e (s, 0)) ∈ range i₀)
    (hUpper : ∀ s ≤ (-1 : ℝ), u.toFun (e (s, 1)) ∈ range i₁)
    (hcr : ∀ᶠ s : ℝ in atBot, ∀ t ∈ T,
      mfderivWithin P I v S (s, t) (0, 1) =
        J (v (s, t)) (mfderivWithin P I v S (s, t) (1, 0)))
    {r : M → W} (hr : ContMDiff I 𝓘(ℝ, W) ∞ r) :
    MemLp (fun q : ℝ × ℝ ↦ fderiv ℝ (r ∘ u.toFun ∘ e) q (1,0)) 2
      ((volume : Measure (ℝ × ℝ)).restrict (interior (endHalfStrip (decide (i = 0))))) := by
  obtain ⟨ψ, hx, hzero, γ, hγ, hdec⟩ :=
    exists_polygonEndFlow_negativeC1 D hD hform X d u i hi hcomp hnd g hg hLower hUpper hcr
  obtain ⟨C, hC, hjet⟩ := hdec (γ / 2) (half_pos hγ) (half_lt_self hγ)
  have hExp : ∀ᶠ s : ℝ in endFilter (decide (i = 0)), ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖fderivWithin ℝ (ψ ∘ v) S (s,t)‖ ≤ C * Real.exp (-((γ/2) * |s|)) := by
    have h : ∀ᶠ s : ℝ in atBot, ∀ t ∈ Ioo (0 : ℝ) 1,
        ‖fderivWithin ℝ (ψ ∘ v) S (s,t)‖ ≤ C * Real.exp (-((γ/2) * |s|)) := by
      filter_upwards [hjet, eventually_le_atBot (0 : ℝ)] with s hs hs₀ t ht
      have hb := (le_add_of_nonneg_left (norm_nonneg (ψ (v (s,t))))).trans
        (hs t (Ioo_subset_Icc_self ht)).2
      simpa [abs_of_nonpos hs₀,neg_mul] using hb
    simpa [endFilter,hi] using h
  exact memLp_polygonEnd_longitudinal_of_chartDecay D hform.isNondegenerate X d u i
    ψ g hg hx hzero hr (half_pos hγ) hExp

end JainFirst.Floer.V4
