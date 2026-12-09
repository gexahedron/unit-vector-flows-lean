module

public import JainFirst.Floer.V4.PolygonCharts.PolygonEndPositiveC1
public import JainFirst.Floer.V4.PolygonCharts.PolygonEndFirstJet

/-! A bounded first jet of the original positive polygon end. -/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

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
and original two brane sides give bounded ambient first jets on the input end. -/
theorem exists_polygonEnd_positiveFirstJet_bound (hi : i ≠ 0)
    {i₀ : N₀ → M} {i₁ : N₁ → M} {J : SmoothAlmostComplexStructure I M}
    (hcomp : form.Compatible J)
    (hnd : NativeInterface.V2.NondegeneratePair (I₀ := I₀) (I₁ := I₁)
      B hform.isNondegenerate i₀ i₁ (chordFlow B 0))
    (g : HamiltonianChord B (range i₀) (range i₁)) (hg : ends i = g.val)
    (hLower : ∀ s ≥ (1 : ℝ), u.toFun (e (s, 0)) ∈ range i₀)
    (hUpper : ∀ s ≥ (1 : ℝ), u.toFun (e (s, 1)) ∈ range i₁)
    (hcr : ∀ᶠ s : ℝ in atTop, ∀ t ∈ T,
      mfderivWithin P I v S (s, t) (0, 1) =
        J (v (s, t)) (mfderivWithin P I v S (s, t) (1, 0)))
    {r : M → W} (hr : ContMDiff I 𝓘(ℝ, W) ∞ r) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ s : ℝ in atTop, ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖fderiv ℝ (r ∘ u.toFun ∘ e) (s, t)‖ ≤ A := by
  obtain ⟨ψ, hx, hzero, γ, hγ, hdec⟩ :=
    exists_polygonEndFlow_positiveC1 D hD hform X d u i hi hcomp hnd g hg hLower hUpper hcr
  obtain ⟨C, hC, hjet⟩ := hdec (γ / 2) (half_pos hγ) (half_lt_self hγ)
  have hbound : ∀ᶠ s : ℝ in endFilter (decide (i = 0)), ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖fderivWithin ℝ (ψ ∘ v) S (s, t)‖ ≤ C := by
    have he : ∀ᶠ s : ℝ in atTop, ∀ t ∈ Ioo (0 : ℝ) 1,
        ‖fderivWithin ℝ (ψ ∘ v) S (s, t)‖ ≤ C := by
      filter_upwards [hjet, eventually_ge_atTop (0 : ℝ)] with s hs hs₀ t ht
      calc
        ‖fderivWithin ℝ (ψ ∘ v) S (s, t)‖ ≤
            ‖ψ (v (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ v) S (s, t)‖ :=
          le_add_of_nonneg_left (norm_nonneg _)
        _ ≤ C * Real.exp (-(γ / 2) * s) := (hs t (Ioo_subset_Icc_self ht)).2
        _ ≤ C := mul_le_of_le_one_right hC.le
          (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (half_pos hγ).le) hs₀))
    simpa [endFilter, hi] using he
  simpa [endFilter, hi] using
    exists_polygonEnd_targetFirstJet_bound D hform.isNondegenerate X d u i ψ g hg hx hzero hr hC.le hbound

end JainFirst.Floer.V4
