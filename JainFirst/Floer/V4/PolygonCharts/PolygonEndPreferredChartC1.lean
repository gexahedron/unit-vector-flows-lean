module

public import JainFirst.Floer.V4.PolygonCharts.PolygonEndPositiveC1
public import JainFirst.Floer.V4.PolygonCharts.HalfStripReflectionPolygonC1
public import JainFirst.StripGluingTailChartBounds

/-! The observed polygon end has its original first-jet estimate in any
prescribed smooth chart centered at the same chord start. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {E H M O F₀ H₀ N₀ F₁ H₁ N₁ V : Type}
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
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L) (hform : form.IsSymplectic)
  {n : ℕ} (X : Fin (n+1) → O) (d : PolygonDomain n)
  {labels : Fin (n+1) → Set M} {ends : Fin (n+1) → C(ChordInterval,M)}
  (u : Polygon (D.polygonData n X d) labels ends) (i : Fin (n+1))

local notation "P" => 𝓘(ℝ, ℝ × ℝ)
local notation "B" => D.stripDataAtEnd X i
local notation "e" => StripLikeEnd.toFun (PolygonData.endChart (D.polygonData n X d) i)
local notation "v" => chordFlowRawEnd B (u.toFun ∘ (e))
local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) (Icc (0 : ℝ) 1)
local notation "ℓ" => endFilter (decide (i=0))

omit [I.Boundaryless] in
include hform in
/-- Differentiation within the full closed strip is local to the actual end
once the length coordinate is in its strict half. -/
theorem eventually_polygonEndFlow_mdifferentiableWithinAt :
    ∀ᶠ s : ℝ in (ℓ), ∀ t ∈ (T), MDifferentiableWithinAt P I (v) S (s,t) := by
  let U : Set (ℝ × ℝ) := {q | if i = 0 then q.1 < 0 else 0 < q.1}
  have hOpen : IsOpen U := by
    by_cases hi : i = 0
    · simpa [U,hi] using (isOpen_lt (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ)) continuous_const (g := fun _ ↦ (0 : ℝ)))
    · simpa [U,hi] using (isOpen_lt continuous_const (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ)) (f := fun _ ↦ (0 : ℝ)))
  have hUS : U ∩ S ⊆ endHalfStrip (decide (i=0)) := by
    intro q hq
    have hqU : if i = 0 then q.1 < 0 else 0 < q.1 := hq.1
    refine ⟨?_,hq.2.2⟩
    by_cases hi : i = 0
    · have hs : q.1 < 0 := by simpa only [ite_eq_left hi] using hqU
      simpa [hi] using hs.le
    · have hs : 0 < q.1 := by simpa only [ite_eq_right hi] using hqU
      simpa [hi] using hs.le
  have htail : ∀ᶠ s : ℝ in (ℓ), if i = 0 then s < 0 else 0 < s := by
    by_cases hi : i = 0
    · simpa [endFilter,hi] using (eventually_lt_atBot (0 : ℝ))
    · simpa [endFilter,hi] using (eventually_gt_atTop (0 : ℝ))
  have hSmooth := contMDiffOn_polygonEndFlow D hform.isNondegenerate X d u i
  filter_upwards [htail] with s hs t ht
  have hU : (s,t) ∈ U := hs
  have hq : (s,t) ∈ endHalfStrip (decide (i=0)) := hUS ⟨hU,mem_univ _,ht⟩
  have hN : endHalfStrip (decide (i=0)) ∈ 𝓝[S] (s,t) := mem_of_superset
    (inter_mem (mem_nhdsWithin_of_mem_nhds (hOpen.mem_nhds hU)) self_mem_nhdsWithin) hUS
  exact ((hSmooth.mdifferentiableOn (by simp)) (s,t) hq).mono_of_mem_nhdsWithin hN

variable (hD : D.MatchesEnds)

include hD in
/-- Transfer the actual energy-derived `C¹` profile to the prescribed chart
of this chord, with the same decay interval and original signed half-strip. -/
theorem exists_polygonEndFlow_preferredChartC1
    {i₀ : N₀ → M} {i₁ : N₁ → M} {J : SmoothAlmostComplexStructure I M}
    (hcomp : form.Compatible J)
    (hnd : NondegeneratePair (I₀ := I₀) (I₁ := I₁)
      B hform.isNondegenerate i₀ i₁ (chordFlow B 0))
    (g : HamiltonianChord B (range i₀) (range i₁)) (hg : ends i = g.val)
    (hLower : ∀ s : ℝ, (if i = 0 then s ≤ -1 else 1 ≤ s) → u.toFun ((e) (s,0)) ∈ range i₀)
    (hUpper : ∀ s : ℝ, (if i = 0 then s ≤ -1 else 1 ≤ s) → u.toFun ((e) (s,1)) ∈ range i₁)
    (hcr : ∀ᶠ s : ℝ in (ℓ), ∀ t ∈ (T),
      mfderivWithin P I (v) S (s,t) (0,1) = J ((v) (s,t)) (mfderivWithin P I (v) S (s,t) (1,0)))
    (ψ : PartialDiffeomorph I 𝓘(ℝ,V) M V ∞) (hψ : g.val chordStart ∈ ψ.source)
    (hzero : ψ (g.val chordStart) = 0) :
    ∃ γ > 0, ∀ rate : ℝ, 0 < rate → rate < γ → ∃ C > 0,
      ∀ᶠ s : ℝ in (ℓ), ∀ t ∈ (T), (v) (s,t) ∈ ψ.source ∧
        ‖ψ ((v) (s,t))‖ + ‖fderivWithin ℝ (ψ ∘ (v)) S (s,t)‖ ≤ C * Real.exp (-rate * |s|) := by
  have hd := eventually_polygonEndFlow_mdifferentiableWithinAt D hform X d u i
  have hlim := polygonEndFlow_tendsto D hform.isNondegenerate X d u i g hg
  by_cases hi : i = 0
  · have hcr' := hcr
    have hℓ : (ℓ) = atBot := by simp [endFilter,hi]
    rw [hℓ] at hcr' hd hlim ⊢
    obtain ⟨χ,hχ,hχ₀,γ,hγ,hC1⟩ := exists_polygonEndFlow_negativeC1 D hD hform X d u i hi
      hcomp hnd g hg (fun s hs ↦ hLower s (by simpa only [ite_eq_left hi] using hs))
      (fun s hs ↦ hUpper s (by simpa only [ite_eq_left hi] using hs)) hcr'
    refine ⟨γ,hγ,fun r hr hrγ ↦ ?_⟩
    obtain ⟨C,hC,hC1r⟩ := hC1 r hr hrγ
    obtain ⟨C',hC',hB⟩ := StripGluing.exists_exp_end_bound_changeChart_of_eventually_mdifferentiableWithinAt
      χ ψ hχ hψ hχ₀ hzero hd hlim hC (fun s ↦ r*s) (hC1r.mono fun _ hs t ht ↦ (hs t ht).2)
    refine ⟨C',hC',?_⟩
    filter_upwards [hB,eventually_lt_atBot (0 : ℝ)] with s hs hs₀
    simpa only [abs_of_nonpos hs₀.le,neg_mul_neg] using hs
  · have hcr' := hcr
    have hℓ : (ℓ) = atTop := by simp [endFilter,hi]
    rw [hℓ] at hcr' hd hlim ⊢
    obtain ⟨χ,hχ,hχ₀,γ,hγ,hC1⟩ := exists_polygonEndFlow_positiveC1 D hD hform X d u i hi
      hcomp hnd g hg (fun s hs ↦ hLower s (by simpa only [ite_eq_right hi] using hs))
      (fun s hs ↦ hUpper s (by simpa only [ite_eq_right hi] using hs)) hcr'
    refine ⟨γ,hγ,fun r hr hrγ ↦ ?_⟩
    obtain ⟨C,hC,hC1r⟩ := hC1 r hr hrγ
    obtain ⟨C',hC',hB⟩ := StripGluing.exists_exp_end_bound_changeChart_of_eventually_mdifferentiableWithinAt
      χ ψ hχ hψ hχ₀ hzero hd hlim hC (fun s ↦ -r*s) (hC1r.mono fun _ hs t ht ↦ (hs t ht).2)
    refine ⟨C',hC',?_⟩
    filter_upwards [hB,eventually_gt_atTop (0 : ℝ)] with s hs hs₀
    simpa only [abs_of_nonneg hs₀.le] using hs

end JainFirst.Floer.V4
