module

public import JainFirst.Floer.V4.PolygonCharts.ChordFlowRawLimit
public import JainFirst.Floer.V4.PolygonCharts.PolygonEndFlowEquation
public import JainFirst.Floer.V4.PolygonCharts.HalfStripClosedEquation
import all JainFirst.Floer.Cards.ClassInvariantEnds

/-! Smoothness, the prescribed limit and the closed equation of actual polygon ends. -/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {L : O → Set M} (D : FloerGeometry (form := form) L)
  (hform : form.IsNondegenerate) {n : ℕ} (X : Fin (n + 1) → O) (d : PolygonDomain n)
  {labels : Fin (n + 1) → Set M} {ends : Fin (n + 1) → C(ChordInterval, M)}
  (u : Polygon (D.polygonData n X d) labels ends) (i : Fin (n + 1))

local notation "P" => 𝓘(ℝ, ℝ × ℝ)
local notation "B" => D.stripDataAtEnd X i
local notation "e" => StripLikeEnd.toFun (PolygonData.endChart (D.polygonData n X d) i)
local notation "v" => chordFlowRawEnd B (u.toFun ∘ e)
local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) (Icc (0 : ℝ) 1)

include hform

/-- Smoothness of the same flow-transported polygon on its original half-strip. -/
theorem contMDiffOn_polygonEndFlow :
    ContMDiffOn P I ∞ v (endHalfStrip (decide (i = 0))) :=
  contMDiffOn_chordFlowRawEnd B hform
    (u.smooth.comp ((D.polygonData n X d).endChart i).smooth.contMDiffOn
      ((D.polygonData n X d).endChart i).mapsTo_surface)

/-- The actual prescribed end chord supplies the constant limit of the same
transported map, on the entire original closed width. -/
theorem polygonEndFlow_tendsto {L₀ L₁ : Set M} (g : HamiltonianChord B L₀ L₁)
    (hg : ends i = g.val) :
    Tendsto v (endFilter (decide (i = 0)) ×ˢ 𝓟 T) (𝓝 (g.val chordStart)) := by
  apply chordFlowRawEnd_tendsto B hform g
  simpa only [hg, Function.comp_apply] using u.asymptotic i

/-- An autonomous positive tail of the actual polygon satisfies its equation
up to both boundary sides in the original closed-strip derivative. -/
theorem eventually_polygonEndFlow_cr_closed (hD : D.MatchesEnds) (hi : i ≠ 0)
    (J : SmoothAlmostComplexStructure I M)
    (hJ : ∀ᶠ s : ℝ in atTop, ∀ t ∈ T, ∀ w : TangentSpace I (v (s, t)),
      chordFlowPulledStructure B hform (v (s, t)) t w = J (v (s, t)) w) :
    ∀ᶠ s : ℝ in atTop, ∀ t ∈ T,
      mfderivWithin P I v S (s, t) (0, 1) =
        J (v (s, t)) (mfderivWithin P I v S (s, t) (1, 0)) := by
  have hs : ContMDiffOn P I ∞ v (Ici 1 ×ˢ T) :=
    (contMDiffOn_polygonEndFlow D hform X d u i).mono (by
      intro q hq
      exact ⟨by simpa [hi] using (zero_le_one.trans hq.1), hq.2⟩)
  apply eventually_halfStrip_cr_closed hs J
  filter_upwards [hJ, eventually_gt_atTop (0 : ℝ)] with s hjs hs t ht
  have hz : (s, t) ∈ interior (endHalfStrip (decide (i = 0))) :=
    (mem_interior_endHalfStrip_iff _ _).2 ⟨by simpa [hi] using hs, ht⟩
  exact (polygonEndFlow_equation D hD hform X d u i hz).trans
    (hjs t (Ioo_subset_Icc_self ht) _)

end JainFirst.Floer.V4
