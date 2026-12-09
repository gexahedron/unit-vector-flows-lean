module

public import JainFirst.Floer.V4.Cards.PinnedChartConsequences
import all JainFirst.Floer.V4.PinnedRegularity
import all JainFirst.Floer.Polygon

/-!
# Compact bulk coverage from the given strip-like ends

Every bounded prefix of an end has compact image disjoint from the punctures. The
neighbourhood axiom for that end therefore still holds after deleting any bounded
prefix. Interior points cannot come from its two boundary lines. Hence the open tails
used in the pinned norms cover a neighbourhood of each puncture in the open disc.

Consequently the bulk closure lies in the unpunctured surface, for every pinned chart
and every finite cutoff. No nonlinear realization, asymptotic decay, or norm comparison
is required. Together with compactness of the bulk closure this discharges the two
bulk-coverage clauses of `RealizesPinned`.
-/

public noncomputable section

open Filter Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

private theorem not_boundary_of_open {w : ℂ} (hw : w ∈ openDisc) : w ∉ discBoundary := by
  intro hb
  have hlt : ‖w‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hw
  have heq : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hb
  linarith

private theorem openDisc_subset_surface {n : ℕ} (d : PolygonDomain n) :
    openDisc ⊆ d.surface := by
  intro w hw
  refine ⟨ball_subset_closedBall hw, ?_⟩
  rintro ⟨i, hi⟩
  exact not_boundary_of_open hw (hi ▸ d.puncture_mem_discBoundary i)

private theorem isClosed_endHalfStrip (out : Bool) : IsClosed (endHalfStrip out) := by
  cases out with
  | false => exact isClosed_Ici.prod isClosed_Icc
  | true => exact isClosed_Iic.prod isClosed_Icc

/-- Deleting any finite prefix of an end leaves a neighbourhood of its puncture
within the open disc. The preimages lie strictly between the two labelled edges. -/
theorem StripLikeEnd.interior_tail_neighborhood {n : ℕ} {d : PolygonDomain n}
    {i : Fin (n + 1)} (e : StripLikeEnd d i) (R : ℝ) :
    e.toFun '' {p | p ∈ endHalfStrip (decide (i = 0)) ∧
      p.2 ∈ Ioo 0 1 ∧ R < |p.1|} ∈ 𝓝[openDisc] (d.puncture i) := by
  let K := (Icc (-|R|) |R| ×ˢ Icc (0 : ℝ) 1) ∩ endHalfStrip (decide (i = 0))
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_endHalfStrip _)
  have himage : IsCompact (e.toFun '' K) :=
    hK.image_of_continuousOn (e.smooth.continuousOn.mono inter_subset_right)
  have hnot : d.puncture i ∉ e.toFun '' K := by
    rintro ⟨p, hp, heq⟩
    exact (e.mapsTo_surface hp.2).2 ⟨i, heq.symm⟩
  obtain ⟨U, hU, hcover⟩ :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.1 e.neighborhood
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2
    ⟨U ∩ (e.toFun '' K)ᶜ, inter_mem hU (himage.isClosed.isOpen_compl.mem_nhds hnot), ?_⟩
  rintro w ⟨⟨hwU, hwK⟩, hw⟩
  obtain ⟨p, hp, rfl⟩ := hcover ⟨hwU, openDisc_subset_surface d hw⟩
  have ht : p.2 ∈ Icc (0 : ℝ) 1 := hp.2
  have h0 : p.2 ≠ 0 := fun h ↦ not_boundary_of_open hw (e.boundary p hp (Or.inl h))
  have h1 : p.2 ≠ 1 := fun h ↦ not_boundary_of_open hw (e.boundary p hp (Or.inr h))
  have hR : R < |p.1| := by
    by_contra! hle
    apply hwK
    refine ⟨p, ⟨⟨?_, ht⟩, hp⟩, rfl⟩
    exact abs_le.1 (hle.trans (le_abs_self R))
  exact ⟨p, ⟨hp, ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩, hR⟩, rfl⟩

namespace V4

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} {D : FloerGeometry (form := form) L}
  {n : ℕ} {X : Fin (n + 1) → O}

/-- The closure of the actual pinned bulk avoids all removed punctures. The given
end-neighbourhood and boundary axioms already supply the required tail coverage. -/
theorem pinnedBulkRegion_closure_subset_surface (A : PinnedOperatorChart D X) :
    closure (pinnedBulkRegion D A) ⊆ (A.underlying.chart.domain 0).surface := by
  intro w hw
  refine ⟨?_, ?_⟩
  · apply closure_minimal (t := closedDisc) _ isClosed_closedBall hw
    exact fun z hz ↦ ball_subset_closedBall hz.1
  · rintro ⟨i, rfl⟩
    let e := (D.polygonData n X (A.underlying.chart.domain 0)).endChart i
    obtain ⟨U, hU, hcover⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
      (e.interior_tail_neighborhood A.cutoff)
    obtain ⟨z, hzU, hzbulk⟩ := mem_closure_iff_nhds.1 hw U hU
    apply hzbulk.2
    refine mem_iUnion.2 ⟨i, ?_⟩
    simpa only [pinnedEndMap, pinnedEndRegion, e] using hcover ⟨hzU, hzbulk.1⟩

/-- Both bulk-coverage requirements of `RealizesPinned` hold for every pinned chart,
without assuming any other clause of its nonlinear or weighted realization. -/
theorem pinnedBulkRegion_compactly_covered (A : PinnedOperatorChart D X) :
    IsCompact (closure (pinnedBulkRegion D A)) ∧
      closure (pinnedBulkRegion D A) ⊆ (A.underlying.chart.domain 0).surface :=
  ⟨pinnedBulkRegion_isCompact_closure A, pinnedBulkRegion_closure_subset_surface A⟩

end V4

end JainFirst.Floer
