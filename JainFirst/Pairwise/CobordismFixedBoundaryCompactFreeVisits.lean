module

public import JainFirst.Pairwise.CobordismFixedBoundaryCrossIncomingFreeVisit

/-! Compact carrier uniformization for actual time-target visits. This
chooses compact support room strictly inside the admissible open set,
not the closure of the open set, which can meet the protected graph. -/

@[expose] public noncomputable section

open Set Metric
open scoped Topology

namespace JainFirst.Pairwise

open Floer

set_option autoImplicit false

/-- Continuity of each fixed observation suffices to find finitely many
observations and a common compact subset strictly inside the given window
for a supplied compact carrier. -/
theorem cobordismFixedBoundary_compactCarrier_finiteFreeVisits
    {X Z Y : Type*} [TopologicalSpace X] [MetricSpace Y] [ProperSpace Y]
    {C : Set X} (hC : IsCompact C) (f : X → Z → Y)
    (hf : ∀ z, Continuous fun x ↦ f x z)
    (D : Set Z) {O : Set Y} (hO : IsOpen O)
    (hVisit : ∀ x ∈ C, ∃ z ∈ D, f x z ∈ O) :
    ∃ (s : Finset Z) (K : Set Y), IsCompact K ∧ K ⊆ O ∧
      (∀ z ∈ s, z ∈ D) ∧ ∀ x ∈ C, ∃ z ∈ s, f x z ∈ interior K := by
  classical
  have hex (p : C) : ∃ z ∈ D, ∃ r > (0 : ℝ), closedBall (f p z) r ⊆ O := by
    obtain ⟨z,hz,hzO⟩ := hVisit p p.property
    obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hzO)
    exact ⟨z,hz,r / 2,half_pos hr,(closedBall_subset_ball (half_lt_self hr)).trans hB⟩
  choose z hz r hr hB using hex
  let V (p : C) : Set X := (fun x ↦ f x (z p)) ⁻¹' ball (f p (z p)) (r p)
  have hV (p : C) : IsOpen (V p) := Metric.isOpen_ball.preimage (hf (z p))
  have hCover : C ⊆ ⋃ p : C, V p := fun x hx ↦
    mem_iUnion.2 ⟨⟨x,hx⟩, Metric.mem_ball_self (hr ⟨x,hx⟩)⟩
  obtain ⟨F,hF⟩ := hC.elim_finite_subcover V hV hCover
  let s := F.image z
  let K := ⋃ p ∈ F, closedBall (f p (z p)) (r p)
  have hK : IsCompact K := F.finite_toSet.isCompact_biUnion (fun p _ ↦ isCompact_closedBall _ _)
  have hKO : K ⊆ O := by
    intro w hw
    obtain ⟨p,_,hp⟩ := mem_iUnion₂.1 hw
    exact hB p hp
  refine ⟨s,K,hK,hKO,?_,?_⟩
  · intro p hp
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hp
    exact hz x
  · intro x hx
    obtain ⟨p,hp,hxV⟩ := mem_iUnion₂.1 (hF hx)
    refine ⟨z p, Finset.mem_image.mpr ⟨p,hp,rfl⟩, ?_⟩
    have hsub : ball (f p (z p)) (r p) ⊆ K := fun y hy ↦
      mem_iUnion₂.2 ⟨p,hp,ball_subset_closedBall hy⟩
    exact (interior_maximal hsub Metric.isOpen_ball) hxV

/-- The compact-open topology on the actual compactified maps makes each
interior time-target observation continuous. This gives one compact free
window for all maps of a supplied compact carrier which meet the open
window; no native compactness or actual visits are assumed to follow from
the topology alone. -/
theorem cobordismFixedBoundary_compactMapCarrier_finiteFreeVisits
    {M : Type} [MetricSpace M] [ProperSpace M]
    {C : Set C(ChordInterval × ChordInterval, M)} (hC : IsCompact C)
    {O : Set (ℝ × M)} (hO : IsOpen O)
    (hVisit : ∀ u ∈ C, ∃ z ∈ openStrip, (z.2, stripMap u z) ∈ O) :
    ∃ (s : Finset (ℝ × ℝ)) (K : Set (ℝ × M)), IsCompact K ∧ K ⊆ O ∧
      (∀ z ∈ s, z ∈ openStrip) ∧
      ∀ u ∈ C, ∃ z ∈ s, (z.2, stripMap u z) ∈ interior K :=
  cobordismFixedBoundary_compactCarrier_finiteFreeVisits hC
    (fun u z ↦ (z.2, stripMap u z))
    (fun z ↦ continuous_const.prodMk (continuous_eval_const (stripParameter z.1, chordParameter z.2)))
    openStrip hO hVisit

end JainFirst.Pairwise
