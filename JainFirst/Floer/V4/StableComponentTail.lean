module

public import JainFirst.Floer.V4.TriangleSewingConsistency
import all JainFirst.Floer.V4.Coherence

/-! Sewing recovery identifies the actual parents eventually along a sequence. -/

public noncomputable section

open Filter Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- Eventual equality of the actual parent domains preserves all three
stable component clauses for the same labelled geometry. -/
theorem StableComponentConvergence.congr_parent_domains {n m : ℕ}
    {D : FloerGeometry (form := form) L} {X : Fin (n + 2) → O} {Y : Fin (m + 2) → O}
    {ds es : ℕ → PolygonDomain (n + 1)} {d : PolygonDomain (m + 1)}
    {φ : ℕ → DiscAutomorphism} {π : Fin (n + 2) → Fin (m + 2)}
    (h : StableComponentConvergence D X Y ds d φ π) (he : ds =ᶠ[atTop] es) :
    StableComponentConvergence D X Y es d φ π := by
  refine ⟨?_, ?_⟩
  · intro i hi ho
    obtain ⟨shift, hshift⟩ := h.1 i hi ho
    refine ⟨shift, fun K hK hKS ↦ ?_⟩
    obtain ⟨hdom, hjets⟩ := hshift K hK hKS
    refine ⟨hdom, fun r ↦ (hjets r).congr ?_⟩
    filter_upwards [he] with k hk p _
    rw [hk]
  · intro x₀ K hK hKS r
    obtain ⟨hform, hJ⟩ := h.2 x₀ K hK hKS r
    refine ⟨fun v hv ↦ (hform v hv).congr ?_, hJ.congr ?_⟩
    · filter_upwards [he] with k hk p _
      rw [hk]
    · filter_upwards [he] with k hk p _
      rw [hk]

end JainFirst.Floer.V4
