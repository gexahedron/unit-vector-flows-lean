module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Order.Compact

/-! Compact unit-sphere estimates for the lower and mixed quadratic
terms in a local trivialization of the graph tangent bundle. -/

@[expose] public noncomputable section

open Metric Set

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

set_option autoImplicit false

variable {X V : Type} [TopologicalSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem isOpen_forall_unit_positive {f : X × V → ℝ} (hf : Continuous f) :
    IsOpen {x : X | ∀ v ∈ sphere (0 : V) 1, 0 < f (x,v)} := by
  classical
  let S := sphere (0 : V) 1
  let _ : CompactSpace S := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  let g : X × S → ℝ := fun q ↦ f (q.1, (q.2 : V))
  have hg : Continuous g :=
    hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hC : IsClosed (Prod.fst '' {q : X × S | g q ≤ 0}) :=
    isClosedMap_fst_of_compactSpace _ (isClosed_le hg continuous_const)
  convert hC.isOpen_compl using 1
  ext x
  change (∀ v ∈ S, 0 < f (x,v)) ↔ _
  constructor
  · intro h hn
    rcases hn with ⟨⟨y,v⟩, hv, hxy⟩
    change y = x at hxy
    subst y
    exact (not_le_of_gt (h v v.2)) hv
  · intro h v hv
    by_contra hn
    apply h
    exact ⟨(x, ⟨v,hv⟩), le_of_not_gt hn, rfl⟩

theorem compact_minimum_on_unit_sphere {K : Set X} (hK : IsCompact K)
    {f : X × V → ℝ} (hf : ContinuousOn f (K ×ˢ sphere (0 : V) 1))
    (hpos : ∀ x ∈ K, ∀ v ∈ sphere (0 : V) 1, 0 < f (x,v)) :
    ∃ μ > 0, ∀ x ∈ K, ∀ v ∈ sphere (0 : V) 1, μ ≤ f (x,v) := by
  classical
  let L := K ×ˢ sphere (0 : V) 1
  by_cases hL : L.Nonempty
  · obtain ⟨q, hq, hn⟩ := (hK.prod (isCompact_sphere _ _)).exists_isMinOn hL hf
    exact ⟨f q, hpos q.1 hq.1 q.2 hq.2, fun x hx v hv ↦ hn ⟨hx,hv⟩⟩
  · exact ⟨1, zero_lt_one, fun x hx v hv ↦ (hL ⟨(x,v),hx,hv⟩).elim⟩

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.compact_minimum_on_unit_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.compact_minimum_on_unit_sphere
