module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Compactness of genuine background ranges with a whole native
fibre ball. No new features need to be realized by the preglue. -/

public noncomputable section

open Function Metric Set

namespace JainFirst.Unconditional.DiscNonlinear

set_option autoImplicit false
set_option Elab.async false

variable {Z V : Type}
  [TopologicalSpace Z] [T2Space Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- If every actually realized feature carries a whole fixed native
fibre ball inside a compact domain, its closure still carries the same
ball. An open feature neighbourhood then works for all these fibres. -/
theorem exists_compact_feature_closure_open_fibre_domain
    {S : Set Z} {K Ω : Set (Z × V)} {r : ℝ} (hr : 0 ≤ r)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hS : S ×ˢ closedBall (0 : V) r ⊆ K) :
    IsCompact (closure S) ∧ ∃ U : Set Z, IsOpen U ∧ closure S ⊆ U ∧
      U ×ˢ ball (0 : V) r ⊆ Ω := by
  have hPr : IsCompact (Prod.fst '' K) := hK.image continuous_fst
  have hImg : S ⊆ Prod.fst '' K := by
    intro q hq
    exact ⟨(q,0),hS ⟨hq,mem_closedBall_self hr⟩,rfl⟩
  have hCl : IsCompact (closure S) :=
    hPr.of_isClosed_subset isClosed_closure (closure_minimal hImg hPr.isClosed)
  have hProd : closure S ×ˢ closedBall (0 : V) r ⊆ Ω := by
    rintro ⟨q,v⟩ ⟨hq,hv⟩
    let p (x : Z) : Z × V := (x,v)
    have hp : Continuous p := continuous_id.prodMk continuous_const
    have hClosed : IsClosed (p ⁻¹' K) := hK.isClosed.preimage hp
    have hInc : S ⊆ p ⁻¹' K := fun x hx ↦ hS ⟨hx,hv⟩
    exact hKΩ (closure_minimal hInc hClosed hq)
  obtain ⟨U,W,hU,_,hCU,hBW,hUW⟩ := generalized_tube_lemma hCl (isCompact_closedBall _ _) hΩ hProd
  exact ⟨hCl,U,hU,hCU,fun _ hx ↦ hUW ⟨hx.1,hBW (ball_subset_closedBall hx.2)⟩⟩

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_compact_feature_closure_open_fibre_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_compact_feature_closure_open_fibre_domain

end JainFirst.Unconditional.DiscNonlinear
