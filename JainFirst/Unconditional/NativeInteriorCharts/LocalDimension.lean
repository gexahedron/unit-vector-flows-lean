module

public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Recognize the frozen interval-neighborhood predicate using the
dimension of a genuine retained finite-dimensional quotient chart. -/

@[expose] public noncomputable section

open Filter Function Module Set TauCeti Topology
open scoped Topology

namespace JainFirst.Unconditional.NativeInteriorCharts

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {X K : Type*} [TopologicalSpace X]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- The given point has a neighbourhood homeomorphic to an open set of
the indicated model. The source neighbourhood need not itself be open,
conforming to the original definition of OneDimensionalPolygons. -/
def LocalOpenModel (x : X) (K : Type*) [TopologicalSpace K] : Prop :=
  ∃ U : Set X, U ∈ 𝓝 x ∧ ∃ V : Set K, IsOpen V ∧ Nonempty (U ≃ₜ V)

omit [NormedSpace ℝ K] in
private theorem localModel_openEmbedding_restrict {U W : Set X} (hW : IsOpen W) (hWU : W ⊆ U)
    {V : Set K} (hV : IsOpen V) (e : U ≃ₜ V) :
    IsOpenEmbedding (fun x : W ↦ (e (Set.inclusion hWU x) : K)) := by
  have hInc : IsOpenEmbedding (Set.inclusion hWU) :=
    Topology.IsOpenEmbedding.inclusion hWU (hW.preimage continuous_subtype_val)
  exact hV.isOpenEmbedding_subtypeVal.comp (e.isOpenEmbedding.comp hInc)

/-- The native local chart has kernel dimension one exactly when that
same point admits an interval neighbourhood. The reverse direction uses
invariance of dimension on a common nonempty open subspace, not just
constancy of the Fredholm index. -/
theorem localOpenModel_real_iff_finrank_eq_one [FiniteDimensional ℝ K] {x : X}
    (hK : LocalOpenModel x K) : LocalOpenModel x ℝ ↔ finrank ℝ K = 1 := by
  obtain ⟨U,hU,V,hV,⟨e⟩⟩ := hK
  constructor
  · rintro ⟨U',hU',V',hV',⟨e'⟩⟩
    obtain ⟨W,hWsub,hW,hx⟩ := mem_nhds_iff.1 (inter_mem hU hU')
    let : Nonempty W := ⟨⟨x,hx⟩⟩
    have h₀ := localModel_openEmbedding_restrict hW (hWsub.trans inter_subset_left) hV e
    have h₁ := localModel_openEmbedding_restrict hW (hWsub.trans inter_subset_right) hV' e'
    simpa only [Module.finrank_self] using h₀.finrank_eq h₁
  · intro h
    let e₀ : K ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq
      (h.trans (Module.finrank_self ℝ).symm)
    let g := e₀.toHomeomorph
    exact ⟨U,hU,g '' V,g.isOpenMap _ hV,⟨e.trans (g.isEmbedding.homeomorphImage V)⟩⟩

end JainFirst.Unconditional.NativeInteriorCharts

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.localOpenModel_real_iff_finrank_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.localOpenModel_real_iff_finrank_eq_one
