module

public import JainFirst.NativeInterface.V2.AffineCenteredCornerSpace
public import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Compactness.SigmaCompact

/-! Local compactness and transfer of countability for the actual
fixed-label harmonic corner quotient. -/

open Filter Set TopologicalSpace Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

variable {O : Type} {n : ℕ}

namespace AffineCenteredChart

variable {X : Fin (n+1) → O} (A : AffineCenteredChart X)

theorem isClosed_parameterCone :
    IsClosed {p : SewingParameters A.tree.edges A.tree.bodyCount | ∀ e, 0 ≤ p.1 e} := by
  have h : {p : SewingParameters A.tree.edges A.tree.bodyCount | ∀ e, 0 ≤ p.1 e} =
      ⋂ e : Fin A.tree.edges, {p : SewingParameters A.tree.edges A.tree.bodyCount | 0 ≤ p.1 e} := by
    ext p
    simp only [mem_iInter,mem_ofPred_eq]
  rw [h]
  exact isClosed_iInter fun e ↦ isClosed_le continuous_const ((continuous_apply e).comp continuous_fst)

theorem parameterCone_locallyCompact : LocallyCompactSpace A.ParameterCone :=
  A.isClosed_parameterCone.locallyCompactSpace

end AffineCenteredChart

/-- Each point of the actual quotient has arbitrarily small compact
neighborhoods originating in a single harmonic cone. -/
theorem affineCenteredCornerSpace_locallyCompact (X : Fin (n+1) → O) :
    LocallyCompactSpace (AffineCenteredCornerSpace X) := by
  constructor
  intro x U hU
  have hQ : IsQuotientMap (affineCenteredCornerProj X) := isQuotientMap_quotient_mk'
  obtain ⟨⟨A,p⟩,rfl⟩ := hQ.surjective x
  let := A.parameterCone_locallyCompact
  let hA := A.intoCornerSpace_isOpenEmbedding
  have hPre : A.intoCornerSpace ⁻¹' U ∈ 𝓝 p := hA.continuous.continuousAt hU
  obtain ⟨K,hK,hsub,hKc⟩ := local_compact_nhds hPre
  exact ⟨A.intoCornerSpace '' K, hA.isOpenMap.image_mem_nhds hK,
    image_subset_iff.mpr hsub, hKc.image hA.continuous⟩

/-- The coordinate images of any actual countable cover form a second
countable open quotient. -/
theorem affineCenteredCornerSpace_secondCountable_of_cover (X : Fin (n+1) → O)
    {ι : Type} [Countable ι] (A : ι → AffineCenteredChart X)
    (hA : ∀ x : AffineCenteredCornerSpace X, ∃ i, x ∈ range (A i).intoCornerSpace) :
    SecondCountableTopology (AffineCenteredCornerSpace X) := by
  let f (p : Σ i : ι, (A i).ParameterCone) : AffineCenteredCornerSpace X :=
    (A p.1).intoCornerSpace p.2
  have hS : Function.Surjective f := by
    intro x
    obtain ⟨i,p,hp⟩ := hA x
    exact ⟨⟨i,p⟩,hp⟩
  have hC : Continuous f := continuous_sigma fun i ↦ (A i).intoCornerSpace_isOpenEmbedding.continuous
  have hO : IsOpenMap f := isOpenMap_sigma.mpr fun i ↦ (A i).intoCornerSpace_isOpenEmbedding.isOpenMap
  exact (show IsOpenQuotientMap f from ⟨hS,hC,hO⟩).secondCountableTopology

end JainFirst.NativeInterface.V2
