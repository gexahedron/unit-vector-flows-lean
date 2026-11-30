module

public import JainFirst.NativeInterface.V2.AffineCenteredPartitionWeights
public import JainFirst.NativeInterface.V2.AffineCenteredPrototypeCover
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-! A countable locally finite smooth partition on the actual harmonic
corner space, together with preservation of common signed prescriptions. -/

open Filter Function Set Topology
open scoped BigOperators Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {O ι κ : Type} {n : ℕ} {X : Fin (n+1) → O}

namespace AffineCenteredPartition

/-- Every open cover of the genuine fixed-label harmonic quotient admits
a subordinate partition with countably many actual compact chart bumps. -/
theorem exists_subordinate (U : κ → Set (AffineCenteredCornerSpace X))
    (hU : ∀ i, IsOpen (U i)) (hCover : ⋃ i, U i = univ) :
    ∃ (ι : Type), Countable ι ∧ Nonempty (AffineCenteredPartition ι U) := by
  classical
  let := affineCenteredCornerSpace_t2 X
  let := affineCenteredCornerSpace_locallyCompact X
  let := affineCenteredCornerSpace_sigmaCompact X
  have hAt (x : AffineCenteredCornerSpace X) : ∃ i, x ∈ U i := by
    apply mem_iUnion.1
    rw [hCover]
    exact mem_univ x
  choose j hj using hAt
  have hB (x : AffineCenteredCornerSpace X) :=
    AffineCenteredBump.support_basis x (U (j x)) ((hU (j x)).mem_nhds (hj x))
  obtain ⟨ι,c,b,hc,hCov,hF⟩ :=
    refinement_of_locallyCompact_sigmaCompact_of_nhds_basis hB
  let := hF.encodable fun i ↦ ⟨c i,(hc i).1⟩
  have hCount : Countable ι := inferInstance
  exact ⟨ι,hCount,⟨AffineCenteredPartition.ofBumps U (j ∘ c) b hF hCov (fun i ↦ (hc i).2)⟩⟩

/-- A partition blend preserves any value shared by the contributing
coefficients. This applies pointwise to a prescribed germ. -/
theorem blend_eq {U : κ → Set (AffineCenteredCornerSpace X)} (P : AffineCenteredPartition ι U)
    {E : Type} [AddCommMonoid E] [Module ℝ E] (x : AffineCenteredCornerSpace X)
    (f : ι → E) (a : E) (h : ∀ i, P.weight i x ≠ 0 → f i = a) :
    (∑ᶠ i, P.weight i x • f i) = a := by
  have hF : (fun i ↦ P.weight i x • f i) = (fun i ↦ P.weight i x • a) := by
    funext i
    by_cases hz : P.weight i x = 0
    · simp only [hz,zero_smul]
    · rw [h i hz]
  have hS : HasFiniteSupport (fun i ↦ P.weight i x) :=
    (P.locallyFinite.point_finite x).subset fun _ hi ↦ subset_closure hi
  rw [hF,← finsum_smul' hS,P.sum_eq_one,one_smul]

end AffineCenteredPartition

namespace AffineCenteredPartitionGerm

/-- The finite ambient extension also preserves a common value
throughout its signed neighborhood, including all of its corners. -/
theorem signedBlend_eq {weight : ι → AffineCenteredCornerSpace X → ℝ}
    {A : AffineCenteredChart X} {p : A.ParameterCone}
    (G : AffineCenteredPartitionGerm weight A p) {E : Type}
    [AddCommMonoid E] [Module ℝ E]
    {y : SewingParameters A.tree.edges A.tree.bodyCount} (hy : y ∈ G.region)
    (f : ι → E) (a : E) (h : ∀ i ∈ G.active, f i = a) :
    (∑ i ∈ G.active, G.extension i y • f i) = a := by
  calc
    _ = ∑ i ∈ G.active, G.extension i y • a :=
      Finset.sum_congr rfl fun i hi ↦ congrArg (G.extension i y • ·) (h i hi)
    _ = (∑ i ∈ G.active, G.extension i y) • a := by rw [Finset.sum_smul]
    _ = a := by rw [G.sum_eq_one y hy,one_smul]

end AffineCenteredPartitionGerm
end JainFirst.NativeInterface.V2
