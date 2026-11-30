module

public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Smooth partitions on open neighborhoods of actual signed source regions. -/

open Filter Function Set TopologicalSpace
open scoped ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {ι : Type*}

/-- A smooth partition in an open ambient neighborhood of a relative source region. -/
structure SignedSourcePartition (S : Set A) (U : ι → Set A) where
  neighborhood : Opens A
  covers : S ⊆ neighborhood
  weights : SmoothPartitionOfUnity ι 𝓘(ℝ, A) neighborhood
  subordinate : weights.IsSubordinate (fun i ↦ (Subtype.val : neighborhood → A) ⁻¹' U i)

namespace SignedSourcePartition

/-- Any ambient open cover of a set in a finite-dimensional source admits such a partition. -/
theorem exists_subordinate [FiniteDimensional ℝ A] (S : Set A) (U : ι → Set A)
    (hU : ∀ i, IsOpen (U i)) (hCover : S ⊆ ⋃ i, U i) :
    Nonempty (SignedSourcePartition S U) := by
  classical
  let W : Opens A := ⟨⋃ i, U i, isOpen_iUnion hU⟩
  let : LocallyCompactSpace W := W.isOpen.locallyCompactSpace
  let : SigmaCompactSpace W := sigmaCompactSpace_of_locallyCompact_secondCountable
  let U' (i : ι) := (Subtype.val : W → A) ⁻¹' U i
  have hU' (i : ι) : IsOpen (U' i) := (hU i).preimage continuous_subtype_val
  have hW : (univ : Set W) ⊆ ⋃ i, U' i := by
    intro x _
    obtain ⟨i,hi⟩ := mem_iUnion.1 x.property
    exact mem_iUnion.2 ⟨i,hi⟩
  obtain ⟨w,hw⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ, A)) isClosed_univ U' hU' hW
  exact ⟨⟨W,hCover,w,hw⟩⟩

/-- Lift source coordinates to an open neighborhood, using its chosen point outside it. -/
def lift {X : Type*} [TopologicalSpace X] (W : Opens X) (x₀ : W) (x : X) : W := by
  classical
  exact if hx : x ∈ W then ⟨x,hx⟩ else x₀

@[simp]
theorem lift_of_mem {X : Type*} [TopologicalSpace X] (W : Opens X) (x₀ : W) {x : X} (hx : x ∈ W) :
    lift W x₀ x = ⟨x,hx⟩ := by
  classical
  exact dite_eq_left hx

theorem contMDiffAt_lift (W : Opens A) (x₀ : W) {x : A} (hx : x ∈ W) :
    ContMDiffAt 𝓘(ℝ, A) 𝓘(ℝ, A) ∞ (lift W x₀) x := by
  apply (contMDiffAt_subtype_iff (U := W) (x := ⟨x,hx⟩)).1
  have he : (fun z : W ↦ lift W x₀ z.val) = id := by
    funext z
    rw [lift_of_mem W x₀ z.property]
    rfl
  rw [he]
  exact contMDiffAt_id

end SignedSourcePartition

end JainFirst.NativeInterface.V2
