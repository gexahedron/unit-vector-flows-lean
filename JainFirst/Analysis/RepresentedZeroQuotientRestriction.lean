module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Homeomorph.Defs

/-!
# Restricting a represented quotient to literal sliced zeros

If the represented carrier agrees with the sliced zero equation on an
ambient open set, the literal sliced zeros embed openly into that same
carrier. Composing with an already constructed represented homeomorphism
then gives an open embedding in the original quotient space.
-/

public noncomputable section

open Function Set Topology

namespace JainFirst.Analysis

set_option autoImplicit false

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Zero Y]

/-- The lift uses the original ambient vector without changing its
coordinates. Its image is exactly the part of the represented carrier
over the given ambient open set. -/
theorem isOpenEmbedding_representedSlicedZeroLift
    (f : X → Y) (slice : X →L[ℝ] ℝ) (N : Set X) (hN : IsOpen N)
    (B : Set X) (hB : ∀ x ∈ N, x ∈ B ↔ f x = 0 ∧ slice x = 0) :
    let lift : {b : slice.ker // (b : X) ∈ N ∧ f (b : X) = 0} → B :=
      fun b ↦ ⟨(b.val : X), (hB _ b.property.1).2 ⟨b.property.2, b.val.property⟩⟩
    IsOpenEmbedding lift ∧ range lift = {b : B | (b : X) ∈ N} := by
  let Z := {b : slice.ker // (b : X) ∈ N ∧ f (b : X) = 0}
  let lift : Z → B :=
    fun b ↦ ⟨(b.val : X), (hB _ b.property.1).2 ⟨b.property.2, b.val.property⟩⟩
  have hContinuous : Continuous lift :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
      (fun b : Z ↦ (lift b).property)
  have hComposite : IsEmbedding ((Subtype.val : B → X) ∘ lift) := by
    change IsEmbedding (fun b : Z ↦ (b.val : X))
    exact (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : slice.ker → X)).comp
      (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : Z → slice.ker))
  have hEmbedding : IsEmbedding lift :=
    IsEmbedding.of_comp hContinuous continuous_subtype_val hComposite
  have hRange : range lift = {b : B | (b : X) ∈ N} := by
    ext b
    constructor
    · rintro ⟨z, rfl⟩
      exact z.property.1
    · intro hb
      have hzero := (hB (b : X) hb).1 b.property
      let z : Z := ⟨⟨(b : X), hzero.2⟩, hb, hzero.1⟩
      exact ⟨z, Subtype.ext rfl⟩
  have hOpenRange : IsOpen (range lift) := by
    rw [hRange]
    exact hN.preimage continuous_subtype_val
  exact ⟨⟨hEmbedding, hOpenRange⟩, hRange⟩

/-- The original represented homeomorphism restricts to an open
embedding of the literal sliced zeros into the unchanged target space. -/
theorem isOpenEmbedding_representedZeroQuotient
    {M : Type*} [TopologicalSpace M]
    (f : X → Y) (slice : X →L[ℝ] ℝ) (N : Set X) (hN : IsOpen N)
    (B : Set X) (hB : ∀ x ∈ N, x ∈ B ↔ f x = 0 ∧ slice x = 0)
    (O : Set M) (hO : IsOpen O) (H : B ≃ₜ O) :
    IsOpenEmbedding (fun b : {b : slice.ker // (b : X) ∈ N ∧ f (b : X) = 0} ↦
      (H ⟨(b.val : X), (hB _ b.property.1).2 ⟨b.property.2, b.val.property⟩⟩).val) := by
  have hLift := (isOpenEmbedding_representedSlicedZeroLift f slice N hN B hB).1
  exact hO.isOpenEmbedding_subtypeVal.comp (H.isOpenEmbedding.comp hLift)

end JainFirst.Analysis
