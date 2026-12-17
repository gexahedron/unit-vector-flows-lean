module

public import JainFirst.PSSClassCounts
public import TauCeti.Geometry.Manifold.Boundary.OneDimensional
import all JainFirst.PSSClassCounts

/-! Boundary parity for the original weights of a compact one-manifold.
A continuous discrete weight restricts the whole geometric boundary to
a clopen compact manifold, allowing parity to be applied in that fibre. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti Topology TopologicalSpace
open scoped BigOperators Manifold

namespace JainFirst.Pairwise.NativeCylindricalWeightedBoundary

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {X A R : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 1) X]
  [CompactSpace X] [T2Space X] [TopologicalSpace R] [DiscreteTopology R]

/-- Every weight fibre of the actual boundary has even cardinality.
The open-set charted space restricts the given charts; no new
compactification or boundary enumeration is selected. -/
theorem even_weight_fibre (i : A → X) (hi : Injective i)
    (hBoundary : (𝓡∂ 1).boundary X = range i) (w : X → R) (hw : Continuous w) (r : R) :
    Even (Nat.card {a : A // w (i a) = r}) := by
  classical
  let C : Set X := w ⁻¹' {r}
  let O : Opens X := ⟨C, (isOpen_discrete {r}).preimage hw⟩
  have hc : IsClosed C := isClosed_singleton.preimage hw
  let : CompactSpace O := isCompact_iff_compactSpace.mp hc.isCompact
  have hBoundaryO : (𝓡∂ 1).boundary O = (↑) ⁻¹' range i := by
    rw [ModelWithCorners.boundary_open, hBoundary]
  let f (a : {a : A // w (i a) = r}) : {x : O // x ∈ (𝓡∂ 1).boundary O} :=
    ⟨⟨i a.val, a.property⟩, by
      rw [hBoundaryO]
      exact ⟨a.val, rfl⟩⟩
  have hf : Bijective f := by
    constructor
    · intro a b hab
      apply Subtype.ext
      exact hi (congrArg (fun x : {x : O // x ∈ (𝓡∂ 1).boundary O} ↦ x.val.val) hab)
    · intro z
      have hz : z.val.val ∈ range i := (Set.ext_iff.mp hBoundaryO z.val).mp z.property
      obtain ⟨a, ha⟩ := hz
      refine ⟨⟨a, (congrArg w ha).trans z.val.property⟩, ?_⟩
      exact Subtype.ext (Subtype.ext ha)
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_coe_set_eq]
  exact ModelWithCorners.even_ncard_boundary_euclideanHalfSpace_one

/-- Boundary parity by the weight itself implies that the weighted sum
vanishes over the original characteristic-two coefficients. -/
theorem weight_sum_eq_zero [CommRing R] [CharP R 2] [Fintype A]
    (i : A → X) (hi : Injective i) (hBoundary : (𝓡∂ 1).boundary X = range i)
    (w : X → R) (hw : Continuous w) :
    ∑ a, w (i a) = 0 := by
  classical
  have he : PSS.ClasswiseBoundaryEven (w ∘ i) :=
    even_weight_fibre i hi hBoundary w hw
  have hz := PSS.classCount_zero_of_boundaryEven (w ∘ i) he
  have hsum : Floer.modTwoClassCount (w ∘ i) =
      ∑ a : A, AddMonoidAlgebra.single (w (i a)) (1 : ZMod 2) := by
    unfold Floer.modTwoClassCount
    rw [Subsingleton.elim (Fintype.ofFinite A) (inferInstance : Fintype A)]
    rfl
  rw [hsum] at hz
  let ev : AddMonoidAlgebra (ZMod 2) R →+ R :=
    AddMonoidAlgebra.liftNC (ZMod.castHom (dvd_refl 2) R).toAddMonoidHom
      (fun x : Multiplicative R ↦ x.toAdd)
  have heval := congrArg ev hz
  simpa [ev] using heval

end JainFirst.Pairwise.NativeCylindricalWeightedBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalWeightedBoundary.even_weight_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalWeightedBoundary.even_weight_fibre

/-- info: 'JainFirst.Pairwise.NativeCylindricalWeightedBoundary.weight_sum_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalWeightedBoundary.weight_sum_eq_zero
