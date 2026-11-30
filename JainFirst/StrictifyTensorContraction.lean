module

public import JainFirst.ParityHomologyContraction
public import TauCeti.LinearAlgebra.PiTensorProduct.SlotSum

/-!
# Dependent parity tensor contractions in characteristic two

Special contractions on the factors of an ordered finite tensor product induce a special
contraction on that tensor product. This packages Tau Ceti's dependent characteristic-two
slot sum and slot homotopy, with all three side conditions proved. The inclusion and
projection are even and the homotopy is odd for the actual parity total-degree pieces.

The final theorem gives an explicit primitive for a chain-map defect which vanishes on the
included tensor product. Closedness alone is not asserted to imply that vanishing.
-/

public noncomputable section

open scoped TensorProduct BigOperators
open TauCeti

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Strictify

universe w i v v' v''

variable {K : Type w} [CommRing K] [CharP K 2]
  {I : Type i} [Fintype I] [LinearOrder I]
  {M : I → Type v} {N : I → Type v'}
  [∀ j, AddCommGroup (M j)] [∀ j, Module K (M j)]
  [∀ j, AddCommGroup (N j)] [∀ j, Module K (N j)]
  {dM : ∀ j, Module.End K (M j)} {dN : ∀ j, Module.End K (N j)}
  (c : ∀ j, LinearSpecialContraction (dM j) (dN j))

private theorem double_zero {V : Type*} [AddCommGroup V] [Module K V] (x : V) :
    x + x = 0 := by
  rw [← two_smul K x, CharTwo.two_eq_zero, zero_smul]

/-- The ordered tensor homotopy applies inclusion-projection before its distinguished slot. -/
@[expose]
def tensorHomotopy : Module.End K (⨂[K] j, M j) :=
  TauCeti.PiTensorProduct.slotHomotopy I (fun j ↦ (c j).incl ∘ₗ (c j).proj)
    (fun j ↦ (c j).homotopy)

omit [CharP K 2] in
/-- The tensor homotopy on a pure tensor is the sum of its explicit single-slot actions. -/
theorem tensorHomotopy_tprod (x : ∀ j, M j) :
    tensorHomotopy c (PiTensorProduct.tprod K x) =
      ∑ j, PiTensorProduct.tprod K
        (Function.update (fun k ↦ if k < j then (c k).incl ((c k).proj (x k)) else x k)
          j ((c j).homotopy (x j))) :=
  TauCeti.PiTensorProduct.slotHomotopy_tprod _ _ _

/-- The tensor product of a dependent finite family of special contractions.
The differential is the unsigned slot sum; no integer grading is assumed. -/
@[expose]
def tensorContraction :
    LinearSpecialContraction (TauCeti.PiTensorProduct.slotSum I dM)
      (TauCeti.PiTensorProduct.slotSum I dN) where
  incl := PiTensorProduct.map (fun j ↦ (c j).incl)
  proj := PiTensorProduct.map (fun j ↦ (c j).proj)
  homotopy := tensorHomotopy c
  dM_comp_incl := TauCeti.PiTensorProduct.slotSum_comp_map _
    (fun j ↦ (c j).dM_comp_incl)
  proj_comp_dM := (TauCeti.PiTensorProduct.slotSum_comp_map _
    (fun j ↦ (c j).proj_comp_dM.symm)).symm
  proj_comp_incl := by
    rw [← PiTensorProduct.map_comp]
    simp
  dM_comp_homotopy_add_homotopy_comp_dM := by
    have hde (j : I) : dM j ∘ₗ ((c j).incl ∘ₗ (c j).proj) =
        ((c j).incl ∘ₗ (c j).proj) ∘ₗ dM j := by
      rw [← LinearMap.comp_assoc, (c j).dM_comp_incl, LinearMap.comp_assoc,
        ← (c j).proj_comp_dM, LinearMap.comp_assoc]
    rw [tensorHomotopy, TauCeti.PiTensorProduct.slotSum_comp_slotHomotopy_add
      (fun _ x ↦ double_zero (K := K) x) hde
      (fun j ↦ (c j).dM_comp_homotopy_add_homotopy_comp_dM), PiTensorProduct.map_comp]
  homotopy_comp_incl := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      PiTensorProduct.map_tprod, tensorHomotopy_tprod, LinearMap.zero_apply]
    apply Finset.sum_eq_zero
    intro j hj
    exact (PiTensorProduct.tprod K).map_coord_zero j (by simp)
  proj_comp_homotopy := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      tensorHomotopy_tprod, map_sum, PiTensorProduct.map_tprod, LinearMap.zero_apply]
    apply Finset.sum_eq_zero
    intro j hj
    exact (PiTensorProduct.tprod K).map_coord_zero j (by simp)
  homotopy_comp_homotopy := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      tensorHomotopy_tprod, map_sum, LinearMap.zero_apply]
    apply Finset.sum_eq_zero
    intro j hj
    apply Finset.sum_eq_zero
    intro k hk
    rcases lt_trichotomy k j with hkj | rfl | hjk
    · exact (PiTensorProduct.tprod K).map_coord_zero k (by simp [hkj, hkj.ne])
    · exact (PiTensorProduct.tprod K).map_coord_zero k (by simp)
    · exact (PiTensorProduct.tprod K).map_coord_zero j (by simp [hjk, hjk.ne, hjk.ne'])

/-- The tensor contraction includes each factor by its original inclusion. -/
@[simp]
theorem tensorContraction_incl :
    (tensorContraction c).incl = PiTensorProduct.map (fun j ↦ (c j).incl) := rfl

/-- The tensor contraction projects each factor by its original projection. -/
@[simp]
theorem tensorContraction_proj :
    (tensorContraction c).proj = PiTensorProduct.map (fun j ↦ (c j).proj) := rfl

/-- The tensor contraction has the explicit ordered homotopy. -/
@[simp]
theorem tensorContraction_homotopy : (tensorContraction c).homotopy = tensorHomotopy c := rfl

section Parity

variable (G : ∀ j, InternalGrading K (M j) (ZMod 2))
  (H : ∀ j, InternalGrading K (N j) (ZMod 2))
  (hi : ∀ j, TauCeti.LinearMap.IsHomogeneous (c j).incl (H j).piece (G j).piece 0)
  (hp : ∀ j, TauCeti.LinearMap.IsHomogeneous (c j).proj (G j).piece (H j).piece 0)
  (hh : ∀ j, TauCeti.LinearMap.IsHomogeneous (c j).homotopy (G j).piece (G j).piece 1)

include hi in
/-- Even factorwise inclusions give an even inclusion of the parity tensor product. -/
theorem tensorContraction_incl_isHomogeneous :
    TauCeti.LinearMap.IsHomogeneous (tensorContraction c).incl
      (TauCeti.PiTensorProduct.totalDegreePiece I (fun j ↦ (H j).piece))
      (TauCeti.PiTensorProduct.totalDegreePiece I (fun j ↦ (G j).piece)) 0 := by
  simpa only [tensorContraction_incl, Finset.sum_const_zero] using
    TauCeti.PiTensorProduct.isHomogeneous_map (a := fun _ ↦ (0 : ZMod 2)) hi

include hp in
/-- Even factorwise projections give an even projection of the parity tensor product. -/
theorem tensorContraction_proj_isHomogeneous :
    TauCeti.LinearMap.IsHomogeneous (tensorContraction c).proj
      (TauCeti.PiTensorProduct.totalDegreePiece I (fun j ↦ (G j).piece))
      (TauCeti.PiTensorProduct.totalDegreePiece I (fun j ↦ (H j).piece)) 0 := by
  simpa only [tensorContraction_proj, Finset.sum_const_zero] using
    TauCeti.PiTensorProduct.isHomogeneous_map (a := fun _ ↦ (0 : ZMod 2)) hp

include hi hp hh in
/-- Odd factorwise homotopies give an odd homotopy of the parity tensor product. -/
theorem tensorContraction_homotopy_isHomogeneous :
    TauCeti.LinearMap.IsHomogeneous (tensorContraction c).homotopy
      (TauCeti.PiTensorProduct.totalDegreePiece I (fun j ↦ (G j).piece))
      (TauCeti.PiTensorProduct.totalDegreePiece I (fun j ↦ (G j).piece)) 1 := by
  exact TauCeti.PiTensorProduct.isHomogeneous_slotHomotopy
    (fun j ↦ by simpa using (hi j).comp (hp j)) hh

end Parity

variable {P : Type v''} [AddCommGroup P] [Module K P]

/-- The explicit primitive of a defect on a dependent tensor product. -/
@[expose]
def tensorDefectPrimitive (B : (⨂[K] j, M j) →ₗ[K] P) :
    (⨂[K] j, M j) →ₗ[K] P := B ∘ₗ tensorHomotopy c

/-- A chain-map defect vanishing on the included tensor product has this explicit primitive.
Both hypotheses are exact linear identities, with no presumed higher A∞ compatibility. -/
theorem tensorDefectPrimitive_equation (B : (⨂[K] j, M j) →ₗ[K] P) (dP : Module.End K P)
    (hchain : B ∘ₗ TauCeti.PiTensorProduct.slotSum I dM = dP ∘ₗ B)
    (hzero : B ∘ₗ PiTensorProduct.map (fun j ↦ (c j).incl) = 0) :
    dP ∘ₗ tensorDefectPrimitive c B +
      tensorDefectPrimitive c B ∘ₗ TauCeti.PiTensorProduct.slotSum I dM = B := by
  have hc := (tensorContraction c).dM_comp_homotopy_add_homotopy_comp_dM
  rw [tensorContraction_homotopy] at hc
  rw [tensorDefectPrimitive, ← LinearMap.comp_assoc, ← hchain, LinearMap.comp_assoc,
    LinearMap.comp_assoc, ← LinearMap.comp_add, hc,
    LinearMap.comp_sub, LinearMap.comp_id, ← LinearMap.comp_assoc,
    tensorContraction_incl, hzero, LinearMap.zero_comp, sub_zero]

end JainFirst.Strictify
