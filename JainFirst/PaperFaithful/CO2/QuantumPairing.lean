module

public import JainFirst.PaperFaithful.CO2.QuantumBasis
public import Mathlib.LinearAlgebra.Dual.Basis
import all JainFirst.PaperFaithful.CO2.QuantumBasis
import all JainFirst.CliffordQuantumJacobian

/-!
# The perfect quantum incidence pairing

Complementary products of factor point classes are dual. This constructs a perfect
pairing on the literal quantum presentation, with an explicit inverse, including the
empty product of spheres. It removes a free perfect-pairing input from the algebraic
Cardy deduction. Its comparison with geometric Poincaré duality uses the usual
identification of factor point classes.
-/

public noncomputable section

open Finset
open JainFirst.Floer JainFirst.CliffordClosedOpen

namespace JainFirst.PaperFaithful.CO2

set_option backward.isDefEq.respectTransparency false

variable {k ι : Type} [Field k] [Fintype ι] [DecidableEq ι]

private def complementEquiv : Finset ι ≃ Finset ι where
  toFun s := sᶜ
  invFun s := sᶜ
  left_inv := compl_compl
  right_inv := compl_compl

/-- The perfect pairing sending a point product to the dual complementary product. -/
def quantumPairing (q : ι → k) :
    SphereQuantumPresentation q ≃ₗ[k] Module.Dual k (SphereQuantumPresentation q) :=
  (quantumBasis q).equiv (quantumBasis q).dualBasis complementEquiv

/-- On the fixed incidence basis, the pairing is the complementary-subset matrix. -/
theorem quantumPairing_basis (q : ι → k) (s t : Finset ι) :
    quantumPairing q (∏ i ∈ s, pointClass q i) (∏ i ∈ t, pointClass q i) =
      if sᶜ = t then 1 else 0 := by
  rw [← quantumBasis_apply q s, ← quantumBasis_apply q t]
  rw [quantumPairing, Module.Basis.equiv_apply, Module.Basis.dualBasis_apply_self]
  simp [complementEquiv, eq_comm]

/-- The unit pairs to one with the top point class and to zero with the other cells. -/
theorem quantumPairing_one (q : ι → k) (s : Finset ι) :
    quantumPairing q 1 (∏ i ∈ s, pointClass q i) = if s = univ then 1 else 0 := by
  simpa only [Finset.prod_empty, Finset.compl_empty, eq_comm] using
    quantumPairing_basis q ∅ s

/-- The quantum pairing separates its first argument. -/
theorem quantumPairing_separates (q : ι → k) (a b : SphereQuantumPresentation q)
    (h : ∀ z, quantumPairing q a z = quantumPairing q b z) : a = b :=
  (quantumPairing q).injective (LinearMap.ext h)

/-- Pairing symmetry follows on all quantum classes from its complementary-subset matrix. -/
theorem quantumPairing_symm (q : ι → k) (a b : SphereQuantumPresentation q) :
    quantumPairing q a b = quantumPairing q b a := by
  have h : (quantumPairing q).toLinearMap = (quantumPairing q).toLinearMap.flip := by
    apply (quantumBasis q).ext
    intro s
    apply (quantumBasis q).ext
    intro t
    change quantumPairing q (quantumBasis q s) (quantumBasis q t) =
      quantumPairing q (quantumBasis q t) (quantumBasis q s)
    rw [quantumBasis_apply, quantumBasis_apply, quantumPairing_basis, quantumPairing_basis]
    have he : sᶜ = t ↔ tᶜ = s := compl_eq_comm
    simp only [he]
  exact LinearMap.congr_fun (LinearMap.congr_fun h a) b

/-- The perfect pairing on the actual finite-support incidence source, transported
through the fully normalized quantum presentation. -/
def incidencePairing (q : ι → k) :
    (Finset ι →₀ k) ≃ₗ[k] Module.Dual k (Finset ι →₀ k) :=
  (quantumPresentation q).symm ≪≫ₗ quantumPairing q ≪≫ₗ
    (quantumPresentation q).symm.dualMap

/-- On the literal source basis, this is the ordinary complementary-cell pairing. -/
theorem incidencePairing_single (q : ι → k) (s t : Finset ι) :
    incidencePairing q (Finsupp.single s 1) (Finsupp.single t 1) =
      if sᶜ = t then 1 else 0 := by
  have hs : (quantumPresentation q).symm (Finsupp.single s 1) =
      ∏ i ∈ s, pointClass q i :=
    (LinearEquiv.symm_apply_eq _).mpr (quantumPresentation_prod q s).symm
  have ht : (quantumPresentation q).symm (Finsupp.single t 1) =
      ∏ i ∈ t, pointClass q i :=
    (LinearEquiv.symm_apply_eq _).mpr (quantumPresentation_prod q t).symm
  change quantumPairing q ((quantumPresentation q).symm (Finsupp.single s 1))
    ((quantumPresentation q).symm (Finsupp.single t 1)) = _
  rw [hs, ht, quantumPairing_basis]

end JainFirst.PaperFaithful.CO2
