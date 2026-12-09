module

public import TauCeti.Geometry.Symplectic.CompatibleMetric
public import TauCeti.Geometry.Symplectic.SymplecticTransport
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Compatible Hilbert renorming of a finite-dimensional fibre

The compatible metric gives a Hilbert copy of the original real vector space.
The underlying identity is a continuous linear equivalence between the norms.
-/

public noncomputable section

open TauCeti
open scoped RealInnerProductSpace

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- The same real vector space with the Hilbert norm of a compatible pair. -/
@[expose] def CompatibleHilbertFibre (V : Type) [AddCommGroup V] [Module ℝ V]
    (form : SymplecticForm V) (J : AlmostComplexStructure V) (_ : form.Compatible J) := V

namespace CompatibleHilbertFibre

variable {V : Type} [AddCommGroup V] [Module ℝ V]
variable {form : SymplecticForm V} {J : AlmostComplexStructure V} (h : form.Compatible J)

local notation "H" => CompatibleHilbertFibre V form J h

instance : AddCommGroup H := by
  change AddCommGroup V
  infer_instance

instance : Module ℝ H := by
  change Module ℝ V
  infer_instance

/-- The compatible inner product core on the Hilbert copy. -/
@[expose, implicit_reducible] def metricCore : InnerProductSpace.Core ℝ H := by
  change InnerProductSpace.Core ℝ V
  exact h.innerProductCore

instance : NormedAddCommGroup H := (metricCore h).toNormedAddCommGroup
instance : InnerProductSpace ℝ H := .ofCore (metricCore h).toCore

instance [FiniteDimensional ℝ V] : FiniteDimensional ℝ H := by
  change FiniteDimensional ℝ V
  infer_instance

/-- The identity of the underlying real vector spaces. -/
@[expose] def linearEquiv : V ≃ₗ[ℝ] H := by
  change V ≃ₗ[ℝ] V
  exact LinearEquiv.refl ℝ V

/-- The transported symplectic form on the compatible Hilbert copy. -/
def symplecticForm : SymplecticForm H := form.transport (linearEquiv h)

/-- The transported complex structure on the compatible Hilbert copy. -/
def complexStructure : AlmostComplexStructure H := J.transport (linearEquiv h)

/-- The compatible metric on the Hilbert copy is the one from the transported pair. -/
theorem inner_eq_symplecticForm (v w : H) :
    ⟪v, w⟫ = symplecticForm h v (complexStructure h w) := by
  unfold symplecticForm complexStructure
  rw [SymplecticForm.transport_apply, AlmostComplexStructure.transport_apply,
    LinearEquiv.symm_apply_apply]
  rfl

end CompatibleHilbertFibre

section OriginalNorm

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {form : SymplecticForm V} {J : AlmostComplexStructure V} (h : form.Compatible J)

/-- The identity between the original norm and the compatible Hilbert norm is bounded
in both directions in finite dimension. -/
@[expose] def CompatibleHilbertFibre.toHilbert :
    V ≃L[ℝ] CompatibleHilbertFibre V form J h :=
  (CompatibleHilbertFibre.linearEquiv h).toContinuousLinearEquiv

@[simp]
theorem CompatibleHilbertFibre.toHilbert_toLinearEquiv :
    (CompatibleHilbertFibre.toHilbert h).toLinearEquiv = CompatibleHilbertFibre.linearEquiv h :=
  rfl

end OriginalNorm

end JainFirst.Native.Slice.Block
