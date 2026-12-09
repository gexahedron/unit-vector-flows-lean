module

public import JainFirst.PaperFaithful.Pearl.CountedMaps
public import JainFirst.PSSClassBookkeeping
import all JainFirst.PSSClassBookkeeping
import all JainFirst.PaperFaithful.Pearl.CountedMaps
import all JainFirst.FloerCountData

/-!
# Coefficient transport for the same capped PSS configurations

AD05 includes comparison of the common ambient cocycle/end normalization with the
relative-character convention used by BC12. After the native geometric class identity
has been proved, changing reference caps gives exactly the generator rescaling below.
The configurations are unchanged. Their class labels change by incoming cap plus piece
minus outgoing cap. This does not assert that the native gluing or triangulation has
that class: it proves the algebraic consequence of that precise class specification.

This transport retains the full additive class group. In particular it makes no attempt
to descend the trine character to the Maslov quotient.
-/

public noncomputable section

open scoped BigOperators

namespace JainFirst.PaperFaithful.Pearl

set_option backward.isDefEq.respectTransparency false

variable {Γ k : Type} [AddCommGroup Γ] [Field k] [CharP k 2]

omit [CharP k 2] in
/-- AD05, adaptation. The capped class has exactly the incoming and outgoing generator
factors specified by the common character. -/
theorem cappedClass_weight (w : Γ →+ Additive kˣ) (incoming piece outgoing : Γ) :
    (Additive.toMul (w (PSS.cappedClass incoming piece outgoing)) : kˣ).val =
      (Additive.toMul (w incoming) : kˣ).val * (Additive.toMul (w piece) : kˣ).val *
        ((Additive.toMul (w outgoing) : kˣ).val⁻¹) := by
  simp only [PSS.cappedClass, map_sub, map_add, toMul_sub, toMul_add,
    Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv]

/-- AD05, adaptation. Replacing caps rescales the entire finite count by the two generator
units, rather than changing the underlying moduli or assuming an arbitrary comparison. -/
theorem classCount_capping (w : Γ →+ Additive kˣ) {T : Type} [Finite T]
    (label : T → Γ) (incoming outgoing : Γ) :
    FloerCountData.weightSpecialization w
        (Floer.modTwoClassCount (fun u ↦ PSS.cappedClass incoming (label u) outgoing)) =
      (Additive.toMul (w incoming) : kˣ).val *
        FloerCountData.weightSpecialization w (Floer.modTwoClassCount label) *
          ((Additive.toMul (w outgoing) : kˣ).val⁻¹) := by
  let : Fintype T := Fintype.ofFinite T
  unfold Floer.modTwoClassCount
  simp only [map_sum, FloerCountData.weightSpecialization_single, map_one, one_mul]
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun u _ ↦ cappedClass_weight w incoming (label u) outgoing

namespace MapFamily

variable {I J : Type} (D : MapFamily I J Γ)

/-- AD05, adaptation. The same PSS configurations labelled using new reference caps.
The change is pointwise on actual configuration classes, before any counting. -/
def recap (incoming : I → Γ) (outgoing : J → Γ) : MapFamily I J Γ where
  moduli := D.moduli
  relClass i j u := PSS.cappedClass (incoming i) (D.relClass i j u) (outgoing j)

/-- AD05, adaptation. A cap change preserves finiteness because no configurations change. -/
theorem recap_finite (hf : D.FiniteFibres) (incoming : I → Γ) (outgoing : J → Γ) :
    (D.recap incoming outgoing).FiniteFibres := hf

variable [Fintype J]

/-- AD05, adaptation. The matrix entry of the recapped count map is related to the
original count map by the exact two generator units, with the same character throughout. -/
theorem recap_map_entry (hf : D.FiniteFibres) (w : Γ →+ Additive kˣ)
    (incoming : I → Γ) (outgoing : J → Γ) (i : I) (j : J) :
    (D.recap incoming outgoing).map (D.recap_finite hf incoming outgoing)
        (FloerCountData.weightSpecialization w) (Finsupp.single i 1) j =
      (Additive.toMul (w (incoming i)) : kˣ).val *
        D.map hf (FloerCountData.weightSpecialization w) (Finsupp.single i 1) j *
          ((Additive.toMul (w (outgoing j)) : kˣ).val⁻¹) := by
  let : ∀ i j, Finite (D.moduli i j) := hf
  rw [MapFamily.map_entry, MapFamily.map_entry]
  exact classCount_capping w (D.relClass i j) (incoming i) (outgoing j)

end MapFamily

end JainFirst.PaperFaithful.Pearl
