module

public import JainFirst.Pairwise.NativeHeightFiniteVertex
import JainFirst.Pairwise.NativeSelectedStageChainClass
import all JainFirst.Floer.StripClassCore
import all JainFirst.Floer.StripQuotientClass
import all JainFirst.Pairwise.NativeHeightCompletedReversal
import all JainFirst.Pairwise.NativeCoefficientModuli
import all JainFirst.Native.StripReversalClass

/-!
# Reversing a closed pair of native height strips

The two individual weights can change. Their product is the evaluation
of a closed labelled class. Reversing both arrows with their order
reversed preserves that evaluation. Reindexing the two entire finite
fibres handles empty fibres without any reference orbit.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.NativeTorusWeights

open Floer Floer.SplitProduct TrineAmbient NativeTrineWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

private theorem native_moduli_ends {D : StripData trineProductForm}
    {x y : HamiltonianChord D (nativeLabels false) (nativeLabels true)}
    (q : StripModuli x y) :
    PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels q.polygonClass =
      NativeSelectedStageChain.chordEndChain x - NativeSelectedStageChain.chordEndChain y := by
  induction q using Quotient.inductionOn with
  | h u => exact NativeSelectedStageChain.strip_boundary u.val

variable {K : Type} [Field K]
  (ε : ℝ) (D : StripData trineProductForm)
  (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
  (hρ : ∀ (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
    D.complexStructure.tangentEndomorphism (t, ambientAntipode p)
      (mfderiv I₃ I₃ ambientAntipode p v) =
        -mfderiv I₃ I₃ ambientAntipode p
          (D.complexStructure.tangentEndomorphism (t, p) v))

variable {x y : HamiltonianChord D (nativeLabels false) (nativeLabels true)}

/-- The two signed endpoint chains cancel before taking the character. -/
theorem nativeHeightReversal_pair_weight (lambda : Fin 3 → Kˣ)
    (q : IsolatedStrip x y) (r : IsolatedStrip y x) :
    nativeModuliWeight lambda ((nativeHeightReversal ε D hH hρ).isolatedStripHomeomorph q).val *
        nativeModuliWeight lambda ((nativeHeightReversal ε D hH hρ).isolatedStripHomeomorph r).val =
      nativeModuliWeight lambda q.val * nativeModuliWeight lambda r.val := by
  have hc : PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels
      (q.val.polygonClass + r.val.polygonClass) = 0 := by
    rw [map_add, native_moduli_ends, native_moduli_ends, sub_add_sub_cancel, sub_self]
  have hw : nativePolygonWeight lambda
      (-nativeAntipodalLabelledClassMap (q.val.polygonClass + r.val.polygonClass)) =
      nativePolygonWeight lambda (q.val.polygonClass + r.val.polygonClass) :=
    congrArg Additive.toMul (nativePolygonEvaluation_antipode_closed lambda _ hc)
  rw [map_add, neg_add, nativePolygonWeight_add, nativePolygonWeight_add] at hw
  unfold nativeModuliWeight
  rw [StripAntiSymmetry.isolatedStripHomeomorph_polygonClass,
    StripAntiSymmetry.isolatedStripHomeomorph_polygonClass, nativeHeightReversal_labelledClassMap]
  exact hw

variable [rigid : ∀ (input output : HamiltonianChord D
    (nativeLabels false) (nativeLabels true)), Fintype (IsolatedStrip input output)]

/-- The reversed closed pair gives the identical product over the original
field, using both full isolated quotients with their given finite instances. -/
theorem nativeHeightReversal_pair_count (lambda : Fin 3 → Kˣ)
    (x y : HamiltonianChord D (nativeLabels false) (nativeLabels true)) :
    nativeHeightFiniteCount D lambda x y * nativeHeightFiniteCount D lambda y x =
      nativeHeightFiniteCount D lambda ((nativeHeightReversal ε D hH hρ).chord x)
        ((nativeHeightReversal ε D hH hρ).chord y) *
      nativeHeightFiniteCount D lambda ((nativeHeightReversal ε D hH hρ).chord y)
        ((nativeHeightReversal ε D hH hρ).chord x) := by
  let A := nativeHeightReversal ε D hH hρ
  let e : IsolatedStrip x y ≃ IsolatedStrip (A.chord y) (A.chord x) :=
    A.isolatedStripHomeomorph.toEquiv
  let f : IsolatedStrip y x ≃ IsolatedStrip (A.chord x) (A.chord y) :=
    A.isolatedStripHomeomorph.toEquiv
  have he := e.sum_comp (fun q ↦ (nativeModuliWeight lambda q.val : K))
  have hf := f.sum_comp (fun r ↦ (nativeModuliWeight lambda r.val : K))
  symm
  rw [mul_comm]
  unfold nativeHeightFiniteCount
  rw [← he, ← hf, Fintype.sum_mul_sum, Fintype.sum_mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  exact congrArg (fun z : Kˣ ↦ (z : K)) (nativeHeightReversal_pair_weight ε D hH hρ lambda q r)

include hρ in
/-- Rows are outputs. For either order of the two circles this is the
identity between the opposite crossing products at the two endpoint bits. -/
theorem nativeHeightFiniteMatrix_reversed_product (lambda : Fin 3 → Kˣ) (o : Bool) :
    nativeHeightFiniteMatrix ε D hH lambda (!o, false) (o, false) *
        nativeHeightFiniteMatrix ε D hH lambda (o, false) (!o, false) =
      nativeHeightFiniteMatrix ε D hH lambda (!o, true) (o, true) *
        nativeHeightFiniteMatrix ε D hH lambda (o, true) (!o, true) := by
  have h := nativeHeightReversal_pair_count ε D hH hρ lambda
    (nativeHeightFourChord ε D hH (o, false)) (nativeHeightFourChord ε D hH (!o, false))
  rw [nativeHeightFourChord_reversal, nativeHeightFourChord_reversal] at h
  exact h

end JainFirst.Pairwise.NativeTorusWeights
