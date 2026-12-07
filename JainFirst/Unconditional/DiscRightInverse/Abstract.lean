module

public import JainFirst.Native.GluingNodalMatchingNorm
public import JainFirst.StripGluingInverse
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Abstract Banach lemmas for the nodal inverse (lane `disc_right_inverse`, part D1)

Action `uniform-right-inverse`, first half (the inverse of the limit operator).

* `exists_rightInverse_of_surjective_isFredholm`: a surjective Fredholm operator has a bounded
  linear right inverse (the project's `StripGluing.exists_rightInverse_of_surjective_fredholm`,
  which runs through the Fredholm splitting of TauCeti; no completeness is added).
* `exists_subspace_lift`: a bounded linear map onto a finite-dimensional space which is still onto
  on a subspace `S` has a bounded linear lift into `S`.
* `surjective_domRestrict_ker_of_kernel_onto`, `exists_kernel_lift`: the same for the kernel of an
  operator, from the kernel surjectivity in the form retained by the graph-disc evaluation records
  (`∀ v, ∃ x, D x = 0 ∧ ev x = v`).
* `exists_nodalPair_rightInverse_of_regular`: from a surjective Fredholm disc operator whose
  evaluation is onto on its kernel and any operator `D'` with a right inverse `Q'`, the component
  inverse `Q`, the lift `K` and the node-matched right inverse with the bound of
  `nodalPair_rightInverse_norm` are produced together.
-/

@[expose] public noncomputable section

open Function

namespace JainFirst.Unconditional.DiscRightInverse

open JainFirst.Native.Gluing

set_option autoImplicit false

variable {E F P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- (D1) A surjective Fredholm operator has a bounded linear right inverse. -/
theorem exists_rightInverse_of_surjective_isFredholm (D : E →L[ℝ] F)
    (hFred : D.IsFredholm) (honto : Surjective D) :
    ∃ Q : F →L[ℝ] E, D.comp Q = ContinuousLinearMap.id ℝ F :=
  StripGluing.exists_rightInverse_of_surjective_fredholm D hFred honto

/-- (D1) A bounded linear map onto a finite-dimensional space, still onto on a subspace `S`, has a
bounded linear lift into `S`. -/
theorem exists_subspace_lift [FiniteDimensional ℝ P] (S : Submodule ℝ E) (ev : E →L[ℝ] P)
    (honto : Surjective (ev.domRestrict S)) :
    ∃ K : P →L[ℝ] S, (ev.domRestrict S).comp K = ContinuousLinearMap.id ℝ P :=
  (ev.domRestrict S).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 honto)

/-- Kernel surjectivity in the form `∀ v, ∃ x, D x = 0 ∧ ev x = v` is surjectivity of the
evaluation restricted to the kernel. -/
theorem surjective_domRestrict_ker_of_kernel_onto (D : E →L[ℝ] F) (ev : E →L[ℝ] P)
    (h : ∀ v : P, ∃ x : E, D x = 0 ∧ ev x = v) :
    Surjective (ev.domRestrict D.ker) := by
  intro v
  obtain ⟨x, hx, hv⟩ := h v
  exact ⟨⟨x, hx⟩, hv⟩

/-- (D1) A bounded linear lift of the evaluation into the kernel of the operator. -/
theorem exists_kernel_lift [FiniteDimensional ℝ P] (D : E →L[ℝ] F) (ev : E →L[ℝ] P)
    (h : ∀ v : P, ∃ x : E, D x = 0 ∧ ev x = v) :
    ∃ K : P →L[ℝ] D.ker,
      (ev.domRestrict D.ker).comp K = ContinuousLinearMap.id ℝ P :=
  exists_subspace_lift D.ker ev (surjective_domRestrict_ker_of_kernel_onto D ev h)

variable {E' F' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- (D1) The node-matched right inverse with the component inverse and the lift produced from the
regularity of the disc operator and its evaluation. Only `Q'` (for the second component) is a
datum here; it is an input because the strip side produces it from its own invertibility. -/
theorem exists_nodalPair_rightInverse_of_regular [FiniteDimensional ℝ P]
    (D : E →L[ℝ] F) (D' : E' →L[ℝ] F') (ev : E →L[ℝ] P) (ev' : E' →L[ℝ] P)
    (hFred : D.IsFredholm) (honto : Surjective D)
    (hev : ∀ v : P, ∃ x : E, D x = 0 ∧ ev x = v)
    (Q' : F' →L[ℝ] E') (hQ' : D'.comp Q' = ContinuousLinearMap.id ℝ F') :
    ∃ (Q : F →L[ℝ] E) (K : P →L[ℝ] D.ker),
      D.comp Q = ContinuousLinearMap.id ℝ F ∧
      (ev.domRestrict D.ker).comp K = ContinuousLinearMap.id ℝ P ∧
      ∃ R : (F × F') →L[ℝ] (nodeDifference ev ev').ker,
        ((D.prodMap D').domRestrict (nodeDifference ev ev').ker).comp R =
          ContinuousLinearMap.id ℝ (F × F') ∧
        ‖R‖ ≤ (1 + ‖K‖ * (‖ev‖ + ‖ev'‖)) * max ‖Q‖ ‖Q'‖ := by
  obtain ⟨Q, hQ⟩ := exists_rightInverse_of_surjective_isFredholm D hFred honto
  obtain ⟨K, hK⟩ := exists_kernel_lift D ev hev
  exact ⟨Q, K, hQ, hK, nodalPair_rightInverse_norm D D' ev ev' Q Q' K hQ hQ' hK⟩

end JainFirst.Unconditional.DiscRightInverse
