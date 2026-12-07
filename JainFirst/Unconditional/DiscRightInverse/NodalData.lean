module

public import JainFirst.Unconditional.DiscRightInverse.Abstract
import all JainFirst.Native.GluingNodalMatching

/-!
# The data of a nodal inverse (lane `disc_right_inverse`, part D3, abstract bundle)

For operators `D : E →L F` (the disc) and `D' : E' →L F'` (the strip) matched at a node by
evaluations `ev : E →L P`, `ev' : E' →L P`, `NodalInverseData D D' ev ev'` bundles

* `discInverse` (`Q_disc`) with `D ∘ Q_disc = id`;
* `stripInverse` (`Q_strip`) with `D' ∘ Q_strip = id`;
* `lift` (`K : P →L ker D`) with `ev ∘ K = id`;
* `inverse` (`R : F × F' →L (nodeDifference ev ev').ker`), a right inverse of the node-matched
  operator `(D ⊕ D')` restricted to `{(ξ, η) : ev ξ = ev' η}`, with
  `‖R‖ ≤ (1 + ‖K‖ (‖ev‖ + ‖ev'‖)) max ‖Q_disc‖ ‖Q_strip‖` (`nodalPair_rightInverse_norm`).

The operators and evaluations are parameters, so the data cannot replace them.
`exists_nodalInverseData_of` builds the bundle on given `Q_disc`, `Q_strip`, `K`;
`nonempty_nodalInverseData` builds it from the regularity of `D` and `ev` and a right inverse of
`D'`.
-/

@[expose] public noncomputable section

open Function

namespace JainFirst.Unconditional.DiscRightInverse

open JainFirst.Native.Gluing

set_option autoImplicit false

variable {E F E' F' P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The component inverses, the evaluation lift and the matched right inverse with its bound, for
the given operators and evaluations. -/
structure NodalInverseData (D : E →L[ℝ] F) (D' : E' →L[ℝ] F') (ev : E →L[ℝ] P)
    (ev' : E' →L[ℝ] P) where
  /-- `Q_disc`. -/
  discInverse : F →L[ℝ] E
  discInverse_spec : D.comp discInverse = ContinuousLinearMap.id ℝ F
  /-- `Q_strip`. -/
  stripInverse : F' →L[ℝ] E'
  stripInverse_spec : D'.comp stripInverse = ContinuousLinearMap.id ℝ F'
  /-- `K`: a lift of the disc evaluation into the kernel of the disc operator. -/
  lift : P →L[ℝ] D.ker
  lift_spec : (ev.domRestrict D.ker).comp lift = ContinuousLinearMap.id ℝ P
  /-- `R`: the matched right inverse on the actual matching kernel. -/
  inverse : (F × F') →L[ℝ] (nodeDifference ev ev').ker
  inverse_spec : ((D.prodMap D').domRestrict (nodeDifference ev ev').ker).comp inverse =
    ContinuousLinearMap.id ℝ (F × F')
  inverse_norm : ‖inverse‖ ≤ (1 + ‖lift‖ * (‖ev‖ + ‖ev'‖)) * max ‖discInverse‖ ‖stripInverse‖

namespace NodalInverseData

variable {D : E →L[ℝ] F} {D' : E' →L[ℝ] F'} {ev : E →L[ℝ] P} {ev' : E' →L[ℝ] P}
  (N : NodalInverseData D D' ev ev')

/-- The norm of the matched right inverse. -/
def inverseNorm : ℝ := ‖N.inverse‖

/-- The explicit bound `(1 + ‖K‖ (‖ev‖ + ‖ev'‖)) max ‖Q_disc‖ ‖Q_strip‖`. -/
def bound : ℝ := (1 + ‖N.lift‖ * (‖ev‖ + ‖ev'‖)) * max ‖N.discInverse‖ ‖N.stripInverse‖

theorem inverseNorm_eq : N.inverseNorm = ‖N.inverse‖ := rfl

theorem inverseNorm_le_bound : N.inverseNorm ≤ N.bound := N.inverse_norm

theorem inverseNorm_nonneg : 0 ≤ N.inverseNorm := norm_nonneg N.inverse

/-- The node-matched operator. -/
abbrev matched : (nodeDifference ev ev').ker →L[ℝ] (F × F') :=
  (D.prodMap D').domRestrict (nodeDifference ev ev').ker

/-- The node-matched operator is onto. -/
theorem matched_surjective (N : NodalInverseData D D' ev ev') :
    Surjective (matched (D := D) (D' := D') (ev := ev) (ev' := ev')) := by
  intro y
  exact ⟨N.inverse y, DFunLike.congr_fun N.inverse_spec y⟩

/-- Both components of `R y` solve their equations. -/
theorem inverse_apply_fst (y : F × F') : D (N.inverse y).val.1 = y.1 :=
  congrArg Prod.fst (DFunLike.congr_fun N.inverse_spec y)

theorem inverse_apply_snd (y : F × F') : D' (N.inverse y).val.2 = y.2 :=
  congrArg Prod.snd (DFunLike.congr_fun N.inverse_spec y)

/-- The values of `R` satisfy the node matching condition. -/
theorem inverse_matching (y : F × F') : ev (N.inverse y).val.1 = ev' (N.inverse y).val.2 := by
  have h : nodeDifference ev ev' (N.inverse y).val = 0 := (N.inverse y).property
  change ev (N.inverse y).val.1 - ev' (N.inverse y).val.2 = 0 at h
  exact sub_eq_zero.1 h

/-- Membership in the matching kernel is equality of the two evaluations. -/
theorem mem_matching_iff (x : E × E') :
    x ∈ (nodeDifference ev ev').ker ↔ ev x.1 = ev' x.2 := by
  change ev x.1 - ev' x.2 = 0 ↔ _
  exact sub_eq_zero

/-- The pointwise estimate. -/
theorem norm_inverse_apply_le (y : F × F') : ‖N.inverse y‖ ≤ N.bound * ‖y‖ :=
  (N.inverse.le_opNorm y).trans (mul_le_mul_of_nonneg_right N.inverse_norm (norm_nonneg y))

end NodalInverseData

/-- The bundle on given component inverses and lift (through `nodalPair_rightInverse_norm`). -/
theorem exists_nodalInverseData_of (D : E →L[ℝ] F) (D' : E' →L[ℝ] F') (ev : E →L[ℝ] P)
    (ev' : E' →L[ℝ] P) (Q : F →L[ℝ] E) (hQ : D.comp Q = ContinuousLinearMap.id ℝ F)
    (Q' : F' →L[ℝ] E') (hQ' : D'.comp Q' = ContinuousLinearMap.id ℝ F')
    (K : P →L[ℝ] D.ker) (hK : (ev.domRestrict D.ker).comp K = ContinuousLinearMap.id ℝ P) :
    ∃ N : NodalInverseData D D' ev ev', N.discInverse = Q ∧ N.stripInverse = Q' ∧ N.lift = K := by
  obtain ⟨R, hR, hRn⟩ := nodalPair_rightInverse_norm D D' ev ev' Q Q' K hQ hQ' hK
  exact ⟨⟨Q, hQ, Q', hQ', K, hK, R, hR, hRn⟩, rfl, rfl, rfl⟩

/-- The bundle from a surjective Fredholm `D` whose evaluation is onto on its kernel and a right
inverse of `D'`. -/
theorem exists_nodalInverseData [FiniteDimensional ℝ P] (D : E →L[ℝ] F) (D' : E' →L[ℝ] F')
    (ev : E →L[ℝ] P) (ev' : E' →L[ℝ] P) (hFred : D.IsFredholm) (honto : Surjective D)
    (hev : ∀ v : P, ∃ x : E, D x = 0 ∧ ev x = v)
    (Q' : F' →L[ℝ] E') (hQ' : D'.comp Q' = ContinuousLinearMap.id ℝ F') :
    ∃ N : NodalInverseData D D' ev ev', N.stripInverse = Q' := by
  obtain ⟨Q, hQ⟩ := exists_rightInverse_of_surjective_isFredholm D hFred honto
  obtain ⟨K, hK⟩ := exists_kernel_lift D ev hev
  obtain ⟨N, -, hN, -⟩ := exists_nodalInverseData_of D D' ev ev' Q hQ Q' hQ' K hK
  exact ⟨N, hN⟩

end JainFirst.Unconditional.DiscRightInverse
