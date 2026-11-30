module

public import JainFirst.Native.GluingCorrectionGraph

/-!
# Transporting analytic gluing coordinates to geometric solution spaces

`recoveredModuliHomeomorph` is the topological assembly after analytic gluing.
Its input is the homeomorphism onto all small slice zeros constructed in
`GluingCorrectionGraph`. A continuous representation of those coordinates and
a continuous recovered parameter identify the target with a specified subset
of a geometric solution space. Recovery must cover every point of that subset;
the recovered parameter must agree with the parameter of every represented zero.
The subset is not defined as the image of the constructed correction.

For a polygon application the target must carry the actual Gromov topology and
the subset must be a Gromov neighbourhood of the broken pair. This module neither
constructs that topology nor proves the recovery, gauge, or representation facts.
Those are precisely the already budgeted U2 inverse-gluing obligations, also
explicit in `StripGluing.bijOn_of_slice_coordinates`. They remain open.

This theorem is independent of graph, Morse, and pearl data. It applies to the
compact monotone setting and boundary/end restrictions in `GluingNodalMatching`.
-/

public noncomputable section

open Function Metric Set

namespace JainFirst.Native.Gluing

variable {E F P Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P] [TopologicalSpace Z]

/-- A slice zero chart gives a homeomorphism onto a prescribed geometric
neighbourhood once representation, recovery, and gauge compatibility are proved.
The inverse is the specified recovered parameter, including on all target points. -/
@[expose] def recoveredModuliHomeomorph
    (f : P → E → F) (Q : P → F →L[ℝ] E) (A : Set P) (U : Set Z) (r : ℝ)
    (e : A ≃ₜ SliceZeros f Q A r) (he : ∀ p : A, (e p).val.1 = p.val)
    (repr : P × E → Z) (read : Z → P)
    (hrepr : ContinuousOn repr (A ×ˢ closedBall (0 : E) r))
    (hread : ContinuousOn read U)
    (hinto : ∀ p ∈ A, ∀ x ∈ closedBall (0 : E) r,
      x ∈ (Q p).range → f p x = 0 → repr (p, x) ∈ U)
    (hgauge : ∀ p ∈ A, ∀ x ∈ closedBall (0 : E) r,
      x ∈ (Q p).range → f p x = 0 → read (repr (p, x)) = p)
    (hrecover : ∀ z ∈ U, read z ∈ A ∧ ∃ x ∈ closedBall (0 : E) r,
      x ∈ (Q (read z)).range ∧ f (read z) x = 0 ∧ repr (read z, x) = z) :
    A ≃ₜ U where
  toFun p := ⟨repr (e p).val, hinto _ (e p).property.1 _ (e p).property.2.1
    (e p).property.2.2.1 (e p).property.2.2.2⟩
  invFun z := ⟨read z.val, (hrecover z.val z.property).1⟩
  left_inv p := by
    apply Subtype.ext
    exact (hgauge _ (e p).property.1 _ (e p).property.2.1
      (e p).property.2.2.1 (e p).property.2.2.2).trans (he p)
  right_inv z := by
    obtain ⟨ha, x, hx, hxs, hfx, hxz⟩ := hrecover z.val z.property
    let y : SliceZeros f Q A r := ⟨(read z.val, x), ha, hx, hxs, hfx⟩
    have hp : e.symm y = ⟨read z.val, ha⟩ := by
      apply Subtype.ext
      have h := he (e.symm y)
      rw [e.apply_symm_apply] at h
      exact h.symm
    apply Subtype.ext
    change repr (e ⟨read z.val, (hrecover z.val z.property).1⟩).val = z.val
    have hproof : (⟨read z.val, (hrecover z.val z.property).1⟩ : A) =
        ⟨read z.val, ha⟩ := rfl
    rw [hproof, ← hp, e.apply_symm_apply]
    exact hxz
  continuous_toFun := (hrepr.comp_continuous
    (continuous_subtype_val.comp e.continuous)
    (fun p ↦ ⟨(e p).property.1, (e p).property.2.1⟩)).subtype_mk _
  continuous_invFun := hread.domRestrict.subtype_mk _

/-- The assembled chart represents the already constructed analytic zero. -/
@[simp] theorem recoveredModuliHomeomorph_apply
    (f : P → E → F) (Q : P → F →L[ℝ] E) (A : Set P) (U : Set Z) (r : ℝ)
    (e : A ≃ₜ SliceZeros f Q A r) (he : ∀ p : A, (e p).val.1 = p.val)
    (repr : P × E → Z) (read : Z → P)
    (hrepr : ContinuousOn repr (A ×ˢ closedBall (0 : E) r))
    (hread : ContinuousOn read U)
    (hinto : ∀ p ∈ A, ∀ x ∈ closedBall (0 : E) r,
      x ∈ (Q p).range → f p x = 0 → repr (p, x) ∈ U)
    (hgauge : ∀ p ∈ A, ∀ x ∈ closedBall (0 : E) r,
      x ∈ (Q p).range → f p x = 0 → read (repr (p, x)) = p)
    (hrecover : ∀ z ∈ U, read z ∈ A ∧ ∃ x ∈ closedBall (0 : E) r,
      x ∈ (Q (read z)).range ∧ f (read z) x = 0 ∧ repr (read z, x) = z)
    (p : A) :
    (recoveredModuliHomeomorph f Q A U r e he repr read hrepr hread hinto hgauge
      hrecover p).val = repr (e p).val := rfl

end JainFirst.Native.Gluing
