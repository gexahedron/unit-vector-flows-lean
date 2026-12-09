module

public import JainFirst.Pairwise.IncomingTraceDeformation
public import JainFirst.Pairwise.NativeOutgoingTraceClosure

/-!
# Truncating the actual complete native trace at a finite incoming section

The contraction fixes both sphere coordinates and restricts to every
reduced-coordinate cut. Continuity on the ambient product extends it to
all limit points, including the polar strata.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace TauCeti
open scoped unitInterval ContinuousMap

namespace JainFirst.Pairwise.GraphTrace

set_option backward.isDefEq.respectTransparency false

/-- Both incoming tails are shortened by the same native ambient map. -/
def nativeIncomingContraction (Q : ℝ) (ν : ℂ) (t : I)
    (x : ℂ × (UnitSphere × UnitSphere)) : ℂ × (UnitSphere × UnitSphere) :=
  (incomingPlanarContraction Q ν t x.1,x.2)

theorem continuous_nativeIncomingContraction (Q : ℝ) (ν : ℂ) :
    Continuous (fun p : I × (ℂ × (UnitSphere × UnitSphere)) =>
      nativeIncomingContraction Q ν p.1 p.2) :=
  ((continuous_incomingPlanarContraction Q ν).comp
    (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd

@[simp] theorem nativeIncomingContraction_zero (Q : ℝ) (ν : ℂ)
    (x : ℂ × (UnitSphere × UnitSphere)) : nativeIncomingContraction Q ν 0 x = x := by
  simp [nativeIncomingContraction]

theorem nativeIncomingContraction_fixed (Q : ℝ) (ν : ℂ) (t : I)
    (x : ℂ × (UnitSphere × UnitSphere)) (hx : (ν⁻¹ * x.1).re ≤ Q) :
    nativeIncomingContraction Q ν t x = x := by
  rw [nativeIncomingContraction, incomingPlanarContraction_fixed Q ν t x.1 hx]

@[simp] theorem nativeIncomingContraction_spheres (Q : ℝ) (ν : ℂ) (t : I)
    (x : ℂ × (UnitSphere × UnitSphere)) :
    (nativeIncomingContraction Q ν t x).2 = x.2 := rfl

/-- The nonpolar band is preserved because the reduced coordinate is fixed. -/
def incomingComplexBandContraction (Q : ℝ) (ν : ℂ) (t : I)
    (z : complexLiftDomain) : complexLiftDomain :=
  ⟨incomingTraceContraction Q ν t z,z.property⟩

theorem nativeIncomingContraction_complexCircleLift (Q : ℝ) (ν : ℂ) (t : I)
    (z : complexLiftDomain) (c : Circle) :
    nativeIncomingContraction Q ν t (complexCircleLift (z,c)) =
      complexCircleLift (incomingComplexBandContraction Q ν t z,c) := rfl

/-- The actual completed circle image is invariant under incoming shortening. -/
theorem nativeIncomingContraction_mem_cut {R : ℝ} (hR : 0 < R)
    (Q : ℝ) (hQ : 5 * R < Q) {ν : ℂ} (hdiag : ν.re = -ν.im) (hν : ν ≠ 0)
    (P : ℂ → Prop) (t : I) {x : ℂ × (UnitSphere × UnitSphere)}
    (hx : x ∈ completedCircleTraceCut hR ν P) :
    nativeIncomingContraction Q ν t x ∈ completedCircleTraceCut hR ν P := by
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨a,ha⟩ := incomingTraceContraction_mem_completed hR Q hQ hdiag hν t
    (show completedLocalTrace R ν p.1.val ∈ range (completedLocalTrace R ν) from
      ⟨p.1.val,rfl⟩)
  have hs : (completedLocalTrace R ν a).2 = (completedLocalTrace R ν p.1.val).2 := by
    simpa only [incomingTraceContraction_snd] using congrArg (fun w : ℂ × ℂ => w.2) ha
  let b : completedCircleTraceDomain hR ν := ⟨a,by
    change |(completedLocalTrace R ν a).2.im| < 2
    rw [hs]
    exact p.1.property⟩
  refine ⟨(b,p.2), ?_, ?_⟩
  · change P (completedLocalTrace R ν a).2
    rw [hs]
    exact hp
  · change complexCircleLift (completedCircleTraceGraph hR ν b,p.2) =
      nativeIncomingContraction Q ν t
        (complexCircleLift (completedCircleTraceGraph hR ν p.1,p.2))
    rw [nativeIncomingContraction_complexCircleLift]
    apply congrArg complexCircleLift
    refine Prod.ext ?_ rfl
    exact Subtype.ext ha

/-- Incoming shortening preserves the incoming half. -/
theorem nativeIncomingContraction_mem_incoming {R : ℝ} (hR : 0 < R)
    (Q : ℝ) (hQ : 5 * R < Q) {ν : ℂ} (hdiag : ν.re = -ν.im) (hν : ν ≠ 0)
    (P : ℂ → Prop) (t : I) {x : ℂ × (UnitSphere × UnitSphere)}
    (hx : x ∈ incomingCircleTraceCut hR ν P) :
    nativeIncomingContraction Q ν t x ∈ incomingCircleTraceCut hR ν P := by
  refine ⟨nativeIncomingContraction_mem_cut hR Q hQ hdiag hν P t hx.1,?_⟩
  change 0 ≤ (ν⁻¹ * incomingPlanarContraction Q ν t x.1).re
  rw [incomingPlanarContraction_base Q hν]
  exact incomingClamp_nonneg (by linarith) t hx.2

/-- The actual native trace truncated between retained coordinates zero and Q. -/
def truncatedCircleTraceCut {R : ℝ} (hR : 0 < R) (ν : ℂ) (P : ℂ → Prop) (Q : ℝ) :
    Set (ℂ × (UnitSphere × UnitSphere)) :=
  {x | x ∈ incomingCircleTraceCut hR ν P ∧ (ν⁻¹ * x.1).re ≤ Q}

theorem nativeIncomingContraction_one_mem_truncated {R : ℝ} (hR : 0 < R)
    (Q : ℝ) (hQ : 5 * R < Q) {ν : ℂ} (hdiag : ν.re = -ν.im) (hν : ν ≠ 0)
    (P : ℂ → Prop) {x : ℂ × (UnitSphere × UnitSphere)}
    (hx : x ∈ incomingCircleTraceCut hR ν P) :
    nativeIncomingContraction Q ν 1 x ∈ truncatedCircleTraceCut hR ν P Q := by
  refine ⟨nativeIncomingContraction_mem_incoming hR Q hQ hdiag hν P 1 hx,?_⟩
  change (ν⁻¹ * incomingPlanarContraction Q ν 1 x.1).re ≤ Q
  rw [incomingPlanarContraction_base Q hν, incomingClamp_one]
  exact min_le_right _ _

/-- Closing the actual truncated image includes its polar limit points. -/
abbrev ClosedTruncatedCircleTraceCut {R : ℝ} (hR : 0 < R) (ν : ℂ) (P : ℂ → Prop)
    (Q : ℝ) := closure (truncatedCircleTraceCut hR ν P Q)

theorem nativeIncomingContraction_mem_closure {R : ℝ} (hR : 0 < R)
    (Q : ℝ) (hQ : 5 * R < Q) {ν : ℂ} (hdiag : ν.re = -ν.im) (hν : ν ≠ 0)
    (P : ℂ → Prop) (t : I) :
    MapsTo (nativeIncomingContraction Q ν t)
      (ClosedIncomingCircleTraceCut hR ν P) (ClosedIncomingCircleTraceCut hR ν P) :=
  (show MapsTo (nativeIncomingContraction Q ν t) (incomingCircleTraceCut hR ν P)
    (incomingCircleTraceCut hR ν P) from
      fun _ hx => nativeIncomingContraction_mem_incoming hR Q hQ hdiag hν P t hx).closure
        ((continuous_nativeIncomingContraction Q ν).comp
          (continuous_const.prodMk continuous_id))

theorem nativeIncomingContraction_one_mem_truncated_closure {R : ℝ} (hR : 0 < R)
    (Q : ℝ) (hQ : 5 * R < Q) {ν : ℂ} (hdiag : ν.re = -ν.im) (hν : ν ≠ 0)
    (P : ℂ → Prop) :
    MapsTo (nativeIncomingContraction Q ν 1)
      (ClosedIncomingCircleTraceCut hR ν P) (ClosedTruncatedCircleTraceCut hR ν P Q) :=
  (show MapsTo (nativeIncomingContraction Q ν 1) (incomingCircleTraceCut hR ν P)
    (truncatedCircleTraceCut hR ν P Q) from
      fun _ hx => nativeIncomingContraction_one_mem_truncated hR Q hQ hdiag hν P hx).closure
        ((continuous_nativeIncomingContraction Q ν).comp
          (continuous_const.prodMk continuous_id))

theorem closedTruncatedCircleTraceCut_le {R : ℝ} (hR : 0 < R) (ν : ℂ)
    (P : ℂ → Prop) (Q : ℝ) {x : ℂ × (UnitSphere × UnitSphere)}
    (hx : x ∈ ClosedTruncatedCircleTraceCut hR ν P Q) : (ν⁻¹ * x.1).re ≤ Q := by
  have hs : truncatedCircleTraceCut hR ν P Q ⊆
      {x : ℂ × (UnitSphere × UnitSphere) | (ν⁻¹ * x.1).re ≤ Q} := fun _ hy => hy.2
  exact closure_minimal hs (isClosed_le (by fun_prop) continuous_const) hx

/-- The closed truncated image is precisely the part with 0 ≤ q ≤ Q. -/
theorem closedTruncatedCircleTraceCut_eq {R : ℝ} (hR : 0 < R)
    (Q : ℝ) (hQ : 5 * R < Q) {ν : ℂ} (hdiag : ν.re = -ν.im) (hν : ν ≠ 0)
    (P : ℂ → Prop) :
    ClosedTruncatedCircleTraceCut hR ν P Q =
      {x | x ∈ ClosedCompletedCircleTraceCut hR ν P ∧
        0 ≤ (ν⁻¹ * x.1).re ∧ (ν⁻¹ * x.1).re ≤ Q} := by
  have hs : truncatedCircleTraceCut hR ν P Q ⊆ incomingCircleTraceCut hR ν P :=
    fun _ hy => hy.1
  ext x
  constructor
  · intro hx
    have hi := closure_mono hs hx
    change x ∈ ClosedIncomingCircleTraceCut hR ν P at hi
    rw [closedIncomingCircleTraceCut_eq hR hν P] at hi
    exact ⟨hi.1,hi.2,closedTruncatedCircleTraceCut_le hR ν P Q hx⟩
  · rintro ⟨hx,h0,hq⟩
    have hi : x ∈ ClosedIncomingCircleTraceCut hR ν P := by
      rw [closedIncomingCircleTraceCut_eq hR hν P]
      exact ⟨hx,h0⟩
    have he := nativeIncomingContraction_one_mem_truncated_closure hR Q hQ hdiag hν P hi
    rwa [nativeIncomingContraction_fixed Q ν 1 x hq] at he

/-- Literal inclusion of the actual closed truncated trace. -/
def closedTruncatedCircleTraceInclusion {R : ℝ} (hR : 0 < R) (ν : ℂ)
    (P : ℂ → Prop) (Q : ℝ) :
    C(ClosedTruncatedCircleTraceCut hR ν P Q, ClosedIncomingCircleTraceCut hR ν P) :=
  ⟨fun x => ⟨x.val,closure_mono (show truncatedCircleTraceCut hR ν P Q ⊆
    incomingCircleTraceCut hR ν P from fun _ hy => hy.1) x.property⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The incoming retraction is the explicit ambient contraction at time one. -/
def closedIncomingCircleTraceRetraction {R : ℝ} (hR : 0 < R)
    (Q : ℝ) (hQ : 5 * R < Q) {ν : ℂ} (hdiag : ν.re = -ν.im) (hν : ν ≠ 0)
    (P : ℂ → Prop) :
    C(ClosedIncomingCircleTraceCut hR ν P, ClosedTruncatedCircleTraceCut hR ν P Q) :=
  ⟨fun x => ⟨nativeIncomingContraction Q ν 1 x.val,
    nativeIncomingContraction_one_mem_truncated_closure hR Q hQ hdiag hν P x.property⟩,
    ((continuous_nativeIncomingContraction Q ν).comp
      (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩

/-- Both complete incoming tails retract onto their finite sections, including
all limit points and relative to the whole truncated image. -/
def closedIncomingCircleTraceDeformation {R : ℝ} (hR : 0 < R)
    (Q : ℝ) (hQ : 5 * R < Q) {ν : ℂ} (hdiag : ν.re = -ν.im) (hν : ν ≠ 0)
    (P : ℂ → Prop) :
    (ContinuousMap.id (ClosedIncomingCircleTraceCut hR ν P)).HomotopyRel
      ((closedTruncatedCircleTraceInclusion hR ν P Q).comp
        (closedIncomingCircleTraceRetraction hR Q hQ hdiag hν P))
      (Subtype.val ⁻¹' ClosedTruncatedCircleTraceCut hR ν P Q) where
  toContinuousMap := ⟨fun p => ⟨nativeIncomingContraction Q ν p.1 p.2.val,
    nativeIncomingContraction_mem_closure hR Q hQ hdiag hν P p.1 p.2.property⟩,
    ((continuous_nativeIncomingContraction Q ν).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  map_zero_left x := Subtype.ext (nativeIncomingContraction_zero Q ν x.val)
  map_one_left _ := rfl
  prop' t x hx := Subtype.ext (nativeIncomingContraction_fixed Q ν t x.val
    (closedTruncatedCircleTraceCut_le hR ν P Q hx))

/-- The backward map is the literal inclusion of the truncated image. -/
def closedIncomingCircleTraceEquiv {R : ℝ} (hR : 0 < R)
    (Q : ℝ) (hQ : 5 * R < Q) {ν : ℂ} (hdiag : ν.re = -ν.im) (hν : ν ≠ 0)
    (P : ℂ → Prop) :
    ClosedIncomingCircleTraceCut hR ν P ≃ₕ ClosedTruncatedCircleTraceCut hR ν P Q where
  toFun := closedIncomingCircleTraceRetraction hR Q hQ hdiag hν P
  invFun := closedTruncatedCircleTraceInclusion hR ν P Q
  left_inv := ⟨(closedIncomingCircleTraceDeformation hR Q hQ hdiag hν P).toHomotopy.symm⟩
  right_inv := by
    have he : (closedIncomingCircleTraceRetraction hR Q hQ hdiag hν P).comp
        (closedTruncatedCircleTraceInclusion hR ν P Q) =
        ContinuousMap.id (ClosedTruncatedCircleTraceCut hR ν P Q) := by
      apply ContinuousMap.ext
      intro x
      exact Subtype.ext (nativeIncomingContraction_fixed Q ν 1 x.val
        (closedTruncatedCircleTraceCut_le hR ν P Q x.property))
    rw [he]

/-- Removing the complete outgoing collar and shortening both incoming tails
compares the actual closed image with its finite retained-coordinate part. -/
def closedTrimmedCircleTraceEquiv {R : ℝ} (hR : 0 < R)
    (Q : ℝ) (hQ : 5 * R < Q) {ν : ℂ} (hdiag : ν.re = -ν.im) (hν : ν ≠ 0)
    (P : ℂ → Prop) :
    ClosedCompletedCircleTraceCut hR ν P ≃ₕ ClosedTruncatedCircleTraceCut hR ν P Q :=
  (closedOutgoingCircleTraceEquiv hR hν P).trans
    (closedIncomingCircleTraceEquiv hR Q hQ hdiag hν P)

/-- The inverse of the two-stage equivalence is the actual ambient inclusion. -/
theorem closedTrimmedCircleTraceEquiv_invFun_val {R : ℝ} (hR : 0 < R)
    (Q : ℝ) (hQ : 5 * R < Q) {ν : ℂ} (hdiag : ν.re = -ν.im) (hν : ν ≠ 0)
    (P : ℂ → Prop) (x : ClosedTruncatedCircleTraceCut hR ν P Q) :
    ((closedTrimmedCircleTraceEquiv hR Q hQ hdiag hν P).invFun x).val = x.val := rfl

end JainFirst.Pairwise.GraphTrace
