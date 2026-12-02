module

public import JainFirst.Pairwise.NativeOutgoingTraceRetraction

/-!
# The outgoing retraction extends to the closure of the native image

The formula is continuous on the whole ambient product. Its restriction to
the closure therefore includes all polar limit points without choosing a
polar chart or an inverse for the periodic circle lift.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace TauCeti
open scoped unitInterval ContinuousMap

namespace JainFirst.Pairwise.GraphTrace

/-- The actual closed image obtained from a reduced-coordinate cut. -/
abbrev ClosedCompletedCircleTraceCut {R : ℝ} (hR : 0 < R) (ν : ℂ) (P : ℂ → Prop) :=
  closure (completedCircleTraceCut hR ν P)

/-- The closure of the actual incoming half of the same cut image. -/
abbrev ClosedIncomingCircleTraceCut {R : ℝ} (hR : 0 < R) (ν : ℂ) (P : ℂ → Prop) :=
  closure (incomingCircleTraceCut hR ν P)

theorem nativeOutgoingContraction_mem_closure {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) (P : ℂ → Prop) (t : I) :
    MapsTo (nativeOutgoingContraction R ν t)
      (ClosedCompletedCircleTraceCut hR ν P) (ClosedCompletedCircleTraceCut hR ν P) :=
  (show MapsTo (nativeOutgoingContraction R ν t) (completedCircleTraceCut hR ν P)
    (completedCircleTraceCut hR ν P) from
      fun _ hx => nativeOutgoingContraction_mem_cut hR hν P t hx).closure
        ((continuous_nativeOutgoingContraction hR ν).comp
          (continuous_const.prodMk continuous_id))

theorem nativeOutgoingContraction_one_mem_incoming_closure {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) (P : ℂ → Prop) :
    MapsTo (nativeOutgoingContraction R ν 1)
      (ClosedCompletedCircleTraceCut hR ν P) (ClosedIncomingCircleTraceCut hR ν P) :=
  (show MapsTo (nativeOutgoingContraction R ν 1) (completedCircleTraceCut hR ν P)
    (incomingCircleTraceCut hR ν P) from
      fun _ hx => nativeOutgoingContraction_one_mem_incoming hR hν P hx).closure
        ((continuous_nativeOutgoingContraction hR ν).comp
          (continuous_const.prodMk continuous_id))

theorem closedIncomingCircleTraceCut_nonneg {R : ℝ} (hR : 0 < R)
    (ν : ℂ) (P : ℂ → Prop) {x : ℂ × (UnitSphere × UnitSphere)}
    (hx : x ∈ ClosedIncomingCircleTraceCut hR ν P) : 0 ≤ (ν⁻¹ * x.1).re := by
  have hs : incomingCircleTraceCut hR ν P ⊆
      {x : ℂ × (UnitSphere × UnitSphere) | 0 ≤ (ν⁻¹ * x.1).re} := fun _ hy => hy.2
  exact closure_minimal hs
    (isClosed_le continuous_const (by fun_prop)) hx

/-- Passing to the closure introduces no extra incoming component: the
incoming closure is exactly the nonnegative retained-coordinate part. -/
theorem closedIncomingCircleTraceCut_eq {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) (P : ℂ → Prop) :
    ClosedIncomingCircleTraceCut hR ν P =
      {x | x ∈ ClosedCompletedCircleTraceCut hR ν P ∧ 0 ≤ (ν⁻¹ * x.1).re} := by
  ext x
  constructor
  · intro hx
    exact ⟨closure_mono (show incomingCircleTraceCut hR ν P ⊆ completedCircleTraceCut hR ν P
        from fun _ hy => hy.1) hx,
      closedIncomingCircleTraceCut_nonneg hR ν P hx⟩
  · rintro ⟨hx,hq⟩
    have he := nativeOutgoingContraction_one_mem_incoming_closure hR hν P hx
    rwa [nativeOutgoingContraction_fixed R ν 1 x hq] at he

/-- Literal inclusion of the actual closed incoming image. -/
def closedIncomingCircleTraceInclusion {R : ℝ} (hR : 0 < R) (ν : ℂ) (P : ℂ → Prop) :
    C(ClosedIncomingCircleTraceCut hR ν P, ClosedCompletedCircleTraceCut hR ν P) :=
  ⟨fun x => ⟨x.val,closure_mono (show incomingCircleTraceCut hR ν P ⊆ completedCircleTraceCut hR ν P
        from fun _ hy => hy.1) x.property⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The explicit retraction includes every polar limit point. -/
def closedOutgoingCircleTraceRetraction {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) (P : ℂ → Prop) :
    C(ClosedCompletedCircleTraceCut hR ν P, ClosedIncomingCircleTraceCut hR ν P) :=
  ⟨fun x => ⟨nativeOutgoingContraction R ν 1 x.val,
    nativeOutgoingContraction_one_mem_incoming_closure hR hν P x.property⟩,
    ((continuous_nativeOutgoingContraction hR ν).comp
      (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩

/-- The strong deformation retraction survives closure in the actual native
ambient product. No boundary or corner structure is needed for this step. -/
def closedOutgoingCircleTraceDeformation {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) (P : ℂ → Prop) :
    (ContinuousMap.id (ClosedCompletedCircleTraceCut hR ν P)).HomotopyRel
      ((closedIncomingCircleTraceInclusion hR ν P).comp
        (closedOutgoingCircleTraceRetraction hR hν P))
      (Subtype.val ⁻¹' ClosedIncomingCircleTraceCut hR ν P) where
  toContinuousMap := ⟨fun p => ⟨nativeOutgoingContraction R ν p.1 p.2.val,
    nativeOutgoingContraction_mem_closure hR hν P p.1 p.2.property⟩,
    ((continuous_nativeOutgoingContraction hR ν).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  map_zero_left x := Subtype.ext (nativeOutgoingContraction_zero R ν x.val)
  map_one_left _ := rfl
  prop' t x hx := Subtype.ext (nativeOutgoingContraction_fixed R ν t x.val
    (closedIncomingCircleTraceCut_nonneg hR ν P hx))

/-- The inverse of the closed-image homotopy equivalence is the actual
inclusion of the closed incoming trace. -/
def closedOutgoingCircleTraceEquiv {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) (P : ℂ → Prop) :
    ClosedCompletedCircleTraceCut hR ν P ≃ₕ ClosedIncomingCircleTraceCut hR ν P where
  toFun := closedOutgoingCircleTraceRetraction hR hν P
  invFun := closedIncomingCircleTraceInclusion hR ν P
  left_inv := ⟨(closedOutgoingCircleTraceDeformation hR hν P).toHomotopy.symm⟩
  right_inv := by
    have he : (closedOutgoingCircleTraceRetraction hR hν P).comp
        (closedIncomingCircleTraceInclusion hR ν P) =
        ContinuousMap.id (ClosedIncomingCircleTraceCut hR ν P) := by
      apply ContinuousMap.ext
      intro x
      exact Subtype.ext (nativeOutgoingContraction_fixed R ν 1 x.val
        (closedIncomingCircleTraceCut_nonneg hR ν P x.property))
    rw [he]

end JainFirst.Pairwise.GraphTrace
