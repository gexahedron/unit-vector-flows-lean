module

public import JainFirst.Pairwise.OutgoingTraceDeformation
public import JainFirst.Pairwise.NativeCompletedTrace

/-!
# The actual outgoing circle collar retracts onto the incoming trace

The contraction is defined on the native ambient product and fixes both
sphere coordinates. Every restriction on the reduced complex coordinate
is preserved. No inverse of the periodic circle lift is used.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace TauCeti
open scoped unitInterval ContinuousMap

namespace JainFirst.Pairwise.GraphTrace

set_option backward.isDefEq.respectTransparency false

/-- The outgoing contraction on the native ambient product. -/
def nativeOutgoingContraction (R : ℝ) (ν : ℂ) (t : I)
    (x : ℂ × (UnitSphere × UnitSphere)) : ℂ × (UnitSphere × UnitSphere) :=
  (outgoingPlanarContraction R ν t x.1, x.2)

theorem continuous_nativeOutgoingContraction {R : ℝ} (hR : 0 < R) (ν : ℂ) :
    Continuous (fun p : I × (ℂ × (UnitSphere × UnitSphere)) =>
      nativeOutgoingContraction R ν p.1 p.2) :=
  ((continuous_outgoingPlanarContraction hR ν).comp
    (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd

@[simp] theorem nativeOutgoingContraction_zero (R : ℝ) (ν : ℂ)
    (x : ℂ × (UnitSphere × UnitSphere)) : nativeOutgoingContraction R ν 0 x = x := by
  simp [nativeOutgoingContraction]

theorem nativeOutgoingContraction_fixed (R : ℝ) (ν : ℂ) (t : I)
    (x : ℂ × (UnitSphere × UnitSphere)) (hx : 0 ≤ (ν⁻¹ * x.1).re) :
    nativeOutgoingContraction R ν t x = x := by
  rw [nativeOutgoingContraction, outgoingPlanarContraction_fixed R ν t x.1 hx]

@[simp] theorem nativeOutgoingContraction_spheres (R : ℝ) (ν : ℂ) (t : I)
    (x : ℂ × (UnitSphere × UnitSphere)) :
    (nativeOutgoingContraction R ν t x).2 = x.2 := rfl

/-- Since the reduced coordinate is fixed, the contraction preserves the
entire nonpolar complex-height band. -/
def outgoingComplexBandContraction (R : ℝ) (ν : ℂ) (t : I)
    (z : complexLiftDomain) : complexLiftDomain :=
  ⟨outgoingTraceContraction R ν t z, z.property⟩

/-- The planar contraction commutes literally with the actual circle lift. -/
theorem nativeOutgoingContraction_complexCircleLift (R : ℝ) (ν : ℂ) (t : I)
    (z : complexLiftDomain) (c : Circle) :
    nativeOutgoingContraction R ν t (complexCircleLift (z,c)) =
      complexCircleLift (outgoingComplexBandContraction R ν t z,c) := rfl

/-- The actual completed circle trace with any prescribed restriction on
its reduced complex coordinate. This includes a height band or a longitude
cut, and does not assume injectivity of the periodic lift. -/
def completedCircleTraceCut {R : ℝ} (hR : 0 < R) (ν : ℂ) (P : ℂ → Prop) :
    Set (ℂ × (UnitSphere × UnitSphere)) :=
  completedCircleTrace hR ν ''
    {p : completedCircleTraceDomain hR ν × Circle |
      P (completedLocalTrace R ν p.1.val).2}

/-- The outgoing contraction preserves the actual native trace with the
same reduced-coordinate restriction. -/
theorem nativeOutgoingContraction_mem_cut {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) (P : ℂ → Prop) (t : I)
    {x : ℂ × (UnitSphere × UnitSphere)} (hx : x ∈ completedCircleTraceCut hR ν P) :
    nativeOutgoingContraction R ν t x ∈ completedCircleTraceCut hR ν P := by
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨a,ha⟩ := outgoingTraceContraction_mem_completed hR hν t
    (show completedLocalTrace R ν p.1.val ∈ range (completedLocalTrace R ν) from
      ⟨p.1.val,rfl⟩)
  have hs : (completedLocalTrace R ν a).2 = (completedLocalTrace R ν p.1.val).2 :=
    by simpa only [outgoingTraceContraction_snd] using congrArg (fun w : ℂ × ℂ => w.2) ha
  let b : completedCircleTraceDomain hR ν := ⟨a,by
    change |(completedLocalTrace R ν a).2.im| < 2
    rw [hs]
    exact p.1.property⟩
  refine ⟨(b,p.2), ?_, ?_⟩
  · change P (completedLocalTrace R ν a).2
    rw [hs]
    exact hp
  · change complexCircleLift (completedCircleTraceGraph hR ν b,p.2) =
      nativeOutgoingContraction R ν t
        (complexCircleLift (completedCircleTraceGraph hR ν p.1,p.2))
    rw [nativeOutgoingContraction_complexCircleLift]
    apply congrArg complexCircleLift
    refine Prod.ext ?_ rfl
    exact Subtype.ext ha

/-- The incoming part of the actual cut image is read directly from the
retained planar coordinate. -/
def incomingCircleTraceCut {R : ℝ} (hR : 0 < R) (ν : ℂ) (P : ℂ → Prop) :
    Set (ℂ × (UnitSphere × UnitSphere)) :=
  {x | x ∈ completedCircleTraceCut hR ν P ∧ 0 ≤ (ν⁻¹ * x.1).re}

/-- This half of the ambient image is exactly the image of the original
incoming closed-semicircle source, with the same reduced-coordinate cut. -/
theorem incomingCircleTraceCut_eq_image {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) (P : ℂ → Prop) :
    incomingCircleTraceCut hR ν P = completedCircleTrace hR ν ''
      {p : completedCircleTraceDomain hR ν × Circle |
        P (completedLocalTrace R ν p.1.val).2 ∧ 0 ≤ (p.1.val.val.2 : ℂ).re} := by
  ext x
  constructor
  · rintro ⟨⟨p,hp,rfl⟩,hq⟩
    refine ⟨p,⟨hp,?_⟩,rfl⟩
    have hb := congrArg Prod.fst (handleAmbientBase_completedHandle R hν p.1.val)
    change (ν⁻¹ * (completedCircleTrace hR ν p).1).re =
      (stretchedHandleBase R p.1.val).1 at hb
    rw [hb] at hq
    by_contra hn
    have hh := stretchedHandleBase_first_neg hR p.1.val
      ⟨p.1.val.property,lt_of_not_ge hn⟩
    linarith
  · rintro ⟨p,⟨hp,hr⟩,rfl⟩
    refine ⟨⟨p,hp,rfl⟩,?_⟩
    have hb := congrArg Prod.fst (handleAmbientBase_completedHandle R hν p.1.val)
    change (ν⁻¹ * (completedCircleTrace hR ν p).1).re =
      (stretchedHandleBase R p.1.val).1 at hb
    rw [hb]
    exact stretchedHandleBase_first_nonneg hR p.1.val hr

/-- At time one every outgoing point reaches the actual incoming image. -/
theorem nativeOutgoingContraction_one_mem_incoming {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) (P : ℂ → Prop)
    {x : ℂ × (UnitSphere × UnitSphere)} (hx : x ∈ completedCircleTraceCut hR ν P) :
    nativeOutgoingContraction R ν 1 x ∈ incomingCircleTraceCut hR ν P := by
  refine ⟨nativeOutgoingContraction_mem_cut hR hν P 1 hx,?_⟩
  change 0 ≤ (ν⁻¹ * outgoingPlanarContraction R ν 1 x.1).re
  rw [outgoingPlanarContraction_base R hν, outgoingClamp_one]
  exact le_max_right _ _

/-- Literal inclusion of the actual incoming image. -/
def incomingCircleTraceInclusion {R : ℝ} (hR : 0 < R) (ν : ℂ) (P : ℂ → Prop) :
    C(incomingCircleTraceCut hR ν P, completedCircleTraceCut hR ν P) :=
  ⟨fun x => ⟨x.val,x.property.1⟩,continuous_subtype_val.subtype_mk _⟩

/-- The retraction is the explicit ambient contraction at time one. -/
def outgoingCircleTraceRetraction {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) (P : ℂ → Prop) :
    C(completedCircleTraceCut hR ν P, incomingCircleTraceCut hR ν P) :=
  ⟨fun x => ⟨nativeOutgoingContraction R ν 1 x.val,
    nativeOutgoingContraction_one_mem_incoming hR hν P x.property⟩,
    ((continuous_nativeOutgoingContraction hR ν).comp
      (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩

/-- Strong deformation retraction of the complete outgoing collar onto its
actual incoming half; all sphere coordinates remain fixed. -/
def outgoingCircleTraceDeformation {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) (P : ℂ → Prop) :
    (ContinuousMap.id (completedCircleTraceCut hR ν P)).HomotopyRel
      ((incomingCircleTraceInclusion hR ν P).comp (outgoingCircleTraceRetraction hR hν P))
      (Subtype.val ⁻¹' incomingCircleTraceCut hR ν P) where
  toContinuousMap := ⟨fun p => ⟨nativeOutgoingContraction R ν p.1 p.2.val,
    nativeOutgoingContraction_mem_cut hR hν P p.1 p.2.property⟩,
    ((continuous_nativeOutgoingContraction hR ν).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  map_zero_left x := Subtype.ext (nativeOutgoingContraction_zero R ν x.val)
  map_one_left _ := rfl
  prop' t x hx := Subtype.ext (nativeOutgoingContraction_fixed R ν t x.val hx.2)

/-- The actual complete cut image and its incoming half are homotopy
equivalent, with the literal set inclusion as inverse. -/
def outgoingCircleTraceEquiv {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) (P : ℂ → Prop) :
    completedCircleTraceCut hR ν P ≃ₕ incomingCircleTraceCut hR ν P where
  toFun := outgoingCircleTraceRetraction hR hν P
  invFun := incomingCircleTraceInclusion hR ν P
  left_inv := ⟨(outgoingCircleTraceDeformation hR hν P).toHomotopy.symm⟩
  right_inv := by
    have he : (outgoingCircleTraceRetraction hR hν P).comp
        (incomingCircleTraceInclusion hR ν P) =
        ContinuousMap.id (incomingCircleTraceCut hR ν P) := by
      apply ContinuousMap.ext
      intro x
      exact Subtype.ext (nativeOutgoingContraction_fixed R ν 1 x.val x.property.2)
    rw [he]

end JainFirst.Pairwise.GraphTrace
