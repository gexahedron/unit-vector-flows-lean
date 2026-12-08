module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceJointPositiveScaleCoordinate
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc

/-! Bounded-function continuity for actual strip coefficients with a
fixed longitudinal exterior. The readback uses the original two
transverse edges and all of the actual coefficients in the strip. -/

@[expose] public noncomputable section

open Function Set
open scoped BoundedContinuousFunction

namespace JainFirst.Unconditional.DiscNonlinear

open Floer

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000

local notation "Point" => (ℝ × ℝ)

/-- A compact parameter family of jointly continuous strip functions
with a fixed longitudinal exterior is continuous in the full sup norm.
Its actual whole-strip range is contained in one compact subset of the
given fixed domain. The ambient extension only clamps outside the
genuine strip; within the strip the readback is exact. -/
theorem exists_continuous_stripBCF_of_fixed_exterior
    {α B : Type*} [TopologicalSpace α] [CompactSpace α] [MetricSpace B]
    (node : ℝ) (f : α × Point → B) (exterior : ℝ → B) (U : Set B)
    (hCont : ContinuousOn f ((univ : Set α) ×ˢ Floer.closedStrip))
    (hExt : ∀ (a : α) (z : Point), z ∈ Floer.closedStrip →
      (1:ℝ)/4 < |z.1-node| → f (a,z) = exterior z.2)
    (hRange : MapsTo f ((univ : Set α) ×ˢ Floer.closedStrip) U) :
    ∃ (K : Set B) (Y : α → Point →ᵇ B),
      IsCompact K ∧ K ⊆ U ∧ Continuous Y ∧
      (∀ a z, Y a z ∈ K) ∧
      ∀ a z, z ∈ Floer.closedStrip → Y a z = f (a,z) := by
  let L := node-1/2
  let R := node+1/2
  have hLR : L ≤ R := by dsimp only [L,R]; linarith
  have hL (s : ℝ) (hs : s ≤ L) : (1:ℝ)/4 < |s-node| := by
    dsimp only [L] at hs
    rw [abs_of_nonpos (by linarith : s-node ≤ 0)]
    linarith
  have hR (s : ℝ) (hs : R ≤ s) : (1:ℝ)/4 < |s-node| := by
    dsimp only [R] at hs
    rw [abs_of_nonneg (by linarith : 0 ≤ s-node)]
    linarith
  let S : Set Point := Icc L R ×ˢ Icc (0:ℝ) 1
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  let clip (z : Point) : Point :=
    ((projIcc L R hLR z.1 : Icc L R).val,(projIcc 0 1 zero_le_one z.2 : Icc (0:ℝ) 1).val)
  have hClip : Continuous clip :=
    ((continuous_subtype_val.comp continuous_projIcc).comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd)
  have hClipS (z : Point) : clip z ∈ S :=
    ⟨(projIcc L R hLR z.1).property,(projIcc 0 1 zero_le_one z.2).property⟩
  let clipC : C(Point,S) := ⟨fun z ↦ ⟨clip z,hClipS z⟩,hClip.subtype_mk _⟩
  let i (p : α × S) : α × Point := (p.1,p.2.val)
  have hi : Continuous i :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hiM (p : α × S) : i p ∈ (univ : Set α) ×ˢ Floer.closedStrip :=
    ⟨mem_univ _,p.2.property.2⟩
  have hF : Continuous (fun p : α × S ↦ f (i p)) := hCont.comp_continuous hi hiM
  let C : C(α × S,B) := ⟨_,hF⟩
  let e := ContinuousMap.isometryEquivBoundedOfCompact S B
  let Y : α → Point →ᵇ B := fun a ↦ (e (C.curry a)).compContinuous clipC
  have hY : Continuous Y := (BoundedContinuousFunction.continuous_compContinuous clipC).comp
    (e.isometry.continuous.comp C.curry.continuous)
  refine ⟨range (fun p : α × S ↦ f (i p)),Y,isCompact_range hF,?_,hY,?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact hRange (hiM p)
  · intro a z
    exact ⟨(a,clipC z),rfl⟩
  · intro a z hz
    change f (a,clip z) = f (a,z)
    have ht : (projIcc 0 1 zero_le_one z.2 : Icc (0:ℝ) 1).val = z.2 :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
    dsimp only [clip]
    rw [ht]
    by_cases hleft : z.1 < L
    · rw [projIcc_of_le_left hLR hleft.le]
      exact (hExt a (L,z.2) hz (hL L le_rfl)).trans (hExt a z hz (hL z.1 hleft.le)).symm
    · by_cases hright : R < z.1
      · rw [projIcc_of_right_le hLR hright.le]
        exact (hExt a (R,z.2) hz (hR R le_rfl)).trans (hExt a z hz (hR z.1 hright.le)).symm
      · rw [projIcc_of_mem hLR ⟨le_of_not_gt hleft,le_of_not_gt hright⟩]

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_continuous_stripBCF_of_fixed_exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_continuous_stripBCF_of_fixed_exterior

end JainFirst.Unconditional.DiscNonlinear
