module

public import JainFirst.Pairwise.DoubleMappingCylinderCover

@[expose] public section

/-! # The constructed sphere-side equivalence and connected handle overlap -/

namespace JainFirst.Pairwise.DoubleMappingCylinder
noncomputable section
open Set Topology
open scoped unitInterval ContinuousMap

universe u v w
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  {A : Type w} [TopologicalSpace A] {f : C(A, X)} {g : C(A, Y)}

def rightToEnd (f : C(A, X)) (g : C(A, Y)) : C(rightOpen f g, range (right f g)) :=
  ⟨fun q => ⟨rightRetraction f g q, rightRetraction_mem q⟩, by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (rightRetraction f g).continuous⟩

def rightEndInclusion (f : C(A, X)) (g : C(A, Y)) : C(range (right f g), rightOpen f g) :=
  ⟨fun q => ⟨q, right_end_subset q.property⟩, Continuous.subtype_mk continuous_subtype_val _⟩

/-- The actual right open piece is homotopy equivalent to its complete end. -/
def rightRangeEquiv (f : C(A, X)) (g : C(A, Y)) :
    rightOpen f g ≃ₕ range (right f g) where
  toFun := rightToEnd f g
  invFun := rightEndInclusion f g
  left_inv := ⟨(rightDeformation f g).toHomotopy.symm⟩
  right_inv := by
    have he : (rightToEnd f g).comp (rightEndInclusion f g) =
        ContinuousMap.id (range (right f g)) := by
      apply ContinuousMap.ext
      intro q
      apply Subtype.ext
      change (rightRetraction f g (rightEndInclusion f g q) : DoubleMappingCylinder f g) =
        (q : DoubleMappingCylinder f g)
      exact congrArg (fun z : rightOpen f g => (z : DoubleMappingCylinder f g))
        ((rightDeformation f g).fst_eq_snd (x := rightEndInclusion f g q) q.property).symm
    rw [he]

/-- This equivalence has the original end space as target; it is constructed,
not supplied as part of a surgery certificate. -/
def rightEquiv (f : C(A, X)) (g : C(A, Y)) : rightOpen f g ≃ₕ Y :=
  (rightRangeEquiv f g).trans (rightHomeomorph f g).symm.toHomotopyEquiv

/-- A real coordinate for the actual overlap of the two open pieces. -/
abbrev Middle := Ioo ((1 : ℝ) / 3) ((2 : ℝ) / 3)

local instance : PathConnectedSpace Middle :=
  isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Ioo ((1 : ℝ) / 3) ((2 : ℝ) / 3)).isPathConnected
      ⟨1 / 2, by norm_num⟩)

def middleCoordinate (r : Middle) : I :=
  ⟨r, ⟨by linarith [r.property.1], by linarith [r.property.2]⟩⟩

/-- The actual middle cylinder maps onto the overlap. -/
def overlapMap (f : C(A, X)) (g : C(A, Y)) :
    C(Middle × A, ↥(leftOpen f g ∩ rightOpen f g)) :=
  ⟨fun p => ⟨handle f g (middleCoordinate p.1,p.2), p.1.property.2, p.1.property.1⟩, by
    apply Continuous.subtype_mk
    apply (handle f g).continuous.comp
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact continuous_subtype_val.comp continuous_fst
    · exact continuous_snd⟩

theorem overlapMap_surjective : Function.Surjective (overlapMap f g) := by
  have h : ∀ z : DoubleMappingCylinder f g, z ∈ leftOpen f g ∩ rightOpen f g →
      ∃ p : Middle × A, (overlapMap f g p : DoubleMappingCylinder f g) = z := by
    intro z
    induction z using ind with
    | hl x => intro hz; norm_num [leftOpen, rightOpen] at hz
    | hr y => intro hz; norm_num [leftOpen, rightOpen] at hz
    | hh p =>
      rcases p with ⟨s,a⟩
      intro hs
      refine ⟨(⟨s,hs.2,hs.1⟩,a), ?_⟩
      rfl
  intro q
  obtain ⟨p,hp⟩ := h q q.property
  exact ⟨p,Subtype.ext hp⟩

/-- Connectivity of the overlap follows from the actual cylinder parametrization. -/
theorem isPathConnected_overlap [PathConnectedSpace A] :
    IsPathConnected (leftOpen f g ∩ rightOpen f g) := by
  let : PathConnectedSpace ↥(leftOpen f g ∩ rightOpen f g) :=
    overlapMap_surjective.pathConnectedSpace (overlapMap f g).continuous
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

end
end JainFirst.Pairwise.DoubleMappingCylinder
