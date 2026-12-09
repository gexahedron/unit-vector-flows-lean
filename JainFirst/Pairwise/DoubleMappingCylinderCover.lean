module

public import JainFirst.Pairwise.DoubleMappingCylinderSlide
public import JainFirst.Pairwise.DoubleMappingCylinderEnds
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

/-!
# Constructed open handle cover and relative deformations

Every open set, retraction, and homotopy is defined on the actual quotient.
None of the cover or deformation conclusions is an input field.
-/

namespace JainFirst.Pairwise.DoubleMappingCylinder
noncomputable section
open Set Topology
open scoped unitInterval ContinuousMap

universe u v w
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  {A : Type w} [TopologicalSpace A] {f : C(A, X)} {g : C(A, Y)}

def leftOpen (f : C(A, X)) (g : C(A, Y)) : Set (DoubleMappingCylinder f g) :=
  {q | (height f g q : ℝ) < (2 : ℝ) / 3}

def rightOpen (f : C(A, X)) (g : C(A, Y)) : Set (DoubleMappingCylinder f g) :=
  {q | (1 : ℝ) / 3 < (height f g q : ℝ)}

theorem isOpen_leftOpen : IsOpen (leftOpen f g) :=
  isOpen_Iio.preimage (continuous_subtype_val.comp (height f g).continuous)

theorem isOpen_rightOpen : IsOpen (rightOpen f g) :=
  isOpen_lt continuous_const (continuous_subtype_val.comp (height f g).continuous)

theorem open_cover (q : DoubleMappingCylinder f g) : q ∈ leftOpen f g ∨ q ∈ rightOpen f g := by
  by_cases h : (height f g q : ℝ) < (2 : ℝ) / 3
  · exact Or.inl h
  · right
    change (1 : ℝ) / 3 < (height f g q : ℝ)
    linarith

theorem left_end_subset : range (left f g) ⊆ leftOpen f g := by
  rintro _ ⟨x,rfl⟩
  change (height f g (left f g x) : ℝ) < (2 : ℝ) / 3
  simp

theorem right_end_subset : range (right f g) ⊆ rightOpen f g := by
  rintro _ ⟨y,rfl⟩
  change (1 : ℝ) / 3 < (height f g (right f g y) : ℝ)
  norm_num

/-- The actual left-side deformation on its actual open domain. -/
def leftDeformationMap (f : C(A, X)) (g : C(A, Y)) :
    C(I × leftOpen f g, leftOpen f g) :=
  ⟨fun p => ⟨slide f g leftTime leftTime_zero_end leftTime_one_end (p.1, p.2), by
      change (height f g (slide f g leftTime leftTime_zero_end leftTime_one_end (p.1, p.2)) : ℝ) < _
      rw [height_slide]
      exact lt_of_le_of_lt (leftTime_le p.1 (height f g p.2)) p.2.property⟩, by
    apply Continuous.subtype_mk
    exact (slide f g leftTime leftTime_zero_end leftTime_one_end).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩

/-- The actual right-side deformation on its actual open domain. -/
def rightDeformationMap (f : C(A, X)) (g : C(A, Y)) :
    C(I × rightOpen f g, rightOpen f g) :=
  ⟨fun p => ⟨slide f g rightTime rightTime_zero_end rightTime_one_end (p.1, p.2), by
      change (1 : ℝ) / 3 < (height f g (slide f g rightTime rightTime_zero_end rightTime_one_end (p.1, p.2)) : ℝ)
      rw [height_slide]
      exact lt_of_lt_of_le p.2.property (le_rightTime p.1 (height f g p.2))⟩, by
    apply Continuous.subtype_mk
    exact (slide f g rightTime rightTime_zero_end rightTime_one_end).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩

def leftRetraction (f : C(A, X)) (g : C(A, Y)) : C(leftOpen f g, leftOpen f g) :=
  ⟨fun q => leftDeformationMap f g (1,q), by fun_prop⟩

def rightRetraction (f : C(A, X)) (g : C(A, Y)) : C(rightOpen f g, rightOpen f g) :=
  ⟨fun q => rightDeformationMap f g (1,q), by fun_prop⟩

theorem leftRetraction_mem (q : leftOpen f g) :
    (leftRetraction f g q : DoubleMappingCylinder f g) ∈ range (left f g) := by
  apply (height_eq_zero_iff _).mp
  change height f g (slide f g leftTime leftTime_zero_end leftTime_one_end (1,q)) = 0
  rw [height_slide, leftTime_finish, leftTarget_eq_zero q.property]

theorem rightRetraction_mem (q : rightOpen f g) :
    (rightRetraction f g q : DoubleMappingCylinder f g) ∈ range (right f g) := by
  apply (height_eq_one_iff _).mp
  change height f g (slide f g rightTime rightTime_zero_end rightTime_one_end (1,q)) = 1
  rw [height_slide, rightTime_finish, rightTarget_eq_one q.property]

/-- The left deformation fixes the whole left end at every time. -/
def leftDeformation (f : C(A, X)) (g : C(A, Y)) :
    (ContinuousMap.id (leftOpen f g)).HomotopyRel (leftRetraction f g)
      (Subtype.val ⁻¹' range (left f g)) where
  toContinuousMap := leftDeformationMap f g
  map_zero_left q := Subtype.ext
    (slide_start (f := f) (g := g) leftTime leftTime_zero_end leftTime_one_end leftTime_start
      (q : DoubleMappingCylinder f g))
  map_one_left _ := rfl
  prop' t q hq := by
    apply Subtype.ext
    change slide f g leftTime leftTime_zero_end leftTime_one_end (t,q) = q
    obtain ⟨x,hx⟩ := hq
    rw [← hx, slide_left]

/-- The right deformation fixes the whole right end, including its caps. -/
def rightDeformation (f : C(A, X)) (g : C(A, Y)) :
    (ContinuousMap.id (rightOpen f g)).HomotopyRel (rightRetraction f g)
      (Subtype.val ⁻¹' range (right f g)) where
  toContinuousMap := rightDeformationMap f g
  map_zero_left q := Subtype.ext
    (slide_start (f := f) (g := g) rightTime rightTime_zero_end rightTime_one_end rightTime_start
      (q : DoubleMappingCylinder f g))
  map_one_left _ := rfl
  prop' t q hq := by
    apply Subtype.ext
    change slide f g rightTime rightTime_zero_end rightTime_one_end (t,q) = q
    obtain ⟨y,hy⟩ := hq
    rw [← hy, slide_right]

end
end JainFirst.Pairwise.DoubleMappingCylinder
