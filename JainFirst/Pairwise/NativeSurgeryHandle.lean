module

public import JainFirst.Pairwise.NativeSurgeryAnnulus
public import JainFirst.Pairwise.CollaredSurgeryEnd
public import JainFirst.Pairwise.NativeSurgeryTopology

@[expose] public section

/-!
# The native two-ended surgery domain: actual cover and based-loop compression

The annular embeddings, domain, cover and deformations are all constructed.
The endpoint has no geometric cover, deformation, simple-connectivity or
loop-surjection premise. Smooth ambient realization of this collared domain
by the rounded surgery trace is a separate obligation.
-/

namespace JainFirst.Pairwise.NativeSurgeryHandle
noncomputable section
open Set Topology DoubleMappingCylinder SurgeryTopology
open scoped unitInterval ContinuousMap

local instance : PathConnectedSpace I :=
  isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0,by norm_num⟩)

/-- The actual collar-shortened surgery core with the native annular maps. -/
abbrev Core := DoubleMappingCylinder torusAttach sphereAttach

/-- The actual domain including both full product end collars. -/
abbrev Domain := Collared torusAttach sphereAttach

/-- The actual external torus, at collar coordinate zero. -/
def torusEnd : Set Domain := range (externalLeft torusAttach sphereAttach)

/-- The external end is the actual product of two native circles. -/
def torusEndHomeomorph : Torus ≃ₜ torusEnd :=
  externalLeftHomeomorph torusAttach sphereAttach

/-- The actual sphere-side open piece contracts to the whole native sphere. -/
def sphereSideEquiv :
    rightOpen (collarAttach torusAttach) (collarAttach sphereAttach) ≃ₕ UnitSphere :=
  (rightEquiv (collarAttach torusAttach) (collarAttach sphereAttach)).trans
    (productIntervalEquiv UnitSphere)

/-- Every path in the constructed collared domain whose endpoints lie on the
external torus can be pushed into that very torus, with endpoints fixed. -/
theorem homotopic_into_torusEnd {x y : Domain}
    (hx : x ∈ torusEnd) (hy : y ∈ torusEnd) (p : Path x y) :
    ∃ q : Path x y, range q ⊆ torusEnd ∧ p.Homotopic q := by
  exact homotopic_into_end_of_open_cover
    isOpen_leftOpen isOpen_rightOpen open_cover
    (simplyConnected_of_native_sphere_equiv sphereSideEquiv)
    isPathConnected_overlap externalLeft_subset
    (externalRetraction torusAttach sphereAttach) externalRetraction_mem
    (externalDeformation torusAttach sphereAttach) hx hy p

/-- The named external torus inclusion is onto on actual Mathlib fundamental
groups. All topological and native-sphere premises are discharged. -/
theorem torusEnd_fundamentalGroup_surjective (x : torusEnd) :
    Function.Surjective (FundamentalGroup.map
      (⟨Subtype.val,continuous_subtype_val⟩ : C(torusEnd,Domain)) x) := by
  exact native_end_fundamentalGroup_surjective
    isOpen_leftOpen isOpen_rightOpen open_cover sphereSideEquiv
    isPathConnected_overlap externalLeft_subset
    (externalRetraction torusAttach sphereAttach) externalRetraction_mem
    (externalDeformation torusAttach sphereAttach) x

/-- The collar-shortened version, independently useful for the handle core. -/
theorem core_torus_fundamentalGroup_surjective (x : range (left torusAttach sphereAttach)) :
    Function.Surjective (FundamentalGroup.map
      (⟨Subtype.val,continuous_subtype_val⟩ : C(range (left torusAttach sphereAttach),Core)) x) := by
  exact native_end_fundamentalGroup_surjective
    isOpen_leftOpen isOpen_rightOpen open_cover (rightEquiv torusAttach sphereAttach)
    isPathConnected_overlap left_end_subset
    (leftRetraction torusAttach sphereAttach) leftRetraction_mem
    (leftDeformation torusAttach sphereAttach) x

end
end JainFirst.Pairwise.NativeSurgeryHandle
