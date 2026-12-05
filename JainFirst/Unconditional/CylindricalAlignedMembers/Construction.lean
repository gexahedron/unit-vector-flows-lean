module

public import JainFirst.Pairwise.NativeCylindricalAlignedSeed
public import JainFirst.Pairwise.NativeCylindricalAdmissibleVisits
public import JainFirst.Unconditional.CylindricalEndData.Assembly

/-!
# Cylinders over the literal isolated-end family

This downstream application keeps the retained height and each actual datum
`Q.data p i`. Installing the same height Hamiltonian changes nothing, so the
compact equations are literally their final frames. One lower structure
works for every parameter and index, the zero parameter recovers the original
cylinder, and one admissible family is retained for every parameter and stage.

No regular parameter, new height or Fredholm weight is selected here.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CylindricalAlignedMembers

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Unconditional.CylindricalEndData JainFirst.Native.Slice.Block.F3

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)

/-- The entire supplied end paths, with their already proved boundary
values. This is a downstream consumer of the generic bundle. -/
def references (p : HilbertParameters) : AlignedEndReferences E where
  lower := Jref
  lower_compatible := hRef
  upper := upper
  upper_compatible := hUpper
  reference := Q.data p
  reference_lower i := (hQ p i).2.1
  reference_upper i := (hQ p i).2.2.1

/-- The generalized height equation is exactly the actual supplied member,
not an equation merely equivalent to it. -/
theorem memberHeight_eq (p : HilbertParameters) (i : Finset E × Bool) :
    NativeCylindricalAligned.originalHeightData (references hQ p) a i = Q.data p i := by
  apply NativeCylindricalAligned.heightData_eq_of_hamiltonian
  exact Q.sameHamiltonian p i

/-- The final frame of the literal isolated-end member. -/
def memberFinalData (p : HilbertParameters) (i : Finset E × Bool) :
    StripData (sphereProductForm (Dart E)) :=
  chordFinalFrameData (Q.data p i) (sphereProductForm_isSymplectic (Dart E))

/-- The constructed final equation is literally the member's final frame. -/
theorem memberFinal_eq (p : HilbertParameters) (i : Finset E × Bool) :
    NativeCylindricalAligned.originalFinalData (references hQ p) a i =
      memberFinalData (Q := Q) p i := by
  unfold NativeCylindricalAligned.originalFinalData memberFinalData
  rw [memberHeight_eq hQ p i]

include hQ

/-- Every parameter and every end index use one original lower structure. -/
theorem memberFinal_lower (p : HilbertParameters) (i : Finset E × Bool) :
    (memberFinalData (Q := Q) p i).complexStructure.freezeSmooth 0 =
      originalLower hRef upper hUpper a := by
  rw [← memberFinal_eq hQ p i,
    NativeCylindricalAligned.originalFinalData_freeze_zero]
  exact NativeCylindricalAligned.originalLower_eq
    (references hQ p) (.seed hRef upper hUpper) rfl a

/-- The prescribed upper structure also belongs to this very same final
frame of the original member. -/
theorem memberFinal_upper (p : HilbertParameters) (i : Finset E × Bool)
    (x : Dart E → UnitSphere) (v : TangentSpace (sphereProductModel (Dart E)) x) :
    (memberFinalData (Q := Q) p i).complexStructure.tangentEndomorphism (1, x) v =
      (upper i).toEndomorphism x v := by
  rw [← memberFinal_eq hQ p i]
  exact NativeCylindricalAligned.originalFinalData_upper (references hQ p) a i x v

/-- Compact end equations on the original selected-edge coordinates. -/
theorem memberCompactEnds_eq (p : HilbertParameters) (s : Finset E) (i : Fin 3) :
    NativeCylindricalAligned.actualCompactEnds edge (references hQ p) s a i =
      compactData edge (memberFinalData (Q := Q) p (endIndex edge s i)) := by
  unfold NativeCylindricalAligned.actualCompactEnds
  rw [memberFinal_eq hQ]

/-- The constructed cylindrical baseline, at the retained height and with
the whole prescribed end paths. -/
def memberCylinder (_W : NativeCylindricalTestWindow hR)
    (p : HilbertParameters) (s : Finset E) :=
  NativeCylindricalAligned.actualSharedData edge (references hQ p) s a
    (R * horizontalTraceRotation.im)

/-- Parameter zero is the entire original cylinder. Its computational
definitions and all existing seed consumers remain unchanged. -/
theorem memberCylinder_zero (W : NativeCylindricalTestWindow hR) (s : Finset E) :
    memberCylinder hQ W 0 s =
      actualSharedData edge hRef upper hUpper s a (R * horizontalTraceRotation.im) := by
  apply NativeCylindricalAligned.actualSharedData_eq_of_reference_structures
    edge (references hQ 0) (.seed hRef upper hUpper)
  intro i
  change (Q.data 0 i).complexStructure =
    (nativeCylindricalAlignedReferences hRef upper hUpper i).complexStructure
  rw [(hQ 0 i).2.2.2.2.1]
  rfl

/-- Retain one rich admissible family for each parameter and stage. These
choices are made once and reused by every subsequent consumer. -/
def memberFamily (W : NativeCylindricalTestWindow hR)
    (p : HilbertParameters) (s : Finset E) :
    NativeCylindricalAlignedAdmissible.ActualFamily W edge (references hQ p) s a :=
  Classical.choice (NativeCylindricalAlignedAdmissible.exists_actualFamily
    W edge (references hQ p) s a)

/-- The two-parameter data on which joint, parameter-uniform estimates
must be proved. No smooth dependence on the first parameter is asserted. -/
def memberData (W : NativeCylindricalTestWindow hR)
    (p : HilbertParameters) (s : Finset E) (b : HilbertParameters) :=
  (memberFamily hQ W p s).data b

/-- The retained cylindrical family's origin is its own actual baseline. -/
theorem memberData_zero (W : NativeCylindricalTestWindow hR)
    (p : HilbertParameters) (s : Finset E) :
    memberData hQ W p s 0 = memberCylinder hQ W p s :=
  NativeCylindricalAdmissible.Family.data_zero (memberFamily hQ W p s)

/-- Both parameter origins recover the full original seed cylinder. -/
theorem memberData_zero_zero (W : NativeCylindricalTestWindow hR) (s : Finset E) :
    memberData hQ W 0 s 0 =
      actualSharedData edge hRef upper hUpper s a (R * horizontalTraceRotation.im) := by
  rw [memberData_zero, memberCylinder_zero]

/-- The family used by subsequent joint estimates, with its buffer fixed
before either parameter is chosen. -/
abbrev retainedFamily (W : NativeCylindricalTestWindow hR)
    (p : HilbertParameters) (s : Finset E) :=
  memberFamily hQ (NativeCylindricalAdmissible.bufferedWindow W) p s

/-- The actual two-parameter data on the fixed buffered family. -/
abbrev retainedData (W : NativeCylindricalTestWindow hR)
    (p : HilbertParameters) (s : Finset E) (b : HilbertParameters) :=
  (retainedFamily hQ W p s).data b

end JainFirst.Unconditional.CylindricalAlignedMembers
