module

public import JainFirst.Unconditional.Polygon.Index.GraphClassWinding
public import JainFirst.Unconditional.Polygon.Index.ChordCapGeometry
public import JainFirst.Unconditional.Polygon.Index.RelativeClass
import all JainFirst.StripRelativeClassSquareCore
import JainFirst.Unconditional.Polygon.Centre.SeedIndependence
import all JainFirst.Unconditional.Polygon.Index.ReferenceChordCaps
import all JainFirst.Unconditional.Polygon.Index.AmbientMaslov

/-! The integer correction contributed by a forward geometric chord prism. -/

public noncomputable section

open Bundle CategoryTheory HomologicalComplex TauCeti
open scoped unitInterval

namespace JainFirst.Unconditional.Polygon.Index

open Floer Floer.V4 JainFirst.Unconditional.Final.Native
  JainFirst.Unconditional.Polygon.Centre

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
  {φ : ∀ v, Fin 3 ≃ G.Incident v} {X Y : Option V2.Label}

local notation "D" => Dart E
local notation "A" => (D → UnitSphere)
local notation "C" => roundDeterminantCore D
local notation "T" => roundDeterminantPair (E := E)
local notation "L" => V2.decoratedLabels G
local notation "P" => roundGraphHeightPairData G φ X Y

local instance : ∀ x, Module ℝ ((C).Fiber x) := fun _ ↦ inferInstanceAs (Module ℝ ℂ)
local instance : ∀ x, IsScalarTower ℝ ℂ ((C).Fiber x) :=
  fun _ ↦ inferInstanceAs (IsScalarTower ℝ ℂ ℂ)
local instance : VectorBundle ℝ ℂ (C).Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ _

/-- At each time along a chord, scale the chosen cap section in its own fibre. -/
def ChordBoundarySection.prism
    {g : HamiltonianChord P (L X) (L Y)} (b : ChordBoundarySection G φ X Y g) :
    TopCat.Homotopy (TopCat.ofHom g.val ≫ roundDeterminantZero (E := E))
      (TopCat.ofHom b.sectionMap ≫ (T).map) where
  toFun p := TotalSpace.mk' ℂ (b.sectionMap p.2).val.proj
    ((p.1 : ℝ) • (b.sectionMap p.2).val.2)
  continuous_toFun := (continuous_subtype_val.comp continuous_fst).smul_totalSpace
    ((continuous_subtype_val.comp b.sectionMap.continuous).comp continuous_snd)
  map_zero_left t := by
    change (⟨(b.sectionMap t).val.proj, (0 : ℝ) • (b.sectionMap t).val.2⟩ : (C).TotalSpace) =
      ⟨g.val t, 0⟩
    rw [zero_smul]
    exact congrArg (fun x : A ↦ TotalSpace.mk' ℂ x (0 : ℂ)) (b.base_eq t)
  map_one_left t := by
    change (⟨(b.sectionMap t).val.proj, (1 : ℝ) • (b.sectionMap t).val.2⟩ : (C).TotalSpace) =
      (b.sectionMap t).val
    rw [one_smul]

theorem ChordBoundarySection.prism_apply
    {g : HamiltonianChord P (L X) (L Y)} (b : ChordBoundarySection G φ X Y g)
    (s t : ChordInterval) :
    b.prism (s,t) = TotalSpace.mk' ℂ (b.sectionMap t).val.proj
      ((s : ℝ) • (b.sectionMap t).val.2) := by
  unfold ChordBoundarySection.prism
  rfl

theorem ChordBoundarySection.lower_value
    {g : HamiltonianChord P (L X) (L Y)} (b : ChordBoundarySection G φ X Y g) :
    (b.sectionMap chordStart).val = (⟨g.val chordStart,
      graphBraneDeterminantSection G φ X (g.val chordStart)⟩ : (C).TotalSpace) :=
  congrArg₂ (fun q : A ↦ fun z : ℂ ↦ (⟨q,z⟩ : (C).TotalSpace))
    (b.base_eq chordStart) b.lower_eq

theorem ChordBoundarySection.upper_value
    {g : HamiltonianChord P (L X) (L Y)} (b : ChordBoundarySection G φ X Y g) :
    (b.sectionMap chordFinish).val = (⟨g.val chordFinish,
      graphBraneDeterminantSection G φ Y (g.val chordFinish)⟩ : (C).TotalSpace) :=
  congrArg₂ (fun q : A ↦ fun z : ℂ ↦ (⟨q,z⟩ : (C).TotalSpace))
    (b.base_eq chordFinish) b.upper_eq

variable (G φ X Y)

/-- The prism winding of a fixed forward chord cap, in the same Thom cocycle
used for every relative class. -/
def referenceChordPrismWinding (g : HamiltonianChord P (L X) (L Y)) : ℤ :=
  windingPrismCochain (roundWindingCocycle (E := E))
    (referenceChordBoundarySection G φ X Y g).prism (simplexChain orientedEdge)

/-- The selected generator read as the height chord with the identical physical path. -/
def selectedHeightChord (a : V5.Native.HamiltonianSeedParameters)
    (g : (selectedGeometry G φ a).Generators X Y) : HamiltonianChord P (L X) (L Y) :=
  let pair := (selectedGeometry G φ a).pairData X Y
  have hh : pair.hamiltonian = (P).hamiltonian := by
    change ((selectedGeometry G φ a).pairData X Y).hamiltonian = (P).hamiltonian
    rw [selectedGeometry_pairData]
    exact selectedPair_hamiltonian G φ X Y
  roundGraphHeightChordOfSameHamiltonian G φ X Y pair hh g

@[simp] theorem selectedHeightChord_val (a : V5.Native.HamiltonianSeedParameters)
    (g : (selectedGeometry G φ a).Generators X Y) :
    (selectedHeightChord G φ X Y a g).val = g.val := by
  simp only [selectedHeightChord, roundGraphHeightChordOfSameHamiltonian]

/-- The two end terms in the affine index are fixed once per selected generator. -/
def selectedChordIndex (a : V5.Native.HamiltonianSeedParameters)
    (g : (selectedGeometry G φ a).Generators X Y) : ℤ :=
  -selectedReferenceCapIndex G φ X Y a g -
    referenceChordPrismWinding G φ X Y (selectedHeightChord G φ X Y a g)

/-- The selected perturbation parameter leaves the literal chord path, and
hence its two integer end terms, unchanged. -/
theorem selectedChordIndex_seed
    (a a' : V5.Native.HamiltonianSeedParameters)
    (g : (selectedGeometry G φ a).Generators X Y) :
    selectedChordIndex G φ X Y a' (selectedGeneratorsSeedEquiv G φ a a' X Y g) =
      selectedChordIndex G φ X Y a g := by
  have h := selectedGeneratorsSeedEquiv_val G φ a a' X Y g
  unfold selectedChordIndex
  apply congrArg₂ (· - ·)
  · apply congrArg Neg.neg
    unfold selectedReferenceCapIndex
    exact referenceChordCap_index_congr G φ X Y _ _ _ _ _ _ h
  · apply congrArg (referenceChordPrismWinding G φ X Y)
    apply Subtype.ext
    exact h

/-- The affine integer formula before extension of parity off realized classes. -/
def selectedRawClassIndex (a : V5.Native.HamiltonianSeedParameters) :
    RelativeIndexFunction (selectedGeometry G φ a) :=
  relativeClassIndex (selectedGeometry G φ a) (roundGraphWinding G φ) (fun p q ↦ selectedChordIndex G φ p q a)

/-- Substitute the capped disc winding and cancel the two prism terms at every end. -/
theorem selectedRawClassIndex_eq_of_winding (a : V5.Native.HamiltonianSeedParameters)
    {n : ℕ} (X : Fin (n + 1) → Option V2.Label)
    (x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ))
    (z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n)))
    (B : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G)) (k : ℤ)
    (hw : roundGraphWinding G φ B =
      k + (∑ i : Fin n, referenceChordPrismWinding G φ (X i.castSucc) (X i.succ)
        (selectedHeightChord G φ (X i.castSucc) (X i.succ) a (x i))) -
      referenceChordPrismWinding G φ (X 0) (X (Fin.last n))
        (selectedHeightChord G φ (X 0) (X (Fin.last n)) a z)) :
    selectedRawClassIndex G φ a n X x z B =
      k + selectedReferenceCapIndex G φ (X 0) (X (Fin.last n)) a z -
        ∑ i : Fin n, selectedReferenceCapIndex G φ (X i.castSucc) (X i.succ) a (x i) := by
  simp only [selectedRawClassIndex, relativeClassIndex, selectedChordIndex, hw,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  abel

end JainFirst.Unconditional.Polygon.Index
