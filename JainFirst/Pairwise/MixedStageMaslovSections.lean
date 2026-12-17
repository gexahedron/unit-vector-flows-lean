module

public import JainFirst.Pairwise.MixedStageEndWeights
public import JainFirst.Floer.V4.PairExistence.GraphBraneDeterminantSections
public import JainFirst.SquareThomWinding

/-!
# The actual determinant-square Maslov character for proper stages

There is one common determinant core for the lower trine product and all
literal intermediate stage supports. The sections are read from their
actual embedded tangent images. Thus the closed signed square difference
of two actual mixed strips has a canonical integer independently of any
weighted index attachment.
-/

@[expose] public noncomputable section

open Bundle CategoryTheory Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Mₛ" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Core" => squaredDeterminantCore (sphereProductComplexTangentCore D)

/-- The lower label is the literal vertex support; each upper label is a
specified stage, whether proper or extreme. -/
def mixedStageLabels : Option (Finset E) → Set Mₛ
  | none => G.vertexConstraint
  | some s => edgeStage s

/-- Smooth brane carriers realizing those same labels. -/
def mixedStageLabelBrane : Option (Finset E) → BraneData Iₛ Mₛ
  | none => graphBranes G φ Floer.V2.Label.vertex
  | some s => nativeStageBrane s

theorem mixedStageLabelBrane_support (a : Option (Finset E)) :
    (mixedStageLabelBrane G φ a).support = mixedStageLabels G a := by
  cases a with
  | none => exact graphBranes_support G φ Floer.V2.Label.vertex
  | some s => exact nativeStageBrane_support s

theorem mixedStageLabelBrane_valid (a : Option (Finset E)) :
    (mixedStageLabelBrane G φ a).Valid (sphereProductForm_isSymplectic D).isNondegenerate := by
  cases a with
  | none => exact Floer.V4.graphBranes_valid G φ Floer.V2.Label.vertex
  | some s => exact nativeStageBrane_valid s

/-- The actual tangent image in the common complex fibre at a labelled point. -/
def mixedStageComplexTangentPlane (a : Option (Finset E)) (p : mixedStageLabels G a) :
    Submodule ℝ (D → ℂ) :=
  sphereProductBraneComplexTangentPlane (mixedStageLabelBrane G φ a)
    ⟨p.val, (mixedStageLabelBrane_support G φ a).symm ▸ p.property⟩

theorem mixedStageComplexTangentPlane_isComplexRealForm (a : Option (Finset E))
    (p : mixedStageLabels G a) : IsComplexRealForm (mixedStageComplexTangentPlane G φ a p) :=
  sphereProductBraneComplexTangentPlane_isComplexRealForm _
    (mixedStageLabelBrane_valid G φ a) _

/-- An ambient continuous section of the squared tangent determinant, with
the prescribed nonzero ray on the actual brane. -/
def mixedStageDeterminantSquareSection (a : Option (Finset E)) (p : Mₛ) : (Core).Fiber p :=
  (exists_sphereProductBraneDeterminantSquareSection (mixedStageLabelBrane G φ a)
    (mixedStageLabelBrane_valid G φ a)).choose p

theorem continuous_mixedStageDeterminantSquareSection (a : Option (Finset E)) :
    Continuous (fun p ↦ (⟨p, mixedStageDeterminantSquareSection G φ a p⟩ : (Core).TotalSpace)) :=
  (exists_sphereProductBraneDeterminantSquareSection (mixedStageLabelBrane G φ a)
    (mixedStageLabelBrane_valid G φ a)).choose_spec.1

theorem mixedStageDeterminantSquareSection_ray (a : Option (Finset E))
    (p : mixedStageLabels G a) :
    mixedStageDeterminantSquareSection G φ a p.val ∈
      determinantSquareRay (sphereProductComplexRealReference_isComplexRealForm D)
        (mixedStageComplexTangentPlane_isComplexRealForm G φ a p) :=
  (exists_sphereProductBraneDeterminantSquareSection (mixedStageLabelBrane G φ a)
    (mixedStageLabelBrane_valid G φ a)).choose_spec.2
      ⟨p.val, (mixedStageLabelBrane_support G φ a).symm ▸ p.property⟩

theorem mixedStageDeterminantSquareSection_ne_zero (a : Option (Finset E))
    (p : mixedStageLabels G a) : mixedStageDeterminantSquareSection G φ a p.val ≠ 0 :=
  ne_zero_of_mem_determinantSquareRay (mixedStageDeterminantSquareSection_ray G φ a p)

/-- The actual labelled closed relative Maslov homomorphism for the mixed
stage problem, in the same ambient determinant core as the graph labels. -/
abbrev mixedStageClosedDeterminantMaslov :
    (PolygonClass.boundary (X := TopCat.of Mₛ) (mixedStageLabels G)).ker →+ ℤ :=
  closedLabelledThomWinding (X := TopCat.of Mₛ) (mixedStageLabels G) Core
    (mixedStageDeterminantSquareSection G φ)
    (continuous_mixedStageDeterminantSquareSection G φ)
    (mixedStageDeterminantSquareSection_ne_zero G φ)

/-- The signed difference of the actual compactified maps of two mixed
strips, with their common ordered chords and their literal stage labels. -/
def mixedStageClosedStripDifference {P : StripData (sphereProductForm D)} {s : Finset E}
    {input output : mixedStageChord G P s} (u v : Strip P input output) :
    (PolygonClass.boundary (X := TopCat.of Mₛ) (mixedStageLabels G)).ker :=
  closedSignedSquareDifference (X := TopCat.of Mₛ) (mixedStageLabels G) none (some s)
    u.map v.map u.atLower u.atUpper v.atLower v.atUpper
    (fun t ↦ (u.atOutput t).trans (v.atOutput t).symm)
    (fun t ↦ (u.atInput t).trans (v.atInput t).symm)

end JainFirst.Pairwise
