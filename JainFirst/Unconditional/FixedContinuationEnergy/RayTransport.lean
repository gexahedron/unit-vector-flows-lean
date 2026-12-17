module

public import JainFirst.Unconditional.FixedContinuationEnergy.Moving
public import JainFirst.Unconditional.FixedContinuationEnergy.WindingPath
import all JainFirst.DeterminantSquareDisk
import all JainFirst.LineSectionPairHomotopy
import all JainFirst.Floer.V4.PairExistence.GraphBraneDeterminantSections
import all JainFirst.NativeInterface.V2.Data

/-! Read the determinant section of the image brane as a ray on the
given parametrized carrier. Compare this with any continuous section
along the isotopy having the same rays. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationEnergy

open Floer Floer.V4 Analysis NativeInterface.V2 ContinuationData ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => ChordInterval × ChordInterval
local notation "S" => Floer.closedStrip

open Bundle JainFirst.Pairwise
open scoped TauCeti.ComplexManifold

variable {D : Type} [Fintype D]
local notation "Target" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "ωD" => sphereProductForm D
local notation "hωD" => sphereProductForm_isSymplectic D
local notation "Det" => squaredDeterminantCore (sphereProductComplexTangentCore D)

variable (P : StripData (sphereProductForm D))
  (B : BraneData (sphereProductModel D) (D → UnitSphere))
  (hB : B.Valid (sphereProductForm_isSymplectic D).isNondegenerate)

open CategoryTheory

local notation "basepair" C:max => TopPair.ofSubset (X := TopCat.of Target)
  (BraneData.support C)

def braneThom : basepair B ⟶ thomPair ℂ (Det).Fiber :=
  determinantSquareSectionPairMap (P := basepair B) (C := Det)
    (exists_sphereProductBraneDeterminantSquareSection B hB).choose
    (exists_sphereProductBraneDeterminantSquareSection B hB).choose_spec.1
    (fun p ↦ ne_zero_of_mem_determinantSquareRay
      ((exists_sphereProductBraneDeterminantSquareSection B hB).choose_spec.2 p))

theorem image_ray (t : ℝ) (A : BraneData Iₛ Target)
    (hA : A.Valid (hωD).isNondegenerate) (he : A = moving P B t) (x : B.carrier) :
    thomPairFibreCoordinate (Det) (braneThom A hA) (track P (t,B.embedding x)) ∈
      determinantSquareRay (sphereProductComplexRealReference_isComplexRealForm D)
        (plane_real P B hB (t,x)) := by
  subst A
  let C := moving P B t
  let q : C.support := ⟨C.embedding x,⟨x,rfl⟩⟩
  have hx : q.property.choose = x := hA.2.1.isEmbedding.injective q.property.choose_spec
  have h := (exists_sphereProductBraneDeterminantSquareSection C hA).choose_spec.2 q
  have hp : sphereProductBraneComplexTangentPlane C q = plane P B (t,x) := by
    unfold sphereProductBraneComplexTangentPlane
    rw [hx]
    rfl
  have hc : ∀ (L K : Submodule ℝ (D → ℂ)) (hl : IsComplexRealForm L)
      (hk : IsComplexRealForm K), L = K →
      determinantSquareRay (sphereProductComplexRealReference_isComplexRealForm D) hl =
        determinantSquareRay (sphereProductComplexRealReference_isComplexRealForm D) hk := by
    rintro _ _ _ _ rfl
    rfl
  rw [hc _ _ _ (plane_real P B hB (t,x)) hp] at h
  exact h

theorem winding_at (t : ℝ) (A : BraneData Iₛ Target)
    (hA : A.Valid (hωD).isNondegenerate) (he : A = moving P B t)
    (φ : basepair B ⟶ basepair A)
    (hφ : ∀ x, TopPair.Hom.fst φ x = track P (t,x))
    (s : ℝ × Target → ℂ) (hs : Continuous (fun x ↦ (⟨track P x,s x⟩ : (Det).TotalSpace)))
    (hn : ∀ r (x : B.support), s (r,x.val) ≠ 0)
    (hr : ∀ x : ℝ × B.carrier, s (x.1,B.embedding x.2) ∈
      determinantSquareRay (sphereProductComplexRealReference_isComplexRealForm D)
        (plane_real P B hB x)) :
    complexLineSectionWinding (pathPair (P := basepair B) (Det) (track P) s hs hn t) =
      complexLineSectionWinding (φ ≫ braneThom A hA) := by
  let g : C(Target,Target) :=
    ⟨fun x ↦ track P (t,x),
      (track_smooth P).continuous.comp (continuous_const.prodMk continuous_id)⟩
  apply complexLineSectionWinding_pair_eq_of_determinantRays (P := basepair B)
    (Det) g _ _ (fun x ↦ rfl) (fun x ↦ hφ x)
    (sphereProductComplexRealReference_isComplexRealForm D)
    (fun x : B.support ↦ plane P B (t,x.property.choose))
    (fun x ↦ plane_real P B hB (t,x.property.choose))
  · intro x
    change s (t,x.val) ∈ _
    have h := hr (t,x.property.choose)
    dsimp only at h
    rw [x.property.choose_spec] at h
    exact h
  · intro x
    change thomPairFibreCoordinate (Det) (braneThom A hA) (TopPair.Hom.fst φ x.val) ∈ _
    rw [hφ]
    have h := image_ray P B hB t A hA he x.property.choose
    rw [x.property.choose_spec] at h
    exact h

end JainFirst.Unconditional.FixedContinuationEnergy
