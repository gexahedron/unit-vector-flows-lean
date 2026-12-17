module

public import JainFirst.Pairwise.MixedStageCobordismRelativeDeterminantCore
public import JainFirst.Pairwise.MixedStageCobordismDiscClassDifference
public import JainFirst.LabelledDeterminantMaslov

/-!
# The actual total signed Maslov class of the zero-H cobordism

The two literal embedded boundary carriers supply their determinant rays
in one ambient complex tangent line. This gives a closed signed class
character, not just the separately projected trace contribution.
-/

public noncomputable section

open Bundle CategoryTheory Function Set TauCeti
open scoped unitInterval ContDiff Manifold

namespace JainFirst.Pairwise

open Floer GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 60000

variable (D : Type) [Fintype D]
local notation "Pair" => (UnitSphere × UnitSphere)
local notation "Rest" => (D → UnitSphere)
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "AmbientTop" => TopCat.of Target
local notation "Fibre" => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "DetCore" => mixedStageCobordismRelativeDeterminantCore D

/-- Actual tangent data and the two boundary sections in the full
cobordism tangent determinant. -/
structure MixedStageCobordismRelativeSections (L : Bool → Set Target) where
  plane : (b : Bool) → L b → Submodule ℝ Fibre
  realForm : ∀ (b : Bool) (x : L b), IsComplexRealForm (plane b x)
  value : Bool → Target → ℂ
  continuous_value : ∀ b, Continuous fun p ↦
    (⟨p, (show (mixedStageCobordismRelativeDeterminantCore D).Fiber p from value b p)⟩ :
      (mixedStageCobordismRelativeDeterminantCore D).TotalSpace)
  ray : ∀ b (x : L b), value b x.val ∈
    (determinantSquareRay (mixedStageCobordismRelativeReference_isRealForm D) (realForm b x) : Set ℂ)

variable {D}
variable {L : Bool → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
variable (F : MixedStageCobordismRelativeSections D L)

theorem MixedStageCobordismRelativeSections.ne_zero (b : Bool) (x : L b) :
    F.value b x.val ≠ 0 :=
  ne_zero_of_mem_determinantSquareRay (F.ray b x)

/-- Full native closed Maslov winding with separate lower and upper labels. -/
def MixedStageCobordismRelativeSections.maslov :
    (PolygonClass.boundary (X := AmbientTop) L).ker →+ ℤ := by
  let sec : Bool → ∀ p : Target, (mixedStageCobordismRelativeDeterminantCore D).Fiber p :=
    fun b p ↦ F.value b p
  have hc : ∀ b, Continuous (fun p ↦
      (⟨p, sec b p⟩ : (mixedStageCobordismRelativeDeterminantCore D).TotalSpace)) :=
    F.continuous_value
  have hn : ∀ b (p : L b), sec b p.val ≠ 0 := F.ne_zero
  exact closedLabelledThomWinding (X := AmbientTop) (ι := Bool) L DetCore sec hc hn

/-- Full winding on one ordinary relative class, with its native orientation. -/
def MixedStageCobordismRelativeSections.discMaslov (b : Bool) :
    DiscClass (M := Target) (L b) →+ ℤ :=
  (complexLineSectionWinding (determinantSquareSectionPairMap
    (P := TopPair.ofSubset (X := AmbientTop) (L b)) (C := DetCore)
    (F.value b) (F.continuous_value b) (F.ne_zero b))).hom.toAddMonoidHom

theorem MixedStageCobordismRelativeSections.maslov_disc (b : Bool)
    (a : DiscClass (M := Target) (L b)) :
    F.maslov ⟨PolygonClass.disc (X := AmbientTop) L b a,
      PolygonClass.boundary_disc (X := AmbientTop) L b a⟩ = F.discMaslov b a := by
  unfold MixedStageCobordismRelativeSections.maslov MixedStageCobordismRelativeSections.discMaslov
  exact closedDeterminantMaslov_disc (X := AmbientTop) DetCore L F.value F.continuous_value F.ne_zero b a


end JainFirst.Pairwise
