module

public import JainFirst.LabelledThomChainMap
public import JainFirst.RelativeLineWinding
import all JainFirst.RelativeEvaluationCore

/-!
# Thom winding of an actual closed labelled class

A closed element of the labelled chain quotient has a unique homology class.
Applying the canonical labelled-to-Thom chain map and the winding-normalized
Thom pairing defines an integer directly on that class.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits HomologicalComplex TauCeti

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {X : TopCat.{0}} {ι : Type} (L : ι → Set X)

local instance closedLabelledClass_intModule : Module ℤ (PolygonClass.boundary L).ker := (PolygonClass.boundary L).ker.module

/-- The inclusion of closed labelled classes is killed by the chain boundary. -/
theorem closedLabelledSubtype_comp_boundary :
    ModuleCat.ofHom (Submodule.subtype (PolygonClass.boundary L).ker) ≫
      (polygonComplex X L).fromOpcycles 2 1 = 0 := by
  ext B
  exact B.property

/-- The unique homology representative of an actual closed labelled class. -/
def closedLabelledHomologyLift :
    ModuleCat.of ℤ (PolygonClass.boundary L).ker ⟶ (polygonComplex X L).homology 2 :=
  ((polygonComplex X L).homologyIsKernel 2 1 (by simp)).lift
    (KernelFork.ofι (ModuleCat.ofHom (Submodule.subtype (PolygonClass.boundary L).ker))
      (closedLabelledSubtype_comp_boundary L))

/-- The lift represents the original labelled class, not an auxiliary class. -/
theorem closedLabelledHomologyLift_comp_ι :
    closedLabelledHomologyLift L ≫ (polygonComplex X L).homologyι 2 =
      ModuleCat.ofHom (Submodule.subtype (PolygonClass.boundary L).ker) :=
  Fork.IsLimit.lift_ι _

theorem closedLabelledHomologyLift_class (B : (PolygonClass.boundary L).ker) :
    (polygonComplex X L).homologyι 2 (closedLabelledHomologyLift L B) = B.val :=
  congrArg (fun f : ModuleCat.of ℤ (PolygonClass.boundary L).ker ⟶ PolygonClass X L ↦ f B)
    (closedLabelledHomologyLift_comp_ι L)

/-- A homology class is recovered unchanged after passage to the closed
labelled quotient and its unique lift. -/
theorem closedLabelledHomologyLift_homology (B : (polygonComplex X L).homology 2) :
    closedLabelledHomologyLift L
        ⟨(polygonComplex X L).homologyι 2 B, by
          change ((polygonComplex X L).fromOpcycles 2 1)
            ((polygonComplex X L).homologyι 2 B) = 0
          exact congrArg (fun f : (polygonComplex X L).homology 2 ⟶
            (polygonComplex X L).X 1 ↦ f B)
              ((polygonComplex X L).homologyι_comp_fromOpcycles 2 1)⟩ = B := by
  apply (ModuleCat.mono_iff_injective ((polygonComplex X L).homologyι 2)).mp inferInstance
  exact closedLabelledHomologyLift_class L _

variable {κ : Type} (C : VectorBundleCore ℂ X ℂ κ)
  (sec : ι → ∀ x : X, C.Fiber x)
  (hsec : ∀ j, Continuous fun x ↦ (⟨x, sec j x⟩ : C.TotalSpace))
  (hnonzero : ∀ j, ∀ x : L j, sec j x.val ≠ 0)

/-- The integer obtained by applying the actual labelled-to-Thom chain map to
the actual closed labelled class and then the normalized Thom pairing. -/
def closedLabelledThomWinding : (PolygonClass.boundary L).ker →+ ℤ :=
  ((complexLineThomWinding (E := C.Fiber)).hom.comp
    ((homologyMap (labelledThomChainMap L C sec hsec hnonzero) 2).hom.comp
      (closedLabelledHomologyLift L).hom)).toAddMonoidHom

/-- Computation of the canonical integer directly from its homology lift. -/
theorem closedLabelledThomWinding_eq (B : (PolygonClass.boundary L).ker) :
    closedLabelledThomWinding L C sec hsec hnonzero B =
      complexLineThomWinding (E := C.Fiber)
        (homologyMap (labelledThomChainMap L C sec hsec hnonzero) 2
          (closedLabelledHomologyLift L B)) := rfl

end JainFirst
