module

public import JainFirst.Pairwise.NativeCoefficientAssembly
public import JainFirst.Native.SliceTorusBubbles
import all JainFirst.Native.SliceTorusBubbles
import all JainFirst.Pairwise.NativeTorusPoleDegrees
import all JainFirst.TrineSphereDegrees

/-!
# Actual hemisphere coefficients in the native local torus

The original three-factor round torus is reassociated into the literal
nested `TrineProduct`. Its full hemisphere classes have the original native
pole degrees, hence exactly the prescribed native character and brane
values. Both opposite hemispheres read the same inverse circulation unit.

The proof uses the actual pair maps and their homology maps; no equality of
characters, class calibration, or replacement of the full relative group is
assumed. This is the local torus coefficient computation complementary to
the intermediate graph-stage computation in `GraphStageDiscDegrees`.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise.NativeTorusWeights

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- Reassociate the actual three round sphere coordinates into the
original nested native ambient, with its original equator boundary. -/
def nativeTorusReassociation :
    TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere)) (cliffordTorus (Fin 3)) ⟶
      nativeTorusPair :=
  TopPair.ofSubsetMap (TopCat.ofHom
    ⟨fun p ↦ (p 0, p 1, p 2),
      (continuous_apply 0).prodMk ((continuous_apply 1).prodMk (continuous_apply 2))⟩)
    (fun p hp i ↦ by fin_cases i <;> exact hp _)

/-- Native factor projection reads the identical physical sphere coordinate. -/
theorem nativeTorusReassociation_projection (p : Fin 3 → UnitSphere) (i : Fin 3) :
    trineSphereProjection i (TopPair.Hom.fst nativeTorusReassociation p) = p i := by
  fin_cases i <;> rfl

/-- The literal complex-to-round map followed by native reassociation. -/
def nativeTorusRoundPair : equatorTorusPair 3 ⟶ nativeTorusPair :=
  TopPair.ofSubsetMap (B := equatorTorus 3) (B' := nativeTorus) (TopCat.ofHom
    ⟨fun p : Fin 3 → OnePoint ℂ ↦ (OnePoint.homeomorphSphere (p 0),
      OnePoint.homeomorphSphere (p 1), OnePoint.homeomorphSphere (p 2)),
      (OnePoint.homeomorphSphere.continuous.comp (continuous_apply 0)).prodMk
        ((OnePoint.homeomorphSphere.continuous.comp (continuous_apply 1)).prodMk
          (OnePoint.homeomorphSphere.continuous.comp (continuous_apply 2)))⟩)
    (fun p hp i ↦ by
      have h : (OnePoint.homeomorphSphere (p i) : Vec3) 2 = 0 := by
        obtain ⟨w, hw⟩ := mem_equatorTorus_iff.1 hp i
        rw [← hw, OnePoint.coe_homeomorphSphere, OnePoint.sphereCoords_coe]
        change (1 + Complex.normSq (w : ℂ))⁻¹ * (Complex.normSq (w : ℂ) - 1) = 0
        simp [Complex.normSq_eq_norm_sq]
      fin_cases i <;> exact h)

/-- The original native pole map is the same scalar hemisphere pole map
after projecting the identical complex coordinate. -/
theorem nativeTorusRoundPair_comp_pole (i : Fin 3) (b : Bool) :
    nativeTorusRoundPair ≫ nativeTorusPolePairMap i b =
      equatorTorusProjection i ≫ hemisphereDiagonalMap b := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro p
  rw [TopPair.Hom.fst_comp, TopCat.comp_app, nativeTorusPolePairMap_fst]
  change (nativePole b,
      trineSphereProjection i
        (TopPair.Hom.fst nativeTorusReassociation
          (fun j ↦ OnePoint.homeomorphSphere (p j)))) =
    (OnePoint.homeomorphSphere (hemispherePole b), OnePoint.homeomorphSphere (p i))
  rw [nativeTorusReassociation_projection]
  cases b <;> rfl

/-- Every full complex relative class retains its exact original native
pole intersections under the literal physical pair map. -/
theorem nativeTorusPoleDegree_roundClass (i : Fin 3) (b : Bool) (B : EquatorTorusH₂ 3) :
    nativeTorusPoleDegree i b
      (TopPair.singularHomologyMap nativeTorusRoundPair Zₘ 2 B) =
      torusHemisphereDegree (i,b) B := by
  change ((TopPair.singularHomologyMap nativeTorusRoundPair Zₘ 2 ≫
    TopPair.singularHomologyMap (nativeTorusPolePairMap i b) Zₘ 2) ≫
      diagonalRelativeDegree) B = _
  rw [← TopPair.singularHomologyMap_comp, nativeTorusRoundPair_comp_pole,
    TopPair.singularHomologyMap_comp]
  rfl

/-- The full original native class of an actual coordinate hemisphere. -/
def nativeTorusHemisphereClass (v : Fin 3 × Bool) : NativeTorusH₂ :=
  TopPair.singularHomologyMap nativeTorusRoundPair Zₘ 2 (hemisphereClass v)

/-- This is exactly the reassociation of the existing actual round
hemisphere class used by the local torus evaluation quotient. -/
theorem nativeTorusHemisphereClass_reassociation (v : Fin 3 × Bool) :
    TopPair.singularHomologyMap nativeTorusReassociation Zₘ 2
      (Native.Slice.Block.Torus.hemisphere v) = nativeTorusHemisphereClass v := by
  change (TopPair.singularHomologyMap Native.Slice.Block.Torus.roundPair Zₘ 2 ≫
    TopPair.singularHomologyMap nativeTorusReassociation Zₘ 2) (hemisphereClass v) = _
  have hp : Native.Slice.Block.Torus.roundPair ≫ nativeTorusReassociation =
      nativeTorusRoundPair := by
    apply TopPair.hom_ext_of_fst
    apply TopCat.ext
    intro p
    rfl
  rw [← TopPair.singularHomologyMap_comp, hp]
  rfl

/-- Original pole degrees distinguish the actual dart and hemisphere. -/
theorem nativeTorusPoleDegree_hemisphere (v : Fin 3 × Bool) (i : Fin 3) (b : Bool) :
    nativeTorusPoleDegree i b (nativeTorusHemisphereClass v) =
      if (i,b) = v then 1 else 0 := by
  rw [nativeTorusHemisphereClass, nativeTorusPoleDegree_roundClass,
    torusHemisphereDegree_hemisphereClass]

/-- The original total native degree vector of either hemisphere is
the singleton vector at its physical sphere factor. -/
theorem nativeTorusDegrees_hemisphere (v : Fin 3 × Bool) (i : Fin 3) :
    nativeTorusDegrees (nativeTorusHemisphereClass v) i = if i = v.1 then 1 else 0 := by
  rw [nativeTorusDegrees_apply, nativeTorusPoleDegree_hemisphere,
    nativeTorusPoleDegree_hemisphere]
  rcases v with ⟨j,k⟩
  by_cases h : i = j
  · subst i
    cases k <;> simp
  · simp [h]

variable {K : Type} [Field K]

/-- The actual native relative character has precisely its prescribed
unit value on each original full hemisphere class. -/
theorem nativeTorusCharacter_hemisphere (lambda : Fin 3 → Kˣ) (v : Fin 3 × Bool) :
    (nativeTorusCharacter lambda (nativeTorusHemisphereClass v)).toMul = lambda v.1 := by
  rw [nativeTorusCharacter_apply]
  simp_rw [nativeTorusDegrees_hemisphere]
  simp

/-- The actual common-background brane, not a supplied surrogate
character, evaluates by the same prescribed hemisphere unit. -/
theorem nativeBranes_hemisphere (lambda : Fin 3 → Kˣ) (v : Fin 3 × Bool) :
    ((nativeBranes lambda true).evaluate (nativeTorusHemisphereClass v)).toMul =
      lambda v.1 := by
  rw [nativeBranes_evaluate]
  exact nativeTorusCharacter_hemisphere lambda v

/-- The original labelled polygon coefficient has the same value after
inserting that full hemisphere class at the upper boundary. -/
theorem nativePolygonEvaluation_hemisphere (lambda : Fin 3 → Kˣ) (v : Fin 3 × Bool) :
    (nativePolygonEvaluation lambda
      (PolygonClass.disc (X := TopCat.of TrineProduct) nativeLabels true
        (nativeTorusHemisphereClass v))).toMul = lambda v.1 := by
  rw [nativePolygonEvaluation_disc]
  exact nativeTorusCharacter_hemisphere lambda v

/-- With the paper's inverse circulation convention, both actual
hemispheres in factor i have the same original inverse circulation value. -/
theorem nativeBranes_inverse_circulation_hemisphere (f : Fin 3 → Kˣ)
    (i : Fin 3) (b : Bool) :
    ((nativeBranes (fun j ↦ (f j)⁻¹) true).evaluate
      (nativeTorusHemisphereClass (i,b))).toMul = (f i)⁻¹ :=
  nativeBranes_hemisphere (fun j ↦ (f j)⁻¹) (i,b)

end JainFirst.Pairwise.NativeTorusWeights
