module

public import JainFirst.Pairwise.NativeCylindricalBrokenCharactersUpper
import all JainFirst.Pairwise.NativeGraphDegrees

/-!
# Untouched edge characters on every original relative class

The auxiliary selected-edge fill in `upperRemainingAssembly` disappears
before evaluating an untouched edge. Its composite with each original
stage projection is proved equal as an actual map of pairs to the literal
projection of the remaining coordinates. Consequently the original
antidiagonal degree, or the four original pole degrees, is preserved on
EVERY relative class, including classes with nonzero boundary.

No new selected strip, stage, height, geometric family or character is
chosen. The selected fill only makes the existing full-stage API available.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Function Set TauCeti

namespace JainFirst.Pairwise.NativeCylindricalBroken.Characters

open GraphTrace NativeCylindricalReindex NativeCylindricalGraph
open NativeTorusWeights NativeTrineWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {E : Type} [Fintype E] [DecidableEq E] (edge : E)
  {R : ℝ} (hR : 0 < R) (s : Finset E)

/-- Read the two actual coordinates at one untouched antidiagonal edge. -/
def remainingDiagonalPair (f : E) (hf : f ≠ edge) (hs : f ∈ s) :
    actualUpperPair edge hR s ⟶ offDiagonalPair :=
  TopPair.ofSubsetMap
    (TopCat.ofHom ⟨fun z ↦ (z.2 ⟨(f, false), hf⟩, z.2 ⟨(f, true), hf⟩), by fun_prop⟩)
    (fun z hz ↦ by
      change z.2 ⟨(f, false), hf⟩ ≠ z.2 ⟨(f, true), hf⟩
      have ha : z.2 ⟨(f, true), hf⟩ = -z.2 ⟨(f, false), hf⟩ := by
        apply Subtype.ext
        simpa [hs] using hz.2 f hf
      rw [ha]
      exact (antipodalSection _).property)

/-- Pair one original untouched equator coordinate with its original pole. -/
def remainingPolePair (f : E) (hf : f ≠ edge) (hs : f ∉ s) (b k : Bool) :
    actualUpperPair edge hR s ⟶ offDiagonalPair :=
  TopPair.ofSubsetMap
    (TopCat.ofHom ⟨fun z ↦ (nativePole k, z.2 ⟨(f, b), hf⟩), by fun_prop⟩)
    (fun z hz ↦ by
      change nativePole k ≠ z.2 ⟨(f, b), hf⟩
      intro hp
      have hh : ((z.2 ⟨(f, b), hf⟩) : Vec3) 2 = 0 := by
        have h : ∀ b, ((z.2 ⟨(f, b), hf⟩) : Vec3) 2 = 0 := by
          simpa [hs] using hz.2 f hf
        exact h b
      rw [← hp, nativePole_height] at hh
      cases k <;> norm_num at hh)

/-- The selected-edge fill vanishes as an ACTUAL map of pairs before the
original untouched antidiagonal character is evaluated. -/
theorem upperRemainingPair_diagonal (f : E) (hf : f ≠ edge) (hs : f ∈ s) :
    upperRemainingPair edge hR s ≫ GraphCoefficients.stageDiagonalPairMap s f hs =
      remainingDiagonalPair edge hR s f hf hs := by
  dsimp only [upperRemainingPair, GraphCoefficients.stageDiagonalPairMap, remainingDiagonalPair]
  apply TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq
  apply TopCat.ext
  intro z
  exact Prod.ext (assemble_remaining edge _ f hf false) (assemble_remaining edge _ f hf true)

/-- The selected-edge fill also vanishes before each of the four original
untouched pole characters is evaluated. -/
theorem upperRemainingPair_pole (f : E) (hf : f ≠ edge) (hs : f ∉ s) (b k : Bool) :
    upperRemainingPair edge hR s ≫ GraphCoefficients.stagePolePairMap s f hs b k =
      remainingPolePair edge hR s f hf hs b k := by
  dsimp only [upperRemainingPair, GraphCoefficients.stagePolePairMap, remainingPolePair]
  apply TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq
  apply TopCat.ext
  intro z
  exact Prod.ext rfl (assemble_remaining edge _ f hf b)

/-- The untouched antidiagonal degree in its original physical coordinates. -/
def remainingDiagonalDegree (f : E) (hf : f ≠ edge) (hs : f ∈ s) :
    (actualUpperPair edge hR s).singularHomology Zₘ 2 ⟶ Zₘ :=
  TopPair.singularHomologyMap (remainingDiagonalPair edge hR s f hf hs) Zₘ 2 ≫
    diagonalRelativeDegree

/-- One of the four untouched pole degrees in its original physical coordinates. -/
def remainingPoleDegree (f : E) (hf : f ≠ edge) (hs : f ∉ s) (b k : Bool) :
    (actualUpperPair edge hR s).singularHomology Zₘ 2 ⟶ Zₘ :=
  TopPair.singularHomologyMap (remainingPolePair edge hR s f hf hs b k) Zₘ 2 ≫
    diagonalRelativeDegree

/-- Exact equality of the original antidiagonal characters on the full
relative homology group, with no absolute-class restriction. -/
theorem upperRemainingPair_diagonalDegree (f : E) (hf : f ≠ edge) (hs : f ∈ s) :
    TopPair.singularHomologyMap (upperRemainingPair edge hR s) Zₘ 2 ≫
      GraphCoefficients.stageDiagonalDegree s f hs = remainingDiagonalDegree edge hR s f hf hs := by
  rw [GraphCoefficients.stageDiagonalDegree, ← Category.assoc,
    ← TopPair.singularHomologyMap_comp, upperRemainingPair_diagonal edge hR s f hf hs]
  rfl

/-- Exact equality of each original pole character on the full relative
homology group, with no absolute-class restriction. -/
theorem upperRemainingPair_poleDegree (f : E) (hf : f ≠ edge) (hs : f ∉ s) (b k : Bool) :
    TopPair.singularHomologyMap (upperRemainingPair edge hR s) Zₘ 2 ≫
      GraphCoefficients.stagePoleDegree s f hs b k = remainingPoleDegree edge hR s f hf hs b k := by
  rw [GraphCoefficients.stagePoleDegree, ← Category.assoc,
    ← TopPair.singularHomologyMap_comp, upperRemainingPair_pole edge hR s f hf hs b k]
  rfl

variable (hsmall : R < 1 / 8)

/-- Every original relative class has exactly twice its original untouched
antidiagonal degree at an active remaining edge. The fill has disappeared. -/
theorem actualUpperDegrees_remaining_diagonal
    (B : ↥((actualUpperPair edge hR s).singularHomology Zₘ 2))
    (f : E) (hf : f ≠ edge) (hs : f ∈ s) :
    actualUpperDegrees edge hR hsmall s B f =
      2 * remainingDiagonalDegree edge hR s f hf hs B := by
  rw [actualUpperDegrees_remaining edge hR hsmall s B f hf]
  change ((if h : f ∈ s then
      (2 : ℤ) • (GraphCoefficients.stageDiagonalDegree s f h).hom else
      (GraphCoefficients.stagePoleDegree s f h false false).hom +
      (GraphCoefficients.stagePoleDegree s f h false true).hom +
      (GraphCoefficients.stagePoleDegree s f h true false).hom +
      (GraphCoefficients.stagePoleDegree s f h true true).hom)
    (TopPair.singularHomologyMap (upperRemainingPair edge hR s) Zₘ 2 B)) = _
  rw [dif_pos hs]
  change 2 * GraphCoefficients.stageDiagonalDegree s f hs
    (TopPair.singularHomologyMap (upperRemainingPair edge hR s) Zₘ 2 B) = _
  exact congrArg (fun z : ℤ ↦ 2 * z)
    (ConcreteCategory.congr_hom (upperRemainingPair_diagonalDegree edge hR s f hf hs) B)

/-- Every original relative class has exactly the sum of its four original
untouched pole degrees at an inactive remaining edge. The fill has disappeared. -/
theorem actualUpperDegrees_remaining_poles
    (B : ↥((actualUpperPair edge hR s).singularHomology Zₘ 2))
    (f : E) (hf : f ≠ edge) (hs : f ∉ s) :
    actualUpperDegrees edge hR hsmall s B f =
      remainingPoleDegree edge hR s f hf hs false false B +
      remainingPoleDegree edge hR s f hf hs false true B +
      remainingPoleDegree edge hR s f hf hs true false B +
      remainingPoleDegree edge hR s f hf hs true true B := by
  rw [actualUpperDegrees_remaining edge hR hsmall s B f hf]
  change ((if h : f ∈ s then
      (2 : ℤ) • (GraphCoefficients.stageDiagonalDegree s f h).hom else
      (GraphCoefficients.stagePoleDegree s f h false false).hom +
      (GraphCoefficients.stagePoleDegree s f h false true).hom +
      (GraphCoefficients.stagePoleDegree s f h true false).hom +
      (GraphCoefficients.stagePoleDegree s f h true true).hom)
    (TopPair.singularHomologyMap (upperRemainingPair edge hR s) Zₘ 2 B)) = _
  rw [dif_neg hs]
  have hp (b k : Bool) : GraphCoefficients.stagePoleDegree s f hs b k
      (TopPair.singularHomologyMap (upperRemainingPair edge hR s) Zₘ 2 B) =
      remainingPoleDegree edge hR s f hf hs b k B :=
    ConcreteCategory.congr_hom (upperRemainingPair_poleDegree edge hR s f hf hs b k) B
  change GraphCoefficients.stagePoleDegree s f hs false false
      (TopPair.singularHomologyMap (upperRemainingPair edge hR s) Zₘ 2 B) +
    GraphCoefficients.stagePoleDegree s f hs false true
      (TopPair.singularHomologyMap (upperRemainingPair edge hR s) Zₘ 2 B) +
    GraphCoefficients.stagePoleDegree s f hs true false
      (TopPair.singularHomologyMap (upperRemainingPair edge hR s) Zₘ 2 B) +
    GraphCoefficients.stagePoleDegree s f hs true true
      (TopPair.singularHomologyMap (upperRemainingPair edge hR s) Zₘ 2 B) = _
  rw [hp, hp, hp, hp]

end JainFirst.Pairwise.NativeCylindricalBroken.Characters
