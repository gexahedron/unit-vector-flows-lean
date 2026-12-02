module

public import JainFirst.LabelledThomRestriction
public import JainFirst.ClosedLabelledMaslovComparison

/-!
# Integral labelled Maslov evaluation from determinant sections

The actual zero-to-section homotopies define a canonical map from the labelled
mapping cone to the Thom relative complex. The winding-normalized Thom pairing
therefore gives an integer on every closed labelled class. Its restriction to
each ordinary relative class is the winding of the actual boundary section.

When ambient first homology vanishes, these restrictions determine the integer
uniquely. Common relative monotonicity on the labels then gives the exact area
formula for closed classes and for differences of classes with the same ends.
No extension of the integer evaluation to open classes is needed.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory HomologicalComplex TauCeti
open scoped BigOperators

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ

variable {X : TopCat.{0}} {κ : Type} (C : VectorBundleCore ℂ X ℂ κ)
  {ι : Type} (L : ι → Set X)
  (sec : ι → ∀ x : X, C.Fiber x)
  (hsec : ∀ j, Continuous fun x ↦ (⟨x, sec j x⟩ : C.TotalSpace))
  (hnonzero : ∀ j, ∀ x : L j, sec j x.val ≠ 0)

/-- The determinant evaluation defined directly on actual closed labelled
classes by the canonical Thom map. -/
abbrev closedDeterminantMaslov : (PolygonClass.boundary L).ker →+ ℤ :=
  closedLabelledThomWinding L C sec hsec hnonzero

/-- On each ordinary relative class the canonical closed evaluation is the
winding of the actual section. -/
theorem closedDeterminantMaslov_disc (j : ι)
    (B : ↥((TopPair.ofSubset (L j)).singularHomology Zₘ 2)) :
    closedDeterminantMaslov C L sec hsec hnonzero
        ⟨PolygonClass.disc L j B, PolygonClass.boundary_disc L j B⟩ =
      complexLineSectionWinding
        (determinantSquareSectionPairMap (P := TopPair.ofSubset (L j)) (C := C)
          (sec j) (hsec j) (hnonzero j)) B :=
  closedLabelledThomWinding_disc L C sec hsec hnonzero j B

variable [Fintype ι] (j₀ : ι) (hX : (Cₛ X).ExactAt 1)

include j₀ hX

/-- The canonical determinant evaluation is the unique additive closed
evaluation with these ordinary relative restrictions. -/
theorem closedDeterminantMaslov_unique
    (μ : (PolygonClass.boundary L).ker →+ ℤ)
    (hμ : ∀ j (B : ↥((TopPair.ofSubset (L j)).singularHomology Zₘ 2)),
      μ ⟨PolygonClass.disc L j B, PolygonClass.boundary_disc L j B⟩ =
        complexLineSectionWinding
          (determinantSquareSectionPairMap (P := TopPair.ofSubset (L j)) (C := C)
            (sec j) (hsec j) (hnonzero j)) B) :
    closedDeterminantMaslov C L sec hsec hnonzero = μ := by
  apply StripCompactness.closedLabelledHom_ext_of_disc L j₀ hX
  intro j B
  exact (closedDeterminantMaslov_disc C L sec hsec hnonzero j B).trans (hμ j B).symm

/-- Relative monotonicity on the individual labels gives the exact area
formula for the canonical determinant evaluation on every closed class. -/
theorem area_eq_pi_mul_closedDeterminantMaslov
    (area : PolygonClass X L →+ ℝ)
    (hmono : ∀ j (B : ↥((TopPair.ofSubset (L j)).singularHomology Zₘ 2)),
      area (PolygonClass.disc L j B) = Real.pi *
        (complexLineSectionWinding
          (determinantSquareSectionPairMap (P := TopPair.ofSubset (L j)) (C := C)
            (sec j) (hsec j) (hnonzero j)) B : ℝ))
    (B : (PolygonClass.boundary L).ker) :
    area B.val = Real.pi * (closedDeterminantMaslov C L sec hsec hnonzero B : ℝ) := by
  classical
  obtain ⟨a, ha⟩ := StripCompactness.exists_disc_sum_of_boundary_eq_zero L j₀ hX
    B.val B.property
  let d (j : ι) : (PolygonClass.boundary L).ker :=
    ⟨PolygonClass.disc L j (a j), PolygonClass.boundary_disc L j (a j)⟩
  have hB : B = ∑ j, d j := Subtype.ext (by simpa only [Submodule.coe_sum] using ha)
  rw [hB, Submodule.coe_sum, map_sum, map_sum, Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [d, closedDeterminantMaslov_disc] using hmono j (a j)

/-- Classes with identical labelled end chains satisfy the affine area
formula with the canonical integer of their closed difference. -/
theorem area_sub_eq_pi_mul_closedDeterminantMaslov
    (area : PolygonClass X L →+ ℝ)
    (hmono : ∀ j (B : ↥((TopPair.ofSubset (L j)).singularHomology Zₘ 2)),
      area (PolygonClass.disc L j B) = Real.pi *
        (complexLineSectionWinding
          (determinantSquareSectionPairMap (P := TopPair.ofSubset (L j)) (C := C)
            (sec j) (hsec j) (hnonzero j)) B : ℝ))
    (B D : PolygonClass X L)
    (hBD : PolygonClass.boundary L B = PolygonClass.boundary L D) :
    area B - area D = Real.pi *
      (closedDeterminantMaslov C L sec hsec hnonzero
        ⟨B - D, by
          change PolygonClass.boundary L (B - D) = 0
          rw [map_sub, hBD, sub_self]⟩ : ℝ) := by
  rw [← map_sub]
  exact area_eq_pi_mul_closedDeterminantMaslov C L sec hsec hnonzero j₀ hX
    area hmono ⟨B - D, by
      change PolygonClass.boundary L (B - D) = 0
      rw [map_sub, hBD, sub_self]⟩

end JainFirst
