module

public import JainFirst.DeterminantSquareDisk
public import JainFirst.RelativeLineWindingNaturality
public import JainFirst.LabelledDeterminantMaslov
import all JainFirst.RelativeEulerClass
import all JainFirst.RelativeLineWinding
import all JainFirst.DeterminantSquareSection

/-!
# Independence of the positive determinant representative

Two continuous sections with boundary values in the same determinant rays
have the same relative winding. Their straight-line homotopy stays in those
convex rays on the boundary, even when either section vanishes in the interior.
-/

public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Set TauCeti
open scoped unitInterval

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {P : TopPair.{0}} {ι : Type} (C : VectorBundleCore ℂ P.fst ℂ ι)
  (s t : ∀ x, C.Fiber x)
  (hs : Continuous fun x ↦ (⟨x, s x⟩ : C.TotalSpace))
  (ht : Continuous fun x ↦ (⟨x, t x⟩ : C.TotalSpace))
  (hsnz : ∀ x : P.snd, s (P.map x) ≠ 0)
  (htnz : ∀ x : P.snd, t (P.map x) ≠ 0)

local instance : VectorBundle ℝ ℂ C.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ C.Fiber

/-- Linear interpolation between actual line sections is a homotopy of
Thom pair maps whenever the interpolation stays nonzero on the boundary. -/
def determinantSectionLinearHomotopy
    (hnz : ∀ (u : I) (x : P.snd),
      (1 - (u : ℝ)) • s (P.map x) + (u : ℝ) • t (P.map x) ≠ 0) :
    TopPair.Homotopy (determinantSquareSectionPairMap (P := P) s hs hsnz)
      (determinantSquareSectionPairMap (P := P) t ht htnz) := by
  let H := sectionLinearHomotopy hs ht
  have hb (p : I × P.snd) : H (p.1, P.map p.2) ∈ zeroSectionCompl ℂ C.Fiber :=
    mem_zeroSectionCompl.mpr (hnz p.1 p.2)
  have h₀ (x : P.fst) : H (0, x) =
      TopPair.Hom.fst (determinantSquareSectionPairMap (P := P) s hs hsnz) x := by
    rw [determinantSquareSectionPairMap_fst_apply]
    exact H.apply_zero x
  have h₁ (x : P.fst) : H (1, x) =
      TopPair.Hom.fst (determinantSquareSectionPairMap (P := P) t ht htnz) x := by
    rw [determinantSquareSectionPairMap_fst_apply]
    exact H.apply_one x
  exact {
    fst := ⟨H.toContinuousMap, h₀, h₁⟩
    snd := ⟨⟨fun p ↦ ⟨H (p.1, P.map p.2), hb p⟩,
      (H.continuous.comp
        (continuous_fst.prodMk (P.map.hom.continuous.comp continuous_snd))).subtype_mk _⟩,
      fun x ↦ Subtype.ext ((h₀ (P.map x)).trans (TopPair.Hom.w_apply _ x).symm),
      fun x ↦ Subtype.ext ((h₁ (P.map x)).trans (TopPair.Hom.w_apply _ x).symm)⟩ }

/-- Boundary values in a common convex set avoiding zero give the same
relative integer pairing, independently of the interior extensions. -/
theorem complexLineSectionWinding_eq_of_boundaryConvex
    (R : P.snd → Set ℂ) (hR : ∀ x, Convex ℝ (R x)) (hzero : ∀ x, (0 : ℂ) ∉ R x)
    (hsR : ∀ x, (s (P.map x) : ℂ) ∈ R x) (htR : ∀ x, (t (P.map x) : ℂ) ∈ R x) :
    complexLineSectionWinding (determinantSquareSectionPairMap (P := P) s hs hsnz) =
      complexLineSectionWinding (determinantSquareSectionPairMap (P := P) t ht htnz) := by
  have hnz (u : I) (x : P.snd) :
      (1 - (u : ℝ)) • s (P.map x) + (u : ℝ) • t (P.map x) ≠ 0 := by
    have hmem := hR x (hsR x) (htR x) (sub_nonneg.mpr u.property.2) u.property.1
      (sub_add_cancel 1 (u : ℝ))
    intro heq
    rw [heq] at hmem
    exact hzero x hmem
  have H := determinantSectionLinearHomotopy C s t hs ht hsnz htnz hnz
  unfold complexLineSectionWinding
  rw [H.congr_singularHomologyMap Zₘ 2]

/-- The positive squared-determinant ray is convex. -/
theorem determinantSquareRay_convex {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {L₀ L : Submodule ℝ F}
    (h₀ : IsComplexRealForm L₀) (hL : IsComplexRealForm L) :
    Convex ℝ (determinantSquareRay h₀ hL) :=
  (convex_Ioi (0 : ℝ)).is_linear_image
    (LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (h₀.maslovPhase hL)).isLinear

/-- Two actual sections in the same tangent determinant rays define the
same relative winding, even if they are different positive representatives. -/
theorem complexLineSectionWinding_eq_of_determinantRays
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {L₀ : Submodule ℝ F} (h₀ : IsComplexRealForm L₀)
    (L : P.snd → Submodule ℝ F) (hL : ∀ x, IsComplexRealForm (L x))
    (hsR : ∀ x, (s (P.map x) : ℂ) ∈ determinantSquareRay h₀ (hL x))
    (htR : ∀ x, (t (P.map x) : ℂ) ∈ determinantSquareRay h₀ (hL x)) :
    complexLineSectionWinding (determinantSquareSectionPairMap (P := P) s hs hsnz) =
      complexLineSectionWinding (determinantSquareSectionPairMap (P := P) t ht htnz) := by
  apply complexLineSectionWinding_eq_of_boundaryConvex C s t hs ht hsnz htnz
    (fun x ↦ determinantSquareRay h₀ (hL x))
    (fun x ↦ determinantSquareRay_convex h₀ (hL x)) _ hsR htR
  intro x hx
  exact ne_zero_of_mem_determinantSquareRay hx rfl

/-- Over an ambient space with vanishing first homology, the canonical
closed labelled integer is independent of the positive representatives
of all the tangent determinant rays. -/
theorem closedDeterminantMaslov_eq_of_determinantRays
    {X : TopCat.{0}} {κ j F : Type} [Fintype j]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (D : VectorBundleCore ℂ X ℂ κ) (labels : j → Set X)
    (sec₀ sec₁ : j → ∀ x : X, D.Fiber x)
    (hsec₀ : ∀ a, Continuous fun x ↦ (⟨x, sec₀ a x⟩ : D.TotalSpace))
    (hsec₁ : ∀ a, Continuous fun x ↦ (⟨x, sec₁ a x⟩ : D.TotalSpace))
    (hsec₀nz : ∀ a, ∀ x : labels a, sec₀ a x.val ≠ 0)
    (hsec₁nz : ∀ a, ∀ x : labels a, sec₁ a x.val ≠ 0)
    {L₀ : Submodule ℝ F} (h₀ : IsComplexRealForm L₀)
    (planes : (a : j) → labels a → Submodule ℝ F)
    (hplanes : ∀ a x, IsComplexRealForm (planes a x))
    (hsec₀ray : ∀ (a : j) (x : labels a),
      (sec₀ a x.val : ℂ) ∈ determinantSquareRay h₀ (hplanes a x))
    (hsec₁ray : ∀ (a : j) (x : labels a),
      (sec₁ a x.val : ℂ) ∈ determinantSquareRay h₀ (hplanes a x))
    (a₀ : j) (hX : (SSet.chainComplex (TopCat.toSSet.obj X) Zₘ).ExactAt 1) :
    closedDeterminantMaslov D labels sec₀ hsec₀ hsec₀nz =
      closedDeterminantMaslov D labels sec₁ hsec₁ hsec₁nz := by
  apply StripCompactness.closedLabelledHom_ext_of_disc labels a₀ hX
  intro a B
  rw [closedDeterminantMaslov_disc, closedDeterminantMaslov_disc]
  exact ConcreteCategory.congr_hom
    (complexLineSectionWinding_eq_of_determinantRays (P := TopPair.ofSubset (labels a))
      D (sec₀ a) (sec₁ a)
      (hsec₀ a) (hsec₁ a) (hsec₀nz a) (hsec₁nz a) h₀ (planes a) (hplanes a) (hsec₀ray a) (hsec₁ray a)) B

end JainFirst
