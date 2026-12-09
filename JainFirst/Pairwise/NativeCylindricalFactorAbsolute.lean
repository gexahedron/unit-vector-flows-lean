module

public import JainFirst.Pairwise.ActualDeterminantAbsoluteAgreement
public import JainFirst.RelativeAreaValues
import all JainFirst.RelativeAreaValues
import all JainFirst.RelativeArea

/-!
# Absolute integration and doubled lifts for the cylindrical factors

Relative integration of the same ambient closed form agrees on absolute
classes, independently of the boundary parametrization or its support atlas.
Consequently, when twice every relative class lifts to the ambient, the
ambient area--determinant identity determines the full relative identity.
The statements concern the actual integration and positive Thom winding;
no integer grading is substituted for the determinant section.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory HomologicalComplex Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalFactor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

section AbsoluteArea

variable {E H E₀ H₀ E₁ H₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H] [TopologicalSpace H₀] [TopologicalSpace H₁]
  {I : ModelWithCorners ℝ E H} {I₀ : ModelWithCorners ℝ E₀ H₀}
  {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M L₀ L₁ : Type}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold I ∞ M]
  [TopologicalSpace L₀] [ChartedSpace H₀ L₀] [T2Space L₀] [SigmaCompactSpace L₀]
  [IsManifold I₀ ∞ L₀]
  [TopologicalSpace L₁] [ChartedSpace H₁ L₁] [T2Space L₁] [SigmaCompactSpace L₁]
  [IsManifold I₁ ∞ L₁]

/-- Restriction of relative integration to ambient homology depends only on
the original closed form, including when the two supports use different
smooth atlases and parametrizations. -/
theorem relativeArea_absolute_agreement {n : ℕ}
    {i₀ : L₀ → M} (h₀ : ContMDiff I₀ I ∞ i₀) (he₀ : Topology.IsEmbedding i₀)
    {i₁ : L₁ → M} (h₁ : ContMDiff I₁ I ∞ i₁) (he₁ : Topology.IsEmbedding i₁)
    (form : SmoothForm I M ℝ n) (hform : mextDeriv form.val = 0)
    (hv₀ : mpullback I₀ I i₀ form.val = 0) (hv₁ : mpullback I₁ I i₁ form.val = 0)
    (a : ↥((TopCat.toSSet.obj (TopCat.of M)).homology Zₘ n)) :
    relativeArea h₀ he₀ form hform hv₀
        ((TopPair.of (TopCat.ofHom ⟨i₀, h₀.continuous⟩) he₀).singularHomologyπ Zₘ n a) =
      relativeArea h₁ he₁ form hform hv₁
        ((TopPair.of (TopCat.ofHom ⟨i₁, h₁.continuous⟩) he₁).singularHomologyπ Zₘ n a) := by
  obtain ⟨b, rfl⟩ := (smoothSingularHomologyIso I M Zₘ n).toLinearEquiv.surjective a
  obtain ⟨z, rfl⟩ := ((smoothSingularSubcomplex I M : SSet).chainComplex Zₘ).moduleCat_homologyπ_surjective n b
  have hleft := relativeArea_singularHomologyπ_map_of_smooth_cycle h₀ he₀ form hform hv₀
    (g := id) contMDiff_id z
  have hright := relativeArea_singularHomologyπ_map_of_smooth_cycle h₁ he₁ form hform hv₁
    (g := id) contMDiff_id z
  have hid : (⟨id, (contMDiff_id (I := I) (n := ∞)).continuous⟩ : C(M, M)) = ContinuousMap.id M := rfl
  rw [hid, ContinuousMap.singularHomologyMap_id] at hleft hright
  exact hleft.trans hright.symm

end AbsoluteArea

section DoubledLift

variable {X : TopCat.{0}} {κ : Type} (C : VectorBundleCore ℂ X ℂ κ) (L : Set X)

/-- The actual area and determinant winding agree on every relative class
once they agree on ambient classes and twice every relative class lifts.
The factor two is cancelled over `ℝ`; no torsion class is discarded. -/
theorem area_eq_pi_winding_of_double_lifts
    (area : (TopPair.ofSubset L).singularHomology Zₘ 2 ⟶ ModuleCat.of ℤ ℝ)
    (sec : ∀ x : X, C.Fiber x)
    (hsec : Continuous fun x ↦ (⟨x, sec x⟩ : C.TotalSpace))
    (hnz : ∀ x : L, sec x.val ≠ 0)
    (hlift : ∀ b : ↥((TopPair.ofSubset L).singularHomology Zₘ 2),
      ∃ a : ↥((TopCat.toSSet.obj X).homology Zₘ 2),
        (TopPair.ofSubset L).singularHomologyπ Zₘ 2 a = (2 : ℕ) • b)
    (hambient : ∀ a : ↥((TopCat.toSSet.obj X).homology Zₘ 2),
      area ((TopPair.ofSubset L).singularHomologyπ Zₘ 2 a) = Real.pi *
        (complexLineSectionWinding (determinantSquareSectionPairMap (P := TopPair.ofSubset L)
          (C := C) sec hsec hnz)
          ((TopPair.ofSubset L).singularHomologyπ Zₘ 2 a) : ℝ))
    (b : ↥((TopPair.ofSubset L).singularHomology Zₘ 2)) :
    area b = Real.pi * (complexLineSectionWinding
      (determinantSquareSectionPairMap (P := TopPair.ofSubset L) (C := C) sec hsec hnz) b : ℝ) := by
  obtain ⟨a, ha⟩ := hlift b
  have h := hambient a
  rw [ha, map_nsmul, map_nsmul] at h
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at h
  push_cast at h
  nlinarith

end DoubledLift

end JainFirst.Pairwise.NativeCylindricalFactor
