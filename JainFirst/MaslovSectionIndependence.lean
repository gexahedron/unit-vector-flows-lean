module

public import JainFirst.SphereProductMaslovSections
import all JainFirst.SphereProductMaslovSections
import all JainFirst.RelativeLineWinding
import all JainFirst.DeterminantSquareSection
import TauCeti.Topology.VectorBundle.Section
import TauCeti.Topology.VectorBundle.Smul

/-!
# Independence of the relative Maslov homomorphisms from the chosen section

The relative Maslov homomorphisms of the trine and of the antidiagonal are defined from a
section of the squared determinant line chosen by `Classical.choose`. Two continuous sections
whose values on the subspace lie in a common convex set avoiding zero are joined by the
straight-line homotopy, which stays nonzero on the subspace. It is a homotopy of maps of pairs
into the Thom pair, so both sections have the same winding pairing. In particular every
continuous section in the positive determinant rays computes the relative Maslov homomorphism.
-/

public noncomputable section

open Bundle CategoryTheory Set TauCeti
open scoped unitInterval

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {P : TopPair.{0}} {ι : Type} {C : VectorBundleCore ℂ P.fst ℂ ι}

/-- The straight-line homotopy between two continuous sections of a complex line. -/
private def lineSectionHomotopy (sec₁ sec₂ : ∀ x, C.Fiber x)
    (hsec₁ : Continuous (fun x => TotalSpace.mk' ℂ x (sec₁ x)))
    (hsec₂ : Continuous (fun x => TotalSpace.mk' ℂ x (sec₂ x))) :
    ContinuousMap.Homotopy (⟨_, hsec₁⟩ : C(P.fst, C.TotalSpace)) ⟨_, hsec₂⟩ where
  toFun p := TotalSpace.mk' ℂ p.2
    ((((1 - (p.1 : ℝ) : ℝ) : ℂ) • sec₁ p.2) + (((p.1 : ℝ) : ℂ) • sec₂ p.2))
  continuous_toFun := by
    have h : Continuous (fun p : I × P.fst ↦ (((p.1 : ℝ)) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
    have h' : Continuous (fun p : I × P.fst ↦ (((1 - (p.1 : ℝ) : ℝ)) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
    exact (h'.smul_totalSpace (hsec₁.comp continuous_snd)).add_totalSpace ℂ
      (h.smul_totalSpace (hsec₂.comp continuous_snd))
  map_zero_left x := by simp
  map_one_left x := by simp

/-- **Section independence of the winding pairing.** Two continuous sections of a complex line
whose straight-line combinations never vanish on the subspace induce the same relative winding
pairing. -/
theorem complexLineSectionWinding_determinantSquareSectionPairMap_eq_of_segment
    (sec₁ sec₂ : ∀ x, C.Fiber x)
    (hsec₁ : Continuous (fun x => TotalSpace.mk' ℂ x (sec₁ x)))
    (hsec₂ : Continuous (fun x => TotalSpace.mk' ℂ x (sec₂ x)))
    (hnz₁ : ∀ x : P.snd, sec₁ (P.map x) ≠ 0) (hnz₂ : ∀ x : P.snd, sec₂ (P.map x) ≠ 0)
    (hseg : ∀ (x : P.snd) (t : I),
      (1 - (t : ℝ)) • (sec₁ (P.map x) : ℂ) + (t : ℝ) • (sec₂ (P.map x) : ℂ) ≠ 0) :
    complexLineSectionWinding (E := C.Fiber) (determinantSquareSectionPairMap sec₁ hsec₁ hnz₁) =
      complexLineSectionWinding (E := C.Fiber)
        (determinantSquareSectionPairMap sec₂ hsec₂ hnz₂) := by
  let H := lineSectionHomotopy sec₁ sec₂ hsec₁ hsec₂
  have hH (t : I) (x : P.snd) :
      H (t, P.map x) ∈ zeroSectionCompl ℂ C.Fiber := by
    apply mem_zeroSectionCompl.2
    change (((1 - (t : ℝ) : ℝ) : ℂ) • (sec₁ (P.map x) : ℂ)) +
      (((t : ℝ) : ℂ) • (sec₂ (P.map x) : ℂ)) ≠ 0
    simpa only [Complex.coe_smul] using hseg x t
  let Hpair : TopPair.Homotopy (determinantSquareSectionPairMap sec₁ hsec₁ hnz₁)
      (determinantSquareSectionPairMap sec₂ hsec₂ hnz₂) :=
    { fst := H
      snd :=
        { toFun := fun p => ⟨H (p.1, P.map p.2), hH p.1 p.2⟩
          continuous_toFun := by
            refine Continuous.subtype_mk ?_ _
            exact H.continuous.comp (continuous_fst.prodMk
              (P.map.hom.continuous.comp continuous_snd))
          map_zero_left := fun x => Subtype.ext (H.apply_zero (P.map x))
          map_one_left := fun x => Subtype.ext (H.apply_one (P.map x)) }
      w := by ext; rfl }
  rw [complexLineSectionWinding, complexLineSectionWinding,
    Hpair.congr_singularHomologyMap Zₘ 2]

/-- Two continuous sections of a complex line with values on the subspace in a common convex set
avoiding zero induce the same relative winding pairing. -/
theorem complexLineSectionWinding_determinantSquareSectionPairMap_eq_of_convex
    (K : P.snd → Set ℂ) (hK : ∀ x, Convex ℝ (K x)) (hK₀ : ∀ x, (0 : ℂ) ∉ K x)
    (sec₁ sec₂ : ∀ x, C.Fiber x)
    (hsec₁ : Continuous (fun x => TotalSpace.mk' ℂ x (sec₁ x)))
    (hsec₂ : Continuous (fun x => TotalSpace.mk' ℂ x (sec₂ x)))
    (hnz₁ : ∀ x : P.snd, sec₁ (P.map x) ≠ 0) (hnz₂ : ∀ x : P.snd, sec₂ (P.map x) ≠ 0)
    (hmem₁ : ∀ x : P.snd, (sec₁ (P.map x) : ℂ) ∈ K x)
    (hmem₂ : ∀ x : P.snd, (sec₂ (P.map x) : ℂ) ∈ K x) :
    complexLineSectionWinding (E := C.Fiber) (determinantSquareSectionPairMap sec₁ hsec₁ hnz₁) =
      complexLineSectionWinding (E := C.Fiber)
        (determinantSquareSectionPairMap sec₂ hsec₂ hnz₂) := by
  refine complexLineSectionWinding_determinantSquareSectionPairMap_eq_of_segment
    sec₁ sec₂ hsec₁ hsec₂ hnz₁ hnz₂ fun x t h => hK₀ x ?_
  rw [← h]
  exact hK x (hmem₁ x) (hmem₂ x) (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))

/-- The squared determinant rays are convex. -/
theorem convex_determinantSquareRay {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {L₀ L : Submodule ℝ F} (h₀ : IsComplexRealForm L₀) (h : IsComplexRealForm L) :
    Convex ℝ (determinantSquareRay h₀ h) := by
  unfold determinantSquareRay
  exact (convex_Ioi (0 : ℝ)).is_linear_image (LinearMap.smulRight
    (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (h₀.maslovPhase h)).isLinear

/-- Every continuous section of the trine squared determinant line lying in the positive
determinant rays along the trine computes the relative Maslov homomorphism. -/
theorem complexLineSectionWinding_trine_eq_trineRelativeMaslov
    (sec : ∀ p : TrineProduct, trineDeterminantSquareCore.Fiber p)
    (hsec : Continuous (fun p => (⟨p, sec p⟩ : trineDeterminantSquareCore.TotalSpace)))
    (hray : ∀ x : TrineLevel, (sec x.val : ℂ) ∈ determinantSquareRay trineDeterminantReference
      (trineRiemannTangentPlane_isComplexRealForm x)) :
    complexLineSectionWinding (E := trineDeterminantSquareCore.Fiber)
      (determinantSquareSectionPairMap (C := trineDeterminantSquareCore) sec hsec
        (fun x => ne_zero_of_mem_determinantSquareRay (hray x))) =
      trineRelativeMaslov :=
  complexLineSectionWinding_determinantSquareSectionPairMap_eq_of_convex
    (fun x : trinePair.snd => determinantSquareRay trineDeterminantReference
      (trineRiemannTangentPlane_isComplexRealForm x))
    (fun _ => convex_determinantSquareRay _ _)
    (fun _ h => ne_zero_of_mem_determinantSquareRay h rfl) _ _ _ _ _ _ (fun x => hray x)
    (fun x => exists_trineDeterminantSquareSection.choose_spec.2 x)

/-- Every continuous section of the antidiagonal squared determinant line lying in the positive
determinant rays along the antidiagonal computes the relative Maslov homomorphism. -/
theorem complexLineSectionWinding_antidiagonal_eq_antidiagonalRelativeMaslov
    (sec : ∀ p : UnitSphere × UnitSphere, antidiagonalDeterminantSquareCore.Fiber p)
    (hsec : Continuous
      (fun p => (⟨p, sec p⟩ : antidiagonalDeterminantSquareCore.TotalSpace)))
    (hray : ∀ x : UnitSphere, (sec (x, -x) : ℂ) ∈ determinantSquareRay
      isMaximalTotallyReal_antidiagonalChartPlane
      (antidiagonalRiemannTangentPlane_isComplexRealForm x)) :
    complexLineSectionWinding (E := antidiagonalDeterminantSquareCore.Fiber)
      (determinantSquareSectionPairMap (C := antidiagonalDeterminantSquareCore) sec hsec
        (fun x => ne_zero_of_mem_determinantSquareRay (hray x))) =
      antidiagonalRelativeMaslov :=
  complexLineSectionWinding_determinantSquareSectionPairMap_eq_of_convex
    (fun x : antidiagonalPair.snd => determinantSquareRay
      isMaximalTotallyReal_antidiagonalChartPlane
      (antidiagonalRiemannTangentPlane_isComplexRealForm x))
    (fun _ => convex_determinantSquareRay _ _)
    (fun _ h => ne_zero_of_mem_determinantSquareRay h rfl) _ _ _ _ _ _ (fun x => hray x)
    (fun x => exists_antidiagonalDeterminantSquareSection.choose_spec.2 x)

end JainFirst
