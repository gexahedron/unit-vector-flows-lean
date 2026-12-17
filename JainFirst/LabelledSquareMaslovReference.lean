module

public import JainFirst.LabelledSquareMaslovEvaluation
import all JainFirst.Native.StripAnalysis.StripComplexFrameWinding

/-!
# Independent reference real forms in the relative square formula

A fixed change of reference real form multiplies every boundary phase by the
same unit complex number. It cancels from the relative four-edge quotient.
Consequently the model used by the analytic operator need not be normalized
to the reference used to construct the tangent determinant sections.
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory TauCeti
open JainFirst.Native.StripAnalysis
open scoped unitInterval

namespace JainFirst

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

local notation "Square" => I × I
local notation "Q" => squareBoundaryPair

/-- The constant phase of one reference real form relative to another. -/
def complexRealFormReferencePhase {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {L₀ R : Submodule ℝ F} (h₀ : IsComplexRealForm L₀) (hR : IsComplexRealForm R) : Circle :=
  ⟨h₀.maslovPhase hR, mem_sphere_zero_iff_norm.mpr (h₀.norm_maslovPhase hR)⟩

/-- A boundary frame referred to a different fixed real form changes the
scalar phase by the same constant on every edge. -/
theorem determinantSquareCoefficientPhase_eq_reference_mul_frame
    {X : TopCat.{0}} {κ F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] (C : VectorBundleCore ℂ X F κ) (u : C(Square, X))
    (φ : Square → F ≃L[ℂ] F)
    (hφ : Continuous fun q : Square × F ↦ (⟨u q.1, φ q.1 q.2⟩ : C.TotalSpace))
    (s : Q ⟶ thomPair ℂ (squaredDeterminantCore C).Fiber)
    (hproj : ∀ q, (TopPair.Hom.fst s q).proj = u q)
    {L₀ R L : Submodule ℝ F} (h₀ : IsComplexRealForm L₀)
    (hR : IsComplexRealForm R) (hL : IsComplexRealForm L)
    (A : F ≃L[ℂ] F) (q : (Q).snd)
    (hplanes : (R.map (A.toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
      ((φ ((Q).map q)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = L)
    (hray : (TopPair.Hom.fst s ((Q).map q)).2 ∈ determinantSquareRay h₀ hL) :
    scalarSquareBoundaryPhase
      (lineFrameCoefficientPairMap (squaredDeterminantCore C) s
        (squaredDeterminantFrame C u φ hφ) (squaredDeterminantFrameVector_ne_zero C u φ)
        hproj) q = complexRealFormReferencePhase h₀ hR * complexFrameSquaredPhase A := by
  apply Circle.ext
  rw [determinantSquareCoefficientPhase_eq_maslovPhase C u φ hφ s hproj h₀
    (hR.map_linearEquiv A.toLinearEquiv) hL q hplanes hray]
  rw [Circle.coe_mul, coe_complexFrameSquaredPhase]
  change h₀.maslovPhase (hR.map_linearEquiv A.toLinearEquiv) =
    h₀.maslovPhase hR * _
  rw [← h₀.maslovPhase_mul_maslovPhase hR (hR.map_linearEquiv A.toLinearEquiv),
    hR.maslovPhase_map]

variable {X : TopCat.{0}} {ι κ F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] (C : VectorBundleCore ℂ X F κ) (L : ι → Set X)
  (sec : ι → ∀ x : X, (squaredDeterminantCore C).Fiber x)
  (P : (j : ι) → L j → Submodule ℝ F)
  (hP : ∀ j x, IsComplexRealForm (P j x))
  {L₀ R : Submodule ℝ F} (h₀ : IsComplexRealForm L₀) (hR : IsComplexRealForm R)
  (hray : ∀ j (x : L j), sec j x.val ∈ determinantSquareRay h₀ (hP j x))

include hray hR in
/-- On an actual labelled horizontal edge, the coordinate phase in an
extending ambient frame is determined by the actual boundary plane. -/
theorem horizontalDeterminantCoefficientPhase_with_reference
    (U : C(Square, X)) (φ : Square → F ≃L[ℂ] F)
    (hφ : Continuous fun q : Square × F ↦ (⟨U q.1, φ q.1 q.2⟩ : C.TotalSpace))
    (f : Q ⟶ thomPair ℂ (squaredDeterminantCore C).Fiber)
    (hproj : ∀ q, (TopPair.Hom.fst f q).proj = U q)
    (j : ι) (t : I) (ht : t = 0 ∨ t = 1) (hside : ∀ s, U (s, t) ∈ L j)
    (hsection : ∀ s, TopPair.Hom.fst f (s, t) =
      (⟨U (s, t), sec j (U (s, t))⟩ : (squaredDeterminantCore C).TotalSpace))
    (A : I → F ≃L[ℂ] F)
    (hplanes : ∀ s, (R.map ((A s).toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
      ((φ (s, t)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = P j ⟨U (s, t), hside s⟩)
    (s : I) :
    scalarSquareBoundaryPhase
      (lineFrameCoefficientPairMap (squaredDeterminantCore C) f
        (squaredDeterminantFrame C U φ hφ) (squaredDeterminantFrameVector_ne_zero C U φ)
        hproj) (squareBoundaryHorizontal t ht s) = complexRealFormReferencePhase h₀ hR * complexFrameSquaredPhase (A s) := by
  apply determinantSquareCoefficientPhase_eq_reference_mul_frame C U φ hφ f hproj h₀ hR
    (hP j ⟨U (s, t), hside s⟩) (A s) (squareBoundaryHorizontal t ht s) (hplanes s)
  have hs : ((TopPair.Hom.fst f (s, t)).2 : ℂ) = sec j (U (s, t)) :=
    congrArg (fun z : (squaredDeterminantCore C).TotalSpace ↦ (z.2 : ℂ)) (hsection s)
  change ((TopPair.Hom.fst f (s, t)).2 : ℂ) ∈ determinantSquareRay h₀ (hP j ⟨U (s, t), hside s⟩)
  rw [hs]
  exact hray j ⟨U (s, t), hside s⟩

variable (hsec : ∀ j, Continuous fun x ↦
    (⟨x, sec j x⟩ : (squaredDeterminantCore C).TotalSpace))
  (hnonzero : ∀ j, ∀ x : L j, sec j x.val ≠ 0)

include hray hR in
/-- The canonical closed labelled integer of the actual square difference
is the full integer degree of the actual boundary-frame loop. Every scalar
phase identity is proved from the plane equalities and tangent-section rays;
the relative square sections are constructed from the boundary data. -/
theorem closedLabelledThomWinding_eq_relativeComplexFrameDegree_with_reference (a b : ι)
    (U V : C(Square, X))
    (hU₀ : ∀ s, U (s, 0) ∈ L a) (hU₁ : ∀ s, U (s, 1) ∈ L b)
    (hV₀ : ∀ s, V (s, 0) ∈ L a) (hV₁ : ∀ s, V (s, 1) ∈ L b)
    (hleft : ∀ t, U (0, t) = V (0, t)) (hright : ∀ t, U (1, t) = V (1, t))
    (φ ψ : Square → F ≃L[ℂ] F)
    (hφ : Continuous fun q : Square × F ↦ (⟨U q.1, φ q.1 q.2⟩ : C.TotalSpace))
    (hψ : Continuous fun q : Square × F ↦ (⟨V q.1, ψ q.1 q.2⟩ : C.TotalSpace))
    (hframeLeft : ∀ t, squaredDeterminantFrame C U φ hφ (0, t) =
      squaredDeterminantFrame C V ψ hψ (0, t))
    (hframeRight : ∀ t, squaredDeterminantFrame C U φ hφ (1, t) =
      squaredDeterminantFrame C V ψ hψ (1, t))
    (A B : Bool → I → F ≃L[ℂ] F)
    (Γ : Path (1 : Circle) 1) (hΓ : ∀ s, Γ s = relativeComplexFramePhase A B s)
    (hA₀ : ∀ s, (R.map ((A false s).toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
      ((φ (s, 0)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = P a ⟨U (s, 0), hU₀ s⟩)
    (hA₁ : ∀ s, (R.map ((A true s).toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
      ((φ (s, 1)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = P b ⟨U (s, 1), hU₁ s⟩)
    (hB₀ : ∀ s, (R.map ((B false s).toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
      ((ψ (s, 0)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = P a ⟨V (s, 0), hV₀ s⟩)
    (hB₁ : ∀ s, (R.map ((B true s).toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
      ((ψ (s, 1)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = P b ⟨V (s, 1), hV₁ s⟩) :
    closedLabelledThomWinding L (squaredDeterminantCore C) sec hsec hnonzero
        (closedSignedSquareDifference L a b U V hU₀ hU₁ hV₀ hV₁ hleft hright) =
      Circle.degree Γ := by
  let v := squaredDeterminantFrame C U φ hφ
  let w := squaredDeterminantFrame C V ψ hψ
  have hv : ∀ q, (v q).2 ≠ 0 := squaredDeterminantFrameVector_ne_zero C U φ
  have hw : ∀ q, (w q).2 ≠ 0 := squaredDeterminantFrameVector_ne_zero C V ψ
  obtain ⟨f, g, hpf, hpg, hf₀, hf₁, hg₀, hg₁, hfl, hfr⟩ :=
    exists_labelledSquarePairMaps (squaredDeterminantCore C) L sec hsec hnonzero a b
      U V hU₀ hU₁ hV₀ hV₁ v w hv hw (fun _ ↦ rfl) (fun _ ↦ rfl)
      hframeLeft hframeRight
  have he := closedLabelledThomWinding_framedSquare_difference (squaredDeterminantCore C)
    L sec hsec hnonzero a b U V hU₀ hU₁ hV₀ hV₁ hleft hright
    f g hpf hpg hf₀ hf₁ hg₀ hg₁ hfl hfr v w hv hw
    (fun _ ↦ rfl) (fun _ ↦ rfl) hframeLeft hframeRight
  refine he.trans ?_
  apply Circle.degree_congr
  intro s
  rw [framedSquareRelativeLoop_apply]
  rw [horizontalDeterminantCoefficientPhase_with_reference C L sec P hP h₀ hR hray U φ hφ f hpf a 0
      (Or.inl rfl) hU₀ hf₀ (A false) hA₀ s,
    horizontalDeterminantCoefficientPhase_with_reference C L sec P hP h₀ hR hray U φ hφ f hpf b 1
      (Or.inr rfl) hU₁ hf₁ (A true) hA₁ s,
    horizontalDeterminantCoefficientPhase_with_reference C L sec P hP h₀ hR hray V ψ hψ g hpg a 0
      (Or.inl rfl) hV₀ hg₀ (B false) hB₀ s,
    horizontalDeterminantCoefficientPhase_with_reference C L sec P hP h₀ hR hray V ψ hψ g hpg b 1
      (Or.inr rfl) hV₁ hg₁ (B true) hB₁ s]
  rw [hΓ]
  simp [relativeComplexFramePhase, div_eq_mul_inv, mul_assoc, mul_left_comm]

end JainFirst
