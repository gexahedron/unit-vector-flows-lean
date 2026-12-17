module

public import JainFirst.LabelledSquareSectionMaps
public import JainFirst.SquareDeterminantPhase
import all JainFirst.Native.StripAnalysis.StripComplexFrameWinding

/-!
# The canonical labelled integer and actual boundary-plane winding

Two squares with common end maps, compatible extending ambient frames, and
the prescribed tangent determinant sections have canonical labelled winding
equal to the degree of their actual relative complex boundary-frame loop.
The relative square sections and all four scalar phase identities are
constructed from these geometric data.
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

variable {X : TopCat.{0}} {ι κ F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] (C : VectorBundleCore ℂ X F κ) (L : ι → Set X)
  (sec : ι → ∀ x : X, (squaredDeterminantCore C).Fiber x)
  (P : (j : ι) → L j → Submodule ℝ F)
  (hP : ∀ j x, IsComplexRealForm (P j x))
  {L₀ : Submodule ℝ F} (h₀ : IsComplexRealForm L₀)
  (hray : ∀ j (x : L j), sec j x.val ∈ determinantSquareRay h₀ (hP j x))

include hray in
/-- On an actual labelled horizontal edge, the coordinate phase in an
extending ambient frame is determined by the actual boundary plane. -/
theorem horizontalDeterminantCoefficientPhase
    (U : C(Square, X)) (φ : Square → F ≃L[ℂ] F)
    (hφ : Continuous fun q : Square × F ↦ (⟨U q.1, φ q.1 q.2⟩ : C.TotalSpace))
    (f : Q ⟶ thomPair ℂ (squaredDeterminantCore C).Fiber)
    (hproj : ∀ q, (TopPair.Hom.fst f q).proj = U q)
    (j : ι) (t : I) (ht : t = 0 ∨ t = 1) (hside : ∀ s, U (s, t) ∈ L j)
    (hsection : ∀ s, TopPair.Hom.fst f (s, t) =
      (⟨U (s, t), sec j (U (s, t))⟩ : (squaredDeterminantCore C).TotalSpace))
    (A : I → F ≃L[ℂ] F)
    (hplanes : ∀ s, (L₀.map ((A s).toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
      ((φ (s, t)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = P j ⟨U (s, t), hside s⟩)
    (s : I) :
    scalarSquareBoundaryPhase
      (lineFrameCoefficientPairMap (squaredDeterminantCore C) f
        (squaredDeterminantFrame C U φ hφ) (squaredDeterminantFrameVector_ne_zero C U φ)
        hproj) (squareBoundaryHorizontal t ht s) = complexFrameSquaredPhase (A s) := by
  apply determinantSquareCoefficientPhase_eq_complexFrameSquaredPhase C U φ hφ f hproj h₀
    (hP j ⟨U (s, t), hside s⟩) (A s) (squareBoundaryHorizontal t ht s) (hplanes s)
  have hs : ((TopPair.Hom.fst f (s, t)).2 : ℂ) = sec j (U (s, t)) :=
    congrArg (fun z : (squaredDeterminantCore C).TotalSpace ↦ (z.2 : ℂ)) (hsection s)
  change ((TopPair.Hom.fst f (s, t)).2 : ℂ) ∈ determinantSquareRay h₀ (hP j ⟨U (s, t), hside s⟩)
  rw [hs]
  exact hray j ⟨U (s, t), hside s⟩

variable (hsec : ∀ j, Continuous fun x ↦
    (⟨x, sec j x⟩ : (squaredDeterminantCore C).TotalSpace))
  (hnonzero : ∀ j, ∀ x : L j, sec j x.val ≠ 0)

include hray in
/-- The canonical closed labelled integer of the actual square difference
is the full integer degree of the actual boundary-frame loop. Every scalar
phase identity is proved from the plane equalities and tangent-section rays;
the relative square sections are constructed from the boundary data. -/
theorem closedLabelledThomWinding_eq_relativeComplexFrameDegree (a b : ι)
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
    (hA₀ : ∀ s, (L₀.map ((A false s).toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
      ((φ (s, 0)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = P a ⟨U (s, 0), hU₀ s⟩)
    (hA₁ : ∀ s, (L₀.map ((A true s).toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
      ((φ (s, 1)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = P b ⟨U (s, 1), hU₁ s⟩)
    (hB₀ : ∀ s, (L₀.map ((B false s).toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
      ((ψ (s, 0)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = P a ⟨V (s, 0), hV₀ s⟩)
    (hB₁ : ∀ s, (L₀.map ((B true s).toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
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
  rw [horizontalDeterminantCoefficientPhase C L sec P hP h₀ hray U φ hφ f hpf a 0
      (Or.inl rfl) hU₀ hf₀ (A false) hA₀ s,
    horizontalDeterminantCoefficientPhase C L sec P hP h₀ hray U φ hφ f hpf b 1
      (Or.inr rfl) hU₁ hf₁ (A true) hA₁ s,
    horizontalDeterminantCoefficientPhase C L sec P hP h₀ hray V ψ hψ g hpg a 0
      (Or.inl rfl) hV₀ hg₀ (B false) hB₀ s,
    horizontalDeterminantCoefficientPhase C L sec P hP h₀ hray V ψ hψ g hpg b 1
      (Or.inr rfl) hV₁ hg₁ (B true) hB₁ s]
  rw [hΓ]
  rfl

end JainFirst
