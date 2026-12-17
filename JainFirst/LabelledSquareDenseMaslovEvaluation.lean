module

public import JainFirst.LabelledSquareMaslovEvaluation
import all JainFirst.Native.StripAnalysis.StripComplexFrameWinding

/-!
# The closed labelled integer from boundary planes on a dense parameter set

Only the finite part of a compactified strip is needed for the tangent-plane
comparison. The actual scalar boundary loops are continuous, so equality on
the dense finite parameters determines the whole loop and its integer degree.
No separate construction of tangent-plane limits at the endpoints is required.
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory TauCeti
open JainFirst.Native.StripAnalysis
open scoped unitInterval

namespace JainFirst

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Square" => I × I
local notation "Q" => squareBoundaryPair

/-- Two actual circle loops that agree on a dense parameter set have the same
integer degree. Continuity is supplied by the paths themselves. -/
theorem circleDegree_eq_of_dense_parameters {J : Type} (ρ : J → I) (hρ : DenseRange ρ)
    (γ Γ : Path (1 : Circle) 1) (h : ∀ r, γ (ρ r) = Γ (ρ r)) :
    Circle.degree γ = Circle.degree Γ := by
  apply Circle.degree_congr
  exact fun s ↦ congrFun (hρ.equalizer γ.continuous Γ.continuous (funext h)) s

/-- A fixed change of reference real form cancels from the four signed
squared determinant phases. -/
theorem relativeComplexFramePhase_constReference
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Q₀ : F ≃L[ℂ] F) (A B : Bool → I → F ≃L[ℂ] F) (s : I) :
    relativeComplexFramePhase (fun b t ↦ Q₀.trans (A b t))
        (fun b t ↦ Q₀.trans (B b t)) s = relativeComplexFramePhase A B s := by
  simp only [relativeComplexFramePhase, complexFrameSquaredPhase_trans, _root_.mul_inv_rev]
  let c := complexFrameSquaredPhase Q₀
  let a₀ := complexFrameSquaredPhase (A false s)
  let a₁ := complexFrameSquaredPhase (A true s)
  let b₀ := complexFrameSquaredPhase (B false s)
  let b₁ := complexFrameSquaredPhase (B true s)
  change c * a₀ * (a₁⁻¹ * c⁻¹) * (b₀⁻¹ * c⁻¹) * (c * b₁) = a₀ * a₁⁻¹ * b₀⁻¹ * b₁
  calc
    _ = (c * c⁻¹) * (c⁻¹ * c) * (a₀ * a₁⁻¹ * b₀⁻¹ * b₁) := by ac_rfl
    _ = _ := by simp

/-- Boundary frames may be referred to any fixed real form without changing
either their actual plane images or their relative determinant quotient. The
new frames are constructed by one constant complex change of reference. -/
theorem exists_sameReference_complexBoundaryFrames
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {L₀ R : Submodule ℝ F} (h₀ : IsComplexRealForm L₀) (hR : IsComplexRealForm R)
    (A B : Bool → I → F ≃L[ℂ] F) :
    ∃ A' B' : Bool → I → F ≃L[ℂ] F,
      (∀ b s, L₀.map ((A' b s).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
        R.map ((A b s).toLinearEquiv.toLinearMap.restrictScalars ℝ)) ∧
      (∀ b s, L₀.map ((B' b s).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
        R.map ((B b s).toLinearEquiv.toLinearMap.restrictScalars ℝ)) ∧
      (∀ s, relativeComplexFramePhase A' B' s = relativeComplexFramePhase A B s) := by
  obtain ⟨R₀, hQ⟩ := h₀.exists_linearEquiv_map_eq hR
  let Q₀ := R₀.toContinuousLinearEquiv
  have hQ₀ : L₀.map (Q₀.toLinearEquiv.toLinearMap.restrictScalars ℝ) = R := hQ
  refine ⟨fun b t ↦ Q₀.trans (A b t), fun b t ↦ Q₀.trans (B b t), ?_, ?_, ?_⟩
  · intro b s
    rw [complexFramePlane_trans, hQ₀]
  · intro b s
    rw [complexFramePlane_trans, hQ₀]
  · exact relativeComplexFramePhase_constReference Q₀ A B

variable {X : TopCat.{0}} {ι κ F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] (C : VectorBundleCore ℂ X F κ) (L : ι → Set X)
  (sec : ι → ∀ x : X, (squaredDeterminantCore C).Fiber x)
  (P : (j : ι) → L j → Submodule ℝ F)
  (hP : ∀ j x, IsComplexRealForm (P j x))
  {L₀ : Submodule ℝ F} (h₀ : IsComplexRealForm L₀)
  (hray : ∀ j (x : L j), sec j x.val ∈ determinantSquareRay h₀ (hP j x))

include hray in
/-- At one boundary point the actual tangent-plane identity suffices to
identify the scalar section coefficient; no assertion at other parameters is
used. -/
theorem horizontalDeterminantCoefficientPhaseAt
    (U : C(Square, X)) (φ : Square → F ≃L[ℂ] F)
    (hφ : Continuous fun q : Square × F ↦ (⟨U q.1, φ q.1 q.2⟩ : C.TotalSpace))
    (f : Q ⟶ thomPair ℂ (squaredDeterminantCore C).Fiber)
    (hproj : ∀ q, (TopPair.Hom.fst f q).proj = U q)
    (j : ι) (t : I) (ht : t = 0 ∨ t = 1) (hside : ∀ s, U (s, t) ∈ L j)
    (hsection : ∀ s, TopPair.Hom.fst f (s, t) =
      (⟨U (s, t), sec j (U (s, t))⟩ : (squaredDeterminantCore C).TotalSpace))
    (A : F ≃L[ℂ] F) (s : I)
    (hplanes : (L₀.map (A.toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
      ((φ (s, t)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = P j ⟨U (s, t), hside s⟩) :
    scalarSquareBoundaryPhase
      (lineFrameCoefficientPairMap (squaredDeterminantCore C) f
        (squaredDeterminantFrame C U φ hφ) (squaredDeterminantFrameVector_ne_zero C U φ)
        hproj) (squareBoundaryHorizontal t ht s) = complexFrameSquaredPhase A := by
  apply determinantSquareCoefficientPhase_eq_complexFrameSquaredPhase C U φ hφ f hproj h₀
    (hP j ⟨U (s, t), hside s⟩) A (squareBoundaryHorizontal t ht s) hplanes
  have hs : ((TopPair.Hom.fst f (s, t)).2 : ℂ) = sec j (U (s, t)) :=
    congrArg (fun z : (squaredDeterminantCore C).TotalSpace ↦ (z.2 : ℂ)) (hsection s)
  change ((TopPair.Hom.fst f (s, t)).2 : ℂ) ∈ determinantSquareRay h₀ (hP j ⟨U (s, t), hside s⟩)
  rw [hs]
  exact hray j ⟨U (s, t), hside s⟩

variable (hsec : ∀ j, Continuous fun x ↦
    (⟨x, sec j x⟩ : (squaredDeterminantCore C).TotalSpace))
  (hnonzero : ∀ j, ∀ x : L j, sec j x.val ≠ 0)

include hray in
/-- The canonical closed labelled integer is the degree of the actual
relative boundary-frame loop when the four geometric plane identities hold
on a dense parameter set. In particular, finite strip parameters suffice. -/
theorem closedLabelledThomWinding_eq_relativeComplexFrameDegree_of_dense_planes
    {J : Type} (ρ : J → I) (hρ : DenseRange ρ) (a b : ι)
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
    (hA₀ : ∀ r, (L₀.map ((A false (ρ r)).toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
      ((φ (ρ r, 0)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = P a ⟨U (ρ r, 0), hU₀ (ρ r)⟩)
    (hA₁ : ∀ r, (L₀.map ((A true (ρ r)).toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
      ((φ (ρ r, 1)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = P b ⟨U (ρ r, 1), hU₁ (ρ r)⟩)
    (hB₀ : ∀ r, (L₀.map ((B false (ρ r)).toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
      ((ψ (ρ r, 0)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = P a ⟨V (ρ r, 0), hV₀ (ρ r)⟩)
    (hB₁ : ∀ r, (L₀.map ((B true (ρ r)).toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
      ((ψ (ρ r, 1)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = P b ⟨V (ρ r, 1), hV₁ (ρ r)⟩) :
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
  apply circleDegree_eq_of_dense_parameters ρ hρ
  intro r
  rw [framedSquareRelativeLoop_apply]
  rw [horizontalDeterminantCoefficientPhaseAt C L sec P hP h₀ hray U φ hφ f hpf a 0
      (Or.inl rfl) hU₀ hf₀ (A false (ρ r)) (ρ r) (hA₀ r),
    horizontalDeterminantCoefficientPhaseAt C L sec P hP h₀ hray U φ hφ f hpf b 1
      (Or.inr rfl) hU₁ hf₁ (A true (ρ r)) (ρ r) (hA₁ r),
    horizontalDeterminantCoefficientPhaseAt C L sec P hP h₀ hray V ψ hψ g hpg a 0
      (Or.inl rfl) hV₀ hg₀ (B false (ρ r)) (ρ r) (hB₀ r),
    horizontalDeterminantCoefficientPhaseAt C L sec P hP h₀ hray V ψ hψ g hpg b 1
      (Or.inr rfl) hV₁ hg₁ (B true (ρ r)) (ρ r) (hB₁ r)]
  rw [hΓ]
  rfl

end JainFirst
