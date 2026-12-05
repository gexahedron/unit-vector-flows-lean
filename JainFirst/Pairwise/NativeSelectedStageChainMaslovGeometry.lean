module

public import JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryLifts
public import JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryAngles
public import JainFirst.Pairwise.TrineSpatialRelativeChainThom
public import JainFirst.LabelledSquareDenseMaslovEvaluation

/-!
# Closed native chain Maslov class from actual boundary frames

For an arbitrary matched chain, the literal closed source-minus-chain class
is evaluated using the squared determinant bundle and its prescribed labelled
sections. The result is the difference of the actual boundary-frame angles.
The Thom lifts are constructed, rather than supplied as an index identity.
Only physical plane identities on a dense set of strip parameters are needed.
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory TauCeti
open scoped BigOperators unitInterval

namespace JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry

open Floer TrineThomChain Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Square" => I × I
local notation "Q" => squareBoundaryPair

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- Lower-minus-upper angle of the actual squared determinant paths. -/
def boundaryAngle (A : Bool → I → F ≃L[ℂ] F)
    (hA : ∀ b, Continuous fun s ↦ (A b s : F →L[ℂ] F)) : ℝ :=
  circlePathAngle ⟨fun s ↦ complexFrameSquaredPhase (A false s), (hA false).normalizedDet.pow 2⟩ -
    circlePathAngle ⟨fun s ↦ complexFrameSquaredPhase (A true s), (hA true).normalizedDet.pow 2⟩

variable {X : TopCat.{0}} {ι κ : Type}
  (C : VectorBundleCore ℂ X F κ) (L : ι → Set X)
  (sec : ι → ∀ x : X, (squaredDeterminantCore C).Fiber x)
  (P : (j : ι) → L j → Submodule ℝ F)
  (hP : ∀ j x, IsComplexRealForm (P j x))
  {L₀ : Submodule ℝ F} (h₀ : IsComplexRealForm L₀)
  (hray : ∀ j (x : L j), sec j x.val ∈ determinantSquareRay h₀ (hP j x))

include hray in
/-- Dense actual tangent-plane identities identify the two horizontal
coefficient phases in an extending physical complex frame. -/
theorem framedSquareHorizontalAngle_eq_boundaryAngle_of_dense_planes
    {J : Type} (ρ : J → I) (hρ : DenseRange ρ) (a b : ι)
    (U : C(Square, X))
    (hU₀ : ∀ s, U (s, 0) ∈ L a) (hU₁ : ∀ s, U (s, 1) ∈ L b)
    (φ : Square → F ≃L[ℂ] F)
    (hφ : Continuous fun q : Square × F ↦ (⟨U q.1, φ q.1 q.2⟩ : C.TotalSpace))
    (f : Q ⟶ thomPair ℂ (squaredDeterminantCore C).Fiber)
    (hproj : ∀ q, (TopPair.Hom.fst f q).proj = U q)
    (hf₀ : ∀ s, TopPair.Hom.fst f (s, 0) =
      (⟨U (s, 0), sec a (U (s, 0))⟩ : (squaredDeterminantCore C).TotalSpace))
    (hf₁ : ∀ s, TopPair.Hom.fst f (s, 1) =
      (⟨U (s, 1), sec b (U (s, 1))⟩ : (squaredDeterminantCore C).TotalSpace))
    (A : Bool → I → F ≃L[ℂ] F)
    (hA : ∀ b, Continuous fun s ↦ (A b s : F →L[ℂ] F))
    (hA₀ : ∀ r, (L₀.map ((A false (ρ r)).toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
      ((φ (ρ r, 0)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = P a ⟨U (ρ r, 0), hU₀ (ρ r)⟩)
    (hA₁ : ∀ r, (L₀.map ((A true (ρ r)).toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
      ((φ (ρ r, 1)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = P b ⟨U (ρ r, 1), hU₁ (ρ r)⟩) :
    framedSquareHorizontalAngle (squaredDeterminantCore C) f
        (squaredDeterminantFrame C U φ hφ) (squaredDeterminantFrameVector_ne_zero C U φ) hproj =
      boundaryAngle A hA := by
  let phase := scalarSquareBoundaryPhase
    (lineFrameCoefficientPairMap (squaredDeterminantCore C) f
      (squaredDeterminantFrame C U φ hφ) (squaredDeterminantFrameVector_ne_zero C U φ) hproj)
  have he₀ : phase.comp (squareBoundaryHorizontal 0 (Or.inl rfl)) =
      (⟨fun s ↦ complexFrameSquaredPhase (A false s), (hA false).normalizedDet.pow 2⟩ : C(I, Circle)) := by
    apply ContinuousMap.ext
    intro s
    exact congrFun (hρ.equalizer
      (phase.comp (squareBoundaryHorizontal 0 (Or.inl rfl))).continuous
      ((hA false).normalizedDet.pow 2)
      (funext fun r ↦ horizontalDeterminantCoefficientPhaseAt C L sec P hP h₀ hray
        U φ hφ f hproj a 0 (Or.inl rfl) hU₀ hf₀ (A false (ρ r)) (ρ r) (hA₀ r))) s
  have he₁ : phase.comp (squareBoundaryHorizontal 1 (Or.inr rfl)) =
      (⟨fun s ↦ complexFrameSquaredPhase (A true s), (hA true).normalizedDet.pow 2⟩ : C(I, Circle)) := by
    apply ContinuousMap.ext
    intro s
    exact congrFun (hρ.equalizer
      (phase.comp (squareBoundaryHorizontal 1 (Or.inr rfl))).continuous
      ((hA true).normalizedDet.pow 2)
      (funext fun r ↦ horizontalDeterminantCoefficientPhaseAt C L sec P hP h₀ hray
        U φ hφ f hproj b 1 (Or.inr rfl) hU₁ hf₁ (A true (ρ r)) (ρ r) (hA₁ r))) s
  exact congrArg₂ (fun p q ↦ circlePathAngle p - circlePathAngle q) he₀ he₁

variable (hsec : ∀ j, Continuous fun x ↦
    (⟨x, sec j x⟩ : (squaredDeterminantCore C).TotalSpace))
  (hnonzero : ∀ j, ∀ x : L j, sec j x.val ≠ 0)

include hray in
/-- The literal closed chain Maslov evaluation equals its actual physical
boundary-angle defect. All full chord-face lifts are constructed from the
provided extending frames; no index or energy formula is a premise. -/
theorem closedLabelledThomWinding_signedSquare_chain_eq_boundaryAngles
    {J : Type} (ρ : J → I) (hρ : DenseRange ρ) {N : ℕ} (a b : ι)
    (U : C(Square, X)) (V : Fin (N + 1) → C(Square, X))
    (hU₀ : ∀ s, U (s, 0) ∈ L a) (hU₁ : ∀ s, U (s, 1) ∈ L b)
    (hV₀ : ∀ i s, V i (s, 0) ∈ L a) (hV₁ : ∀ i s, V i (s, 1) ∈ L b)
    (B : (PolygonClass.boundary L).ker)
    (hclass : B.val = signedSquareClass L a b U hU₀ hU₁ -
      ∑ i, signedSquareClass L a b (V i) (hV₀ i) (hV₁ i))
    (φ : Square → F ≃L[ℂ] F) (ψ : Fin (N + 1) → Square → F ≃L[ℂ] F)
    (hφ : Continuous fun q : Square × F ↦ (⟨U q.1, φ q.1 q.2⟩ : C.TotalSpace))
    (hψ : ∀ i, Continuous fun q : Square × F ↦ (⟨V i q.1, ψ i q.1 q.2⟩ : C.TotalSpace))
    (hframeLeft : ∀ t, squaredDeterminantFrame C U φ hφ (0, t) =
      squaredDeterminantFrame C (V 0) (ψ 0) (hψ 0) (0, t))
    (hframeRight : ∀ t, squaredDeterminantFrame C U φ hφ (1, t) =
      squaredDeterminantFrame C (V (Fin.last N)) (ψ (Fin.last N)) (hψ (Fin.last N)) (1, t))
    (hframeMatch : ∀ i : Fin N, ∀ t,
      squaredDeterminantFrame C (V i.castSucc) (ψ i.castSucc) (hψ i.castSucc) (1, t) =
      squaredDeterminantFrame C (V i.succ) (ψ i.succ) (hψ i.succ) (0, t))
    (A : Bool → I → F ≃L[ℂ] F) (D : Fin (N + 1) → Bool → I → F ≃L[ℂ] F)
    (hA : ∀ b, Continuous fun s ↦ (A b s : F →L[ℂ] F))
    (hD : ∀ i b, Continuous fun s ↦ (D i b s : F →L[ℂ] F))
    (hA₀ : ∀ r, (L₀.map ((A false (ρ r)).toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
      ((φ (ρ r, 0)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = P a ⟨U (ρ r, 0), hU₀ (ρ r)⟩)
    (hA₁ : ∀ r, (L₀.map ((A true (ρ r)).toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
      ((φ (ρ r, 1)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = P b ⟨U (ρ r, 1), hU₁ (ρ r)⟩)
    (hD₀ : ∀ i r, (L₀.map ((D i false (ρ r)).toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
      ((ψ i (ρ r, 0)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = P a ⟨V i (ρ r, 0), hV₀ i (ρ r)⟩)
    (hD₁ : ∀ i r, (L₀.map ((D i true (ρ r)).toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
      ((ψ i (ρ r, 1)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = P b ⟨V i (ρ r, 1), hV₁ i (ρ r)⟩) :
    (closedLabelledThomWinding L (squaredDeterminantCore C) sec hsec hnonzero B : ℝ) * (2 * Real.pi) =
      boundaryAngle A hA - ∑ i, boundaryAngle (D i) (hD i) := by
  let C₂ := squaredDeterminantCore C
  let v := squaredDeterminantFrame C U φ hφ
  let w (i : Fin (N + 1)) := squaredDeterminantFrame C (V i) (ψ i) (hψ i)
  have hv : ∀ q, (v q).2 ≠ 0 := squaredDeterminantFrameVector_ne_zero C U φ
  have hw (i : Fin (N + 1)) : ∀ q, (w i q).2 ≠ 0 :=
    squaredDeterminantFrameVector_ne_zero C (V i) (ψ i)
  let f := labelledSquareLift C₂ L sec hsec hnonzero a b U hU₀ hU₁ v hv (fun _ ↦ rfl)
  let g (i : Fin (N + 1)) :=
    labelledSquareLift C₂ L sec hsec hnonzero a b (V i) (hV₀ i) (hV₁ i) (w i) (hw i) (fun _ ↦ rfl)
  have hpf : ∀ q, (TopPair.Hom.fst f q).proj = U q :=
    labelledSquareLift_proj C₂ L sec hsec hnonzero a b U hU₀ hU₁ v hv (fun _ ↦ rfl)
  have hpg (i : Fin (N + 1)) : ∀ q, (TopPair.Hom.fst (g i) q).proj = V i q :=
    labelledSquareLift_proj C₂ L sec hsec hnonzero a b (V i) (hV₀ i) (hV₁ i) (w i) (hw i) (fun _ ↦ rfl)
  have hf₀ := labelledSquareLift_bottom C₂ L sec hsec hnonzero a b U hU₀ hU₁ v hv (fun _ ↦ rfl)
  have hf₁ := labelledSquareLift_top C₂ L sec hsec hnonzero a b U hU₀ hU₁ v hv (fun _ ↦ rfl)
  have hg₀ (i : Fin (N + 1)) :=
    labelledSquareLift_bottom C₂ L sec hsec hnonzero a b (V i) (hV₀ i) (hV₁ i) (w i) (hw i) (fun _ ↦ rfl)
  have hg₁ (i : Fin (N + 1)) :=
    labelledSquareLift_top C₂ L sec hsec hnonzero a b (V i) (hV₀ i) (hV₁ i) (w i) (hw i) (fun _ ↦ rfl)
  have hfl : ∀ t, TopPair.Hom.fst f (0, t) = TopPair.Hom.fst (g 0) (0, t) :=
    labelledSquareLift_end_eq C₂ L sec hsec hnonzero a b U (V 0) hU₀ hU₁ (hV₀ 0) (hV₁ 0)
      v (w 0) hv (hw 0) (fun _ ↦ rfl) (fun _ ↦ rfl) false false hframeLeft
  have hfr : ∀ t, TopPair.Hom.fst f (1, t) = TopPair.Hom.fst (g (Fin.last N)) (1, t) :=
    labelledSquareLift_end_eq C₂ L sec hsec hnonzero a b U (V (Fin.last N)) hU₀ hU₁
      (hV₀ (Fin.last N)) (hV₁ (Fin.last N)) v (w (Fin.last N)) hv (hw (Fin.last N))
      (fun _ ↦ rfl) (fun _ ↦ rfl) true true hframeRight
  have hfm (i : Fin N) : ∀ t, TopPair.Hom.fst (g i.castSucc) (1, t) = TopPair.Hom.fst (g i.succ) (0, t) :=
    labelledSquareLift_end_eq C₂ L sec hsec hnonzero a b (V i.castSucc) (V i.succ)
      (hV₀ i.castSucc) (hV₁ i.castSucc) (hV₀ i.succ) (hV₁ i.succ)
      (w i.castSucc) (w i.succ) (hw i.castSucc) (hw i.succ)
      (fun _ ↦ rfl) (fun _ ↦ rfl) true false (hframeMatch i)
  have hends := squareVerticalChain_telescope (Y := TopCat.of C₂.TotalSpace)
    (TopPair.Hom.fst f).hom (fun i ↦ (TopPair.Hom.fst (g i)).hom) hfl hfr hfm
  have hwind := closedLabelledThomWinding_signedSquare_sub_sum C₂ L sec hsec hnonzero a b U V
    hU₀ hU₁ hV₀ hV₁ B hclass f g hpf hpg hf₀ hf₁ hg₀ hg₁ hends
  rw [hwind, framedSquareChain_windingDefect_eq_horizontalAngleDefect C₂ f g v w hv hw
    hpf hpg hfl hfr hfm hframeLeft hframeRight hframeMatch]
  rw [framedSquareHorizontalAngle_eq_boundaryAngle_of_dense_planes C L sec P hP h₀ hray
    ρ hρ a b U hU₀ hU₁ φ hφ f hpf hf₀ hf₁ A hA hA₀ hA₁]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact framedSquareHorizontalAngle_eq_boundaryAngle_of_dense_planes C L sec P hP h₀ hray
    ρ hρ a b (V i) (hV₀ i) (hV₁ i) (ψ i) (hψ i) (g i) (hpg i) (hg₀ i) (hg₁ i)
    (D i) (hD i) (hD₀ i) (hD₁ i)

end JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry
