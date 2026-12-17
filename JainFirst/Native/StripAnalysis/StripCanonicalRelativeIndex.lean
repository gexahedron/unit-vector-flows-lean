module

public import JainFirst.Native.StripAnalysis.StripEuclideanConjugateEndIndex
public import JainFirst.Native.StripAnalysis.StripUnfrozenBoundaryWinding
public import JainFirst.Native.StripAnalysis.StripComplexModelChange
public import JainFirst.LabelledSquareDenseMaslovEvaluation
import all JainFirst.Native.SliceStationaryStrips

/-! The relative index of completed round strip models on their actual labelled classes. -/

public noncomputable section

open Bundle CategoryTheory Complex Filter Matrix Matrix.UnitaryGroup Set TauCeti
open scoped ContDiff ENNReal Matrix.Norms.Elementwise RealInnerProductSpace unitInterval

namespace JainFirst.Native.StripAnalysis

open Floer
open JainFirst.Native.Slice.Block (stripConstantPrincipal denseRange_stripParameter)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "tail" d:max => ite (d = true) (atTop : Filter ℝ) atBot
local notation "Square" => I × I
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

/-- A completed round strip operator with smooth Lagrangian planes and certified end decay. -/
structure StripEuclideanEndModel {n : ℕ} (form : SymplecticForm (H (n + 1)))
    (δ : ℝ) (P : Bool → ℝ → Submodule ℝ (H (n + 1)))
    (Q : Bool → Bool → Submodule ℝ (H (n + 1))) where
  lagrangian : ∀ b s, form.IsLagrangian (P b s)
  smoothProjection : ∀ b, ContDiff ℝ ∞ (fun s ↦ (P b s).starProjection)
  rate : ℝ
  rate_pos : 0 < rate
  decay : ∀ b d, ∃ B ≥ (0 : ℝ), ∀ᶠ s in tail d,
    ‖(P b s).starProjection - (Q d b).starProjection‖ +
      ‖deriv (fun r ↦ (P b r).starProjection) s‖ ≤ B * Real.exp (-rate * |s|)
  fredholm : (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) δ P 4).IsFredholm

/-- The boundary-loop degree of the original compactified planes computes the relative
index of the two operators. The frames are obtained by undoing the freezing gauges. -/
theorem exists_stripEuclidean_relativeComplexFrames {n : ℕ}
    (form : SymplecticForm (H (n + 1)))
    (hform : ∀ x y, (inner ℂ x y).im = form x y)
    (hCompat : form.Compatible (AlmostComplexStructure.ofComplexModule (H (n + 1))))
    {P₀ P₁ : Bool → ℝ → Submodule ℝ (H (n + 1))}
    {Q : Bool → Bool → Submodule ℝ (H (n + 1))} {δ ε : ℝ}
    (M₀ : StripEuclideanEndModel form δ P₀ Q) (M₁ : StripEuclideanEndModel form δ P₁ Q)
    (hQLag : ∀ d b, form.IsLagrangian (Q d b))
    (hTrans : ∀ d, Disjoint (Q d false) (Q d true))
    (hδ : 0 ≤ δ) (hδε : δ < ε)
    (hInv : ∀ (d : Bool) (η : ℝ), |η| < ε →
      (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) η (fun b _ ↦ Q d b) 4).IsInvertible) :
    ∃ (E₀ E₁ : Bool → I → H (n + 1) ≃L[ℂ] H (n + 1)) (Γ : Path (1 : Circle) 1),
      (∀ b s, (realSubspace (Fin (n + 1))).map
        ((E₀ b (stripParameter s)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = P₀ b s) ∧
      (∀ b s, (realSubspace (Fin (n + 1))).map
        ((E₁ b (stripParameter s)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = P₁ b s) ∧
      (∀ t, Γ t = relativeComplexFramePhase E₀ E₁ t) ∧
      (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) δ P₀ 4).index -
        (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) δ P₁ 4).index = Circle.degree Γ := by
  have hIdentity (d b : Bool) : (Q d b).map
      ((UnitaryGroup.toLinearIsometryEquiv (1 : U (n + 1))).toLinearEquiv.restrictScalars ℝ).toLinearMap =
      Q d b := by
    have hOne :
        ((UnitaryGroup.toLinearIsometryEquiv (1 : U (n + 1))).toLinearEquiv.restrictScalars ℝ).toLinearMap =
          LinearMap.id := by
      apply LinearMap.ext
      intro x
      change UnitaryGroup.toLinearIsometryEquiv (1 : U (n + 1)) x = x
      simp
    rw [hOne, Submodule.map_id]
  obtain ⟨A₀, A₁, F₀, F₁, W₀, W₁, _, R, N₀, N₁, γ, _, _, _, hA₀, hA₁, hIA₀, hIA₁,
    hAJ₀, hAJ₁, hUniform₀, hUniform₁, _, _, hF₀, hF₁, hFP₀, hFP₁, _, _, hTail₀, hTail₁,
    _, _, hγ, hIndex⟩ :=
    exists_index_difference_stripEuclidean_of_unitary_endComparison form form hform hform hCompat hCompat
      P₀ P₁ Q Q M₀.lagrangian M₁.lagrangian hQLag hQLag M₀.smoothProjection M₁.smoothProjection
      hTrans M₀.rate_pos M₁.rate_pos M₀.decay M₁.decay (fun _ ↦ 1) hIdentity hδ hδε hInv
      M₀.fredholm M₁.fredholm
  obtain ⟨E₀, E₁, Γ, _, _, hP₀, hP₁, _, _, _, _, hΓ, hDegree⟩ :=
    exists_unfrozen_stripRelativeLoop P₀ P₁ A₀ A₁ hA₀.continuous hA₁.continuous hIA₀ hIA₁
      hAJ₀ hAJ₁ M₀.rate_pos M₁.rate_pos hUniform₀ hUniform₁ F₀ F₁
      (fun b ↦ continuous_induced_rng.2 (hF₀ b).continuous)
      (fun b ↦ continuous_induced_rng.2 (hF₁ b).continuous) hFP₀ hFP₁ W₀ W₁ R hTail₀ hTail₁ γ hγ
  exact ⟨E₀, E₁, Γ, hP₀, hP₁, hΓ, hIndex.trans hDegree⟩

variable {X : TopCat.{0}} {ι κ F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F]

/-- The same-end relative index is the canonical squared-determinant winding of the
literal signed square difference. The compactified frames agree on the end faces and
read the actual boundary planes on the finite strip. -/
theorem stripEuclidean_index_difference_eq_closedLabelledWinding {n : ℕ}
    (form : SymplecticForm (H (n + 1)))
    (hform : ∀ x y, (inner ℂ x y).im = form x y)
    (hCompat : form.Compatible (AlmostComplexStructure.ofComplexModule (H (n + 1))))
    {P₀ P₁ : Bool → ℝ → Submodule ℝ (H (n + 1))}
    {Q : Bool → Bool → Submodule ℝ (H (n + 1))} {δ ε : ℝ}
    (M₀ : StripEuclideanEndModel form δ P₀ Q) (M₁ : StripEuclideanEndModel form δ P₁ Q)
    (hQLag : ∀ d b, form.IsLagrangian (Q d b))
    (hTrans : ∀ d, Disjoint (Q d false) (Q d true)) (hδ : 0 ≤ δ) (hδε : δ < ε)
    (hInv : ∀ (d : Bool) (η : ℝ), |η| < ε →
      (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) η (fun b _ ↦ Q d b) 4).IsInvertible)
    (e : H (n + 1) ≃L[ℂ] F) (C : VectorBundleCore ℂ X F κ) (L : ι → Set X)
    (sec : ι → ∀ x : X, (squaredDeterminantCore C).Fiber x)
    (P : (j : ι) → L j → Submodule ℝ F) (hP : ∀ j x, IsComplexRealForm (P j x))
    {L₀ : Submodule ℝ F} (h₀ : IsComplexRealForm L₀)
    (hray : ∀ j (x : L j), sec j x.val ∈ determinantSquareRay h₀ (hP j x))
    (hsec : ∀ j, Continuous fun x ↦ (⟨x, sec j x⟩ : (squaredDeterminantCore C).TotalSpace))
    (hnonzero : ∀ j, ∀ x : L j, sec j x.val ≠ 0)
    (a b : ι) (u v : C(Square, X))
    (hu₀ : ∀ s, u (s, 0) ∈ L a) (hu₁ : ∀ s, u (s, 1) ∈ L b)
    (hv₀ : ∀ s, v (s, 0) ∈ L a) (hv₁ : ∀ s, v (s, 1) ∈ L b)
    (hleft : ∀ t, u (0, t) = v (0, t)) (hright : ∀ t, u (1, t) = v (1, t))
    (Φ Ψ : Square → F ≃L[ℂ] F)
    (hΦ : Continuous fun q : Square × F ↦ (⟨u q.1, Φ q.1 q.2⟩ : C.TotalSpace))
    (hΨ : Continuous fun q : Square × F ↦ (⟨v q.1, Ψ q.1 q.2⟩ : C.TotalSpace))
    (hframeLeft : ∀ t, squaredDeterminantFrame C u Φ hΦ (0, t) =
      squaredDeterminantFrame C v Ψ hΨ (0, t))
    (hframeRight : ∀ t, squaredDeterminantFrame C u Φ hΦ (1, t) =
      squaredDeterminantFrame C v Ψ hΨ (1, t))
    (huPlane₀ : ∀ s, ((P₀ false s).map (e.toLinearMap.restrictScalars ℝ)).map
      ((Φ (stripParameter s, 0)).toLinearMap.restrictScalars ℝ) =
      P a ⟨u (stripParameter s, 0), hu₀ (stripParameter s)⟩)
    (huPlane₁ : ∀ s, ((P₀ true s).map (e.toLinearMap.restrictScalars ℝ)).map
      ((Φ (stripParameter s, 1)).toLinearMap.restrictScalars ℝ) =
      P b ⟨u (stripParameter s, 1), hu₁ (stripParameter s)⟩)
    (hvPlane₀ : ∀ s, ((P₁ false s).map (e.toLinearMap.restrictScalars ℝ)).map
      ((Ψ (stripParameter s, 0)).toLinearMap.restrictScalars ℝ) =
      P a ⟨v (stripParameter s, 0), hv₀ (stripParameter s)⟩)
    (hvPlane₁ : ∀ s, ((P₁ true s).map (e.toLinearMap.restrictScalars ℝ)).map
      ((Ψ (stripParameter s, 1)).toLinearMap.restrictScalars ℝ) =
      P b ⟨v (stripParameter s, 1), hv₁ (stripParameter s)⟩) :
    (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) δ P₀ 4).index -
      (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) δ P₁ 4).index =
    closedLabelledThomWinding L (squaredDeterminantCore C) sec hsec hnonzero
      (closedSignedSquareDifference L a b u v hu₀ hu₁ hv₀ hv₁ hleft hright) := by
  obtain ⟨E₀, E₁, Γ, hE₀, hE₁, hΓ, hIndex⟩ :=
    exists_stripEuclidean_relativeComplexFrames form hform hCompat M₀ M₁ hQLag hTrans hδ hδε hInv
  let R := (realSubspace (Fin (n + 1))).map (e.toLinearMap.restrictScalars ℝ)
  have hR : IsComplexRealForm R :=
    isComplexRealForm_map_modelEquiv e isMaximalTotallyReal_realSubspace
  let A (b : Bool) (t : I) := complexFrameConjugate e (E₀ b t)
  let B (b : Bool) (t : I) := complexFrameConjugate e (E₁ b t)
  obtain ⟨A', B', hA', hB', hPhase⟩ := exists_sameReference_complexBoundaryFrames h₀ hR A B
  have hRead₀ (b' : Bool) (s : ℝ) :
      L₀.map ((A' b' (stripParameter s)).toLinearMap.restrictScalars ℝ) =
        (P₀ b' s).map (e.toLinearMap.restrictScalars ℝ) := by
    rw [hA']
    change (R.map ((complexFrameConjugate e (E₀ b' (stripParameter s))).toLinearMap.restrictScalars ℝ)) = _
    rw [complexFrameConjugate_plane, hE₀]
  have hRead₁ (b' : Bool) (s : ℝ) :
      L₀.map ((B' b' (stripParameter s)).toLinearMap.restrictScalars ℝ) =
        (P₁ b' s).map (e.toLinearMap.restrictScalars ℝ) := by
    rw [hB']
    change (R.map ((complexFrameConjugate e (E₁ b' (stripParameter s))).toLinearMap.restrictScalars ℝ)) = _
    rw [complexFrameConjugate_plane, hE₁]
  refine hIndex.trans (closedLabelledThomWinding_eq_relativeComplexFrameDegree_of_dense_planes
    C L sec P hP h₀ hray hsec hnonzero stripParameter denseRange_stripParameter
    a b u v hu₀ hu₁ hv₀ hv₁ hleft hright Φ Ψ hΦ hΨ hframeLeft hframeRight A' B' Γ
    (fun t ↦ (hΓ t).trans ((congrFun (relativeComplexFramePhase_conjugate e E₀ E₁) t).symm.trans
      (hPhase t).symm)) ?_ ?_ ?_ ?_).symm
  · intro s
    rw [hRead₀]
    exact huPlane₀ s
  · intro s
    rw [hRead₀]
    exact huPlane₁ s
  · intro s
    rw [hRead₁]
    exact hvPlane₀ s
  · intro s
    rw [hRead₁]
    exact hvPlane₁ s

end JainFirst.Native.StripAnalysis
