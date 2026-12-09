module

public import JainFirst.Floer.SignedProjectiveBodyStructures
public import JainFirst.Floer.ConsecutiveBlockCoreCalculus
import all JainFirst.Floer.SignedProjectiveBodyStructures
import all JainFirst.Floer.ConsecutiveBlockBodyStructures
import all JainFirst.Floer.ConsecutiveBlockBodySupport
import all JainFirst.Floer.AffineSourceNeckCovectors

/-! Literal readback of the signed body model in the real affine parent frame. -/

open Complex Function Set TauCeti
open scoped ContDiff Manifold

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {A E H M O ι κ : Type} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M} {n : ℕ}

/-- The actual projective body model reads the selected positive parent under its common affine frame. -/
theorem signedBodyStructure_eq_positive (h₀ : form.Compatible J₀)
    (J : ℂ → SmoothAlmostComplexStructure I M) (hJ : ∀ q, form.Compatible (J q))
    (P : O → O → StripData form) (X : Fin (n+1) → O) (d : PolygonDomain n) {z : ℂ} (hz : z ∈ d.surface)
    (e : ι ↪ ConsecutiveMarkBlock n) (q : κ ↪ ConsecutiveMarkBlock n)
    (u : A → Fin n → ℂ) (F : A × ℂ → ℂ) (p : A × ℂ)
    (y : Fin n → ℝ) (hy : StrictMono y) (hReal : ∀ i, u p.1 i = realBoundaryPoint (y i))
    {s c : ℝ} (hs : 0 < s) (hW : outputHalfPlaneCoordinate d z = (s : ℂ) * F p + (c : ℂ))
    (hCenter : ∀ i, finiteCoordinate d i = s*y i + c)
    (hZeroAngle : ∀ B : ConsecutiveMarkBlock n, B ∉ range e → blockMask y B (F p) = 0)
    (hZeroBody : ∀ B : ConsecutiveMarkBlock n, B ∉ range q → blockBodyWeight y B (F p) = 0) :
    signedBodyStructure h₀ (fun i ↦ blockPairData P X (e i)) e q J hJ u F p =
      blockBodyStructure P X h₀ J hJ d z := by
  have hNo (i : Fin n) : F p ≠ (y i : ℂ) := by
    intro he
    apply outputHalfPlaneCoordinate_ne_mark d hz i
    rw [hW,he,hCenter i]
    push_cast
    rfl
  have hX : finiteCoordinate d = fun i ↦ s*y i+c := funext hCenter
  have hAngle (B : ConsecutiveMarkBlock n) :
      blockMask (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) = blockMask y B (F p) := by
    rw [hX,hW,blockMask_affine _ _ _ hs]
  have hCore (B : ConsecutiveMarkBlock n) :
      blockCoreCoordinate (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) =
        blockCoreCoordinate y B (F p) := by
    rw [hX,hW,blockCoreCoordinate_affine _ _ _ hs]
  have hBody (B : ConsecutiveMarkBlock n) :
      blockBodyWeight (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) = blockBodyWeight y B (F p) := by
    unfold blockBodyWeight
    rw [hCore,hX,hW,blockExteriorWeight_affine _ _ _ hs]
  refine signedBodyStructure_eq_of_readback h₀ _ e q J hJ u F P X d hz p (e.sumMap q) ?_ ?_ ?_
  · rintro (i | i)
    · change projectiveBlockMask (u p.1) (e i) (F p) =
        blockMask (finiteCoordinate d) (e i) (outputHalfPlaneCoordinate d z)
      rw [hAngle,funext hReal]
      exact projectiveBlockMask_real y (e i) (F p) hy (hNo (e i).first)
    · change projectiveBlockBodyWeight (u p.1) (q i) (F p) =
        blockBodyWeight (finiteCoordinate d) (q i) (outputHalfPlaneCoordinate d z)
      rw [hBody,funext hReal]
      exact projectiveBlockBodyWeight_real y (q i) (F p) hy
  · rintro (i | i)
    · change (blockPairData P X (e i)).complexStructure.freezeSmooth
        (affineSourceTime F (fun b ↦ projectiveBlockCenter (u b) (e i)) p) =
        (blockPairData P X (e i)).complexStructure.freezeSmooth (affineNeckTime d (e i).first z)
      rw [affineSourceTime,projectiveBlockCenter_of_first (hReal (e i).first),
        affineNeckTime_eq_stripLog_of_posAffine d (e i).first z (F p) hs hW (hCenter (e i).first)]
    · change J (projectiveBlockCoreCoordinate (u p.1) (q i) (F p)) =
        J (blockCoreCoordinate (finiteCoordinate d) (q i) (outputHalfPlaneCoordinate d z))
      rw [hCore,funext hReal,projectiveBlockCoreCoordinate_real]
  · rintro (B | B) hB
    · change blockMask (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) = 0
      rw [hAngle]
      exact hZeroAngle B (fun ⟨i,hi⟩ ↦ hB ⟨Sum.inl i,congrArg Sum.inl hi⟩)
    · change blockBodyWeight (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) = 0
      rw [hBody]
      exact hZeroBody B (fun ⟨i,hi⟩ ↦ hB ⟨Sum.inr i,congrArg Sum.inr hi⟩)

end JainFirst.NativeInterface.V2

