module

public import JainFirst.Floer.SignedProjectiveBodyStructures
public import JainFirst.Floer.ConsecutiveBlockCoreTreeReadback
import all JainFirst.Floer.SignedProjectiveBodyStructures
import all JainFirst.Floer.ConsecutiveBlockBodyStructures
import all JainFirst.Floer.ConsecutiveBlockBodySupport
import all JainFirst.Floer.ConsecutiveBlockCoreMasks
import all JainFirst.Floer.ConsecutiveMarkBlockMasks
import all JainFirst.Floer.ConsecutiveBlockHamiltonians
import all JainFirst.Floer.AffineSourceNeckCovectors
import all JainFirst.Floer.Cards.ClassInvariant3Log
import all JainFirst.Floer.ConsecutiveBlockCoreTreeReadback

/-! Exact component readback and nonzero guards for the same Angular and body field. -/

open Complex Function Set TauCeti
open scoped ContDiff Manifold

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {A E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  {m n : ℕ} {d : PolygonDomain m} {ds : ℕ → PolygonDomain n} {φ : ℕ → DiscAutomorphism}
  (L : ProjectiveCoreComponentLayout ds d φ)
  (u : A → Fin n → ℂ) (F : A × ℂ → ℂ) (p : A × ℂ) {z : ℂ} (hz : z ∈ d.surface)
  (hU : u p.1 = L.marks) (hF : F p = outputHalfPlaneCoordinate d z)
  (hFirst : ∀ B, L.marks (L.block B).first = realBoundaryPoint (finiteCoordinate d B.first))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
include hz hU hF hFirst in
/-- The actual component marks supply all guards of the signed body structure. -/
theorem signedBodyStructure_componentGuards :
    signedBodyStructureGuards L.block L.bodyBlock u F p := by
  let w := outputHalfPlaneCoordinate d z
  have hNe (i : Fin m) : w ≠ (finiteCoordinate d i : ℂ) := outputHalfPlaneCoordinate_ne_mark d hz i
  have hR := L.regular w hNe
  constructor
  · intro B
    have hB : u p.1 (L.block B).first = realBoundaryPoint (finiteCoordinate d B.first) := by rw [hU,hFirst B]
    refine ⟨fun h ↦ realBoundaryPoint_ne_one _ (hB.symm.trans h),?_,?_,?_,?_⟩
    · rw [hU]
      exact hR.last_ne_output B
    · rw [hU,hF]
      exact hR.radial_ne B
    · rw [hU]
      exact hR.neighbor_ne B
    · rw [projectiveBlockCenter_of_first hB,hF]
      exact rotated_mem_slitPlane (by
        simpa only [sub_im,ofReal_im,sub_zero] using outputHalfPlaneCoordinate_im_nonneg d hz)
        (sub_ne_zero.mpr (hNe B.first))
  · intro B
    rw [hU]
    exact ⟨hR.width_ne B.val B.property,hR.neighbor_ne B.val⟩

include hz hU hF hFirst in
/-- The literal signed blend reads back the same chosen angular paths and seed at the
actual component centre. A collapsed singleton contributes zero body coefficient. -/
theorem signedBodyStructure_eq_component
    (P : O → O → StripData form) (X : Fin (n+1) → O) (Y : Fin (m+1) → O)
    (h₀ : form.Compatible J₀) (J : ℂ → SmoothAlmostComplexStructure I M)
    (hJ : ∀ q, form.Compatible (J q))
    (hLabels : ∀ B, (X (L.block B).first.castSucc,X (L.block B).last.succ) = (Y B.first.castSucc,Y B.last.succ)) :
    signedBodyStructure h₀ (fun B ↦ blockPairData P X (L.block B)) L.block L.bodyBlock J hJ u F p =
      blockBodyStructure P Y h₀ J hJ d z := by
  let β : {B : ConsecutiveMarkBlock m // B.first ≠ B.last} ↪ ConsecutiveMarkBlock m :=
    ⟨Subtype.val,Subtype.val_injective⟩
  let e := (Function.Embedding.refl (ConsecutiveMarkBlock m)).sumMap β
  refine signedBodyStructure_eq_of_readback h₀ _ L.block L.bodyBlock J hJ u F P Y d hz p e ?_ ?_ ?_
  · rintro (B | B)
    · change projectiveBlockMask (u p.1) (L.block B) (F p) =
        blockMask (finiteCoordinate d) B (outputHalfPlaneCoordinate d z)
      rw [hU,hF]
      exact L.angular_mask B _ (outputHalfPlaneCoordinate_ne_mark d hz B.first)
    · change projectiveBlockBodyWeight (u p.1) (L.block B.val) (F p) =
        blockBodyWeight (finiteCoordinate d) B.val (outputHalfPlaneCoordinate d z)
      rw [hU,hF]
      exact L.body_weight B.val _
  · rintro (B | B)
    · have hB : u p.1 (L.block B).first = realBoundaryPoint (finiteCoordinate d B.first) := by rw [hU,hFirst B]
      have hPair : blockPairData P X (L.block B) = blockPairData P Y B :=
        congrArg (fun ab : O × O ↦ P ab.1 ab.2) (hLabels B)
      change (blockPairData P X (L.block B)).complexStructure.freezeSmooth
        (affineSourceTime F (fun a ↦ projectiveBlockCenter (u a) (L.block B)) p) =
        (blockPairData P Y B).complexStructure.freezeSmooth (affineNeckTime d B.first z)
      rw [hPair,affineSourceTime,projectiveBlockCenter_of_first hB,hF,affineNeckTime_coordinate]
    · change J (projectiveBlockCoreCoordinate (u p.1) (L.block B.val) (F p)) =
        J (blockCoreCoordinate (finiteCoordinate d) B.val (outputHalfPlaneCoordinate d z))
      rw [hU,hF,L.core_coordinate]
  · rintro (B | B) hB
    · exact (hB ⟨Sum.inl B,rfl⟩).elim
    · have h : B.first = B.last := by
        by_contra hn
        exact hB ⟨Sum.inr ⟨B,hn⟩,rfl⟩
      have hW : B.width (finiteCoordinate d) = 0 := by
        simp [ConsecutiveMarkBlock.width,h]
      simp only [blockBodyStructureMask,Sum.elim_inr,blockBodyWeight,blockCoreCoordinate,hW,
        ofReal_zero,div_zero,blockCoreBump_zero,mul_zero]

end JainFirst.NativeInterface.V2

