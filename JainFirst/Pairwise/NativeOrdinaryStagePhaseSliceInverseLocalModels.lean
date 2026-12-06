module

public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseDirectionalRank
public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseComparisons
public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseMiddle
public import JainFirst.Pairwise.NativeBaseStageRetainedExterior

/-! The three exact ordinary splice models, chosen before neck length,
with canonical exterior comparisons, actual right inverses and total
kernel rank at most two. This includes the original empty stage. -/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

open Floer Floer.V4 NativeInterface.V2 Analysis Native.StripAnalysis JainFirst.Native.Slice.Block
open NativeBaseStage NativeBaseStageRetained
open Unconditional.OrdinaryStage Unconditional.SelectedWeight Unconditional.SelectedSection
open Unconditional.StageGluing.Frames Unconditional.StageGluing.BaseCorrection
open Unconditional.StageGluing.RightInverse (sectionCoefficient)
open Unconditional.StageGluing.RightInverse.Retained
open Unconditional.StageGluing.RightInverse.Retained.Exterior
open Unconditional.StageGluing.RightInverse.Retained.Comparison

open Unconditional.StageRegularity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict openStrip : Measure Point)

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes₀ F aL) {rate δ cap : ℝ}
  (hw : StageWeight G φ P δ) {s : Finset E}
  {input middle output : mixedStageChord G (P.data s) s}
  (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)

local notation "W" => retainedFrames G φ hw u v
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Y" => StripLp (E := Fibre) 4
local notation "Planes" => Bool → ℝ → Submodule ℝ Fibre
local notation "Symbol" => Lp (Fibre × Fibre × Fibre →L[ℝ] Fibre) ∞ ν

variable {G φ P hw u v}

def ordinaryLocalPlanes (Mo : ExteriorModels W) (N : NeckChart P s middle) : Fin 3 → Planes :=
  ![Mo.left.planes,N.model.planes,Mo.right.planes]

def ordinaryLocalSymbols (Mo : ExteriorModels W) (N : NeckChart P s middle) : Fin 3 → Symbol :=
  ![Mo.leftSymbol,N.symbol δ,Mo.rightSymbol]

private theorem ordinaryDirectional_ds (Mo : ExteriorModels W) (N : NeckChart P s middle)
    (j : Fin 3) : ∀ᵐ z ∂ν, ∀ w : Fibre, ordinaryLocalSymbols Mo N j z (0,w,0) = w := by
  fin_cases j
  · filter_upwards [stripDirectionalSymbol_ae (sectionCoefficient Mo.left) (-δ),
      Mo.left.tube.spatialCentreJetCoefficient_ae Mo.left.background Mo.left.domain Mo.left.domain_open
        _ _ Mo.left.principal_smooth Mo.left.residual_smooth Mo.left.background_mem] with z h₁ h₂ w
    change stripDirectionalSymbol (sectionCoefficient Mo.left) (-δ) z (0,w,0) = w
    rw [h₁]
    change Mo.left.tube.spatialCentreJetCoefficient Mo.left.background Mo.left.domain Mo.left.domain_open
      _ _ Mo.left.principal_smooth Mo.left.residual_smooth z (0,w,0) - (-δ) • (0 : Fibre) = w
    rw [h₂]
    simp
  · let J := N.model.principal 0
    filter_upwards [stripSmoothWeightSpliceSymbol_ae (constantStripJetSymbol J) δ,
      constantStripJetSymbol_ae J] with z h₁ h₂ w
    change stripSmoothWeightSpliceSymbol (constantStripJetSymbol J) δ z (0,w,0) = w
    rw [h₁,h₂]
    simp
  · filter_upwards [stripDirectionalSymbol_ae (sectionCoefficient Mo.right) δ,
      Mo.right.tube.spatialCentreJetCoefficient_ae Mo.right.background Mo.right.domain Mo.right.domain_open
        _ _ Mo.right.principal_smooth Mo.right.residual_smooth Mo.right.background_mem] with z h₁ h₂ w
    change stripDirectionalSymbol (sectionCoefficient Mo.right) δ z (0,w,0) = w
    rw [h₁]
    change Mo.right.tube.spatialCentreJetCoefficient Mo.right.background Mo.right.domain Mo.right.domain_open
      _ _ Mo.right.principal_smooth Mo.right.residual_smooth z (0,w,0) - δ • (0 : Fibre) = w
    rw [h₂]
    simp

private theorem leftRight_actualDirectional_data
    (hreg : AllStripsRegular G φ P hw)
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hcap : BaseModelWeightCap G φ ε cap) (hcapδ : δ < cap)
    (Mo : ExteriorModels W) :
    (stripJetOperator 0 Mo.left.planes 4 Mo.leftSymbol).IsFredholm ∧
    (stripJetOperator 0 Mo.right.planes 4 Mo.rightSymbol).IsFredholm ∧
    (∃ J : Y →L[ℝ] StripW1p 0 Mo.left.planes 4,
      (stripJetOperator 0 Mo.left.planes 4 Mo.leftSymbol).comp J = ContinuousLinearMap.id ℝ Y) ∧
    (∃ J : Y →L[ℝ] StripW1p 0 Mo.right.planes 4,
      (stripJetOperator 0 Mo.right.planes 4 Mo.rightSymbol).comp J = ContinuousLinearMap.id ℝ Y) := by
  have ha : |-δ| ≤ δ := by rw [abs_neg,abs_of_pos hw.1]
  have hb : |δ| ≤ δ := by rw [abs_of_pos hw.1]
  by_cases hs : s = ∅
  · subst s
    let W' := retainedFrames G φ hw u v
    have hCertL (d : Dart E) : SphereStripCertifiedTails
        (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G u).straightened W'.axes) d)
        (Mo.left.frame.coords d).matrix := by rw [Mo.left_frame]; exact W'.left_certified d
    have hCertR (d : Dart E) : SphereStripCertifiedTails
        (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G v).straightened W'.axes) d)
        (Mo.right.frame.coords d).matrix := by rw [Mo.right_frame]; exact W'.right_certified d
    have hL := surjective_baseExteriorLeft G φ P.local_pos P.local_lt_pi hPacket hcap hcapδ P hw W' Mo
    have hR := surjective_baseExteriorRight G φ P.local_pos P.local_lt_pi hPacket hcap hcapδ P hw W' Mo
    exact ⟨isFredholm_baseSectionDirectional G φ P hcap hcapδ u W'.axes W'.hamiltonian_eq
      Mo.left hCertL (-δ) ha,
      isFredholm_baseSectionDirectional G φ P hcap hcapδ v W'.axes W'.hamiltonian_eq
        Mo.right hCertR δ hb,
      exists_baseSectionDirectional_rightInverse G φ P hcap hcapδ u
        W'.axes W'.hamiltonian_eq Mo.left hCertL hL (-δ) ha,
      exists_baseSectionDirectional_rightInverse G φ P hcap hcapδ v
        W'.axes W'.hamiltonian_eq Mo.right hCertR hR δ hb⟩
  · let W' := retainedFrames G φ hw u v
    have hCertL (d : Dart E) : SphereStripCertifiedTails
        (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G u).straightened W'.axes) d)
        (Mo.left.frame.coords d).matrix := by rw [Mo.left_frame]; exact W'.left_certified d
    have hCertR (d : Dart E) : SphereStripCertifiedTails
        (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G v).straightened W'.axes) d)
        (Mo.right.frame.coords d).matrix := by rw [Mo.right_frame]; exact W'.right_certified d
    have hs' := OrdinaryStagePreglue.heightStage_of_chord G φ P hs middle
    obtain ⟨hL,hR⟩ := exteriorModelInverses G φ P hw hreg s hs input middle output u v Mo
    exact ⟨isFredholm_sectionDirectional G φ P hw hs' u W'.axes W'.hamiltonian_eq Mo.left hCertL (-δ) ha,
      isFredholm_sectionDirectional G φ P hw hs' v W'.axes W'.hamiltonian_eq Mo.right hCertR δ hb,
      hL,hR⟩

/-- All quantitative local inputs to the ordinary splice, on a single
choice of models. In particular the left/right comparison maps used
below are exactly those read by the two physical phase cutoffs. -/
theorem exists_actualOrdinaryLocalModels
    (hreg : AllStripsRegular G φ P hw)
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hcap : BaseModelWeightCap G φ ε cap) (hcapδ : δ < cap)
    (hu : u.Nonstationary) (hv : v.Nonstationary)
    (huI : IsOpen ({stripPoint (P.data s) middle output ⟨u,hu⟩} : Set (StripModuli middle output)))
    (hvI : IsOpen ({stripPoint (P.data s) input middle ⟨v,hv⟩} : Set (StripModuli input middle))) :
    ∃ (Mo : ExteriorModels W) (N : NeckChart P s middle),
      let X := ordinaryLocalPlanes Mo N
      let A := ordinaryLocalSymbols Mo N
      let L := fun i ↦ stripJetOperator 0 (X i) 4 (A i)
      ∃ (D : ∀ i, PatchComparison W (X i) (A i) i) (J : ∀ i, Y →L[ℝ] StripW1p 0 (X i) 4),
        (∀ R (hR : (W).frames.start ≤ R) z, (D 0).toWhole R z =
          ((shiftedOn_left W Mo R hR).align (-1)).symm.toContinuousLinearMap) ∧
        (∀ R (hR : (W).frames.start ≤ R) z, (D 2).toWhole R z =
          ((shiftedOn_right W Mo R hR).align 1).symm.toContinuousLinearMap) ∧
        (∀ i, (L i).comp (J i) = ContinuousLinearMap.id ℝ Y) ∧
        (∀ i, (L i).IsFredholm) ∧
        (∀ i, ∀ᵐ z ∂ν, ∀ w : Fibre, A i z (0,w,0) = w) ∧
        (∑ i, Module.finrank ℝ (L i).ker) ≤ 2 := by
  have he : Nonempty (ExteriorModels W) := by
    by_cases hs : s = ∅
    · subst s
      exact nonempty_baseExteriorModels G φ P hw (retainedFrames G φ hw u v)
    · exact exteriorModelsExist G φ P hw s hs input middle output u v
  obtain ⟨Mo⟩ := he
  obtain ⟨N,hN,⟨Cm⟩⟩ := exists_invertible_middlePatch G φ P hw u v hcap hcapδ
  obtain ⟨Cl,hCl⟩ := exists_leftPatchComparison_with_align W Mo
  obtain ⟨Cr,hCr⟩ := exists_rightPatchComparison_with_align W Mo
  obtain ⟨lf,rf,⟨jl,hjl⟩,⟨jr,hjr⟩⟩ :=
    leftRight_actualDirectional_data hreg hPacket hcap hcapδ Mo
  obtain ⟨ll,rl⟩ := exterior_directional_ker_finrank_le_one G φ P hw hreg hPacket hcap hcapδ
    u v Mo hu hv huI hvI
  let X := ordinaryLocalPlanes Mo N
  let A := ordinaryLocalSymbols Mo N
  let L := fun i ↦ stripJetOperator 0 (X i) 4 (A i)
  let D := PatchComparison.triple X A Cl Cm Cr
  let J : ∀ i, Y →L[ℝ] StripW1p 0 (X i) 4 :=
    Fin.cases (motive := fun i ↦ Y →L[ℝ] StripW1p 0 (X i) 4) jl
      (Fin.cases (motive := fun j : Fin 2 ↦ Y →L[ℝ] StripW1p 0 (X j.succ) 4)
        (Classical.choose hN).symm.toContinuousLinearMap
        (Fin.cases (motive := fun k : Fin 1 ↦ Y →L[ℝ] StripW1p 0 (X k.succ.succ) 4)
          jr (fun l ↦ l.elim0)))
  refine ⟨Mo,N,D,J,fun R hR z ↦(hCl R hR z).1,fun R hR z ↦ (hCr R hR z).1,?_,?_,
    ordinaryDirectional_ds Mo N,?_⟩
  · intro i
    fin_cases i
    · exact hjl
    · have hEq := Classical.choose_spec hN
      apply ContinuousLinearMap.ext
      intro y
      change stripJetOperator 0 N.model.planes 4 (N.symbol δ) ((Classical.choose hN).symm y) = y
      exact (DFunLike.congr_fun hEq ((Classical.choose hN).symm y)).symm.trans
        ((Classical.choose hN).apply_symm_apply y)
    · exact hjr
  · intro i
    fin_cases i
    · exact lf
    · obtain ⟨e,he⟩ := hN
      change (stripJetOperator 0 N.model.planes 4 (N.symbol δ)).IsFredholm
      rw [← he]
      exact e.isFredholm
    · exact rf
  · have hmid : Module.finrank ℝ (L 1).ker = 0 := by
      change Module.finrank ℝ (stripJetOperator 0 N.model.planes 4 (N.symbol δ)).ker = 0
      rw [LinearMap.ker_eq_bot.mpr hN.bijective.1]
      simp
    rw [Fin.sum_univ_three,hmid,add_zero]
    exact (add_le_add ll rl).trans (by norm_num)

end JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.exists_actualOrdinaryLocalModels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.exists_actualOrdinaryLocalModels
