module

public import JainFirst.Pairwise.NativeCylindricalBrokenCharacters
public import JainFirst.Pairwise.NativeCylindricalFactorRemainingGeometry
public import JainFirst.Pairwise.NativeStageActualArea
public import JainFirst.Pairwise.CylindricalGraphBraneAttachment
public import JainFirst.Unconditional.CrossBlock.Energy.PairMonotoneDiscs
public import JainFirst.Unconditional.CrossBlock.Energy.LowerFactor
public import JainFirst.Native.BlockC2RelativeLinearity
import all JainFirst.Pairwise.NativeCylindricalBrokenCharactersUpper
import all JainFirst.Pairwise.NativeCylindricalTraceArea
import all JainFirst.Pairwise.NativeStageAreaSupport
import all JainFirst.Native.BlockC2RelativeNaturality
import all TauCeti.Topology.Category.TopPair
import all Mathlib.Topology.Category.TopPair

/-!
# Actual upper integration retains the trace and every original remaining sphere

The original upper degree reader already fills the omitted selected pair by
one fixed point of its original graph stage. Its differential contributes
zero area. Splitting the actual product form and applying relative
integration naturality identifies the full upper area with the complete
trace area plus the original full-stage area of this same reader.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCollaredAreaDegree

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open GraphTrace NativeCylindricalReindex NativeCylindricalGraph
open CylindricalGraphBraneAttachment NativeCylindricalBroken.Characters
open GraphCoefficients.NativeStageSupport GraphCoefficients.NativeStageArea
open JainFirst.Unconditional.CrossBlock JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 16

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {E : Type} [Fintype E] [DecidableEq E] (edge : E)

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "IG" => sphereProductModel (Dart E)
local notation "IR" => sphereProductModel RD
local notation "IT" => ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "IA" => ModelWithCorners.prod IT IR
local notation "Form" => nativeLiftedCollarForm.prod (sphereProductForm RD)

/-- The existing original remaining-coordinate reader is smooth. -/
theorem upperRemainingAssembly_smooth (s : Finset E) :
    ContMDiff IA IG ∞ (upperRemainingAssembly edge s) :=
  (contMDiff_assemble edge).comp (contMDiff_const.prodMk contMDiff_snd)

/-- Its frozen selected pair contributes zero to the actual pulled-back
form; all remaining original coordinates keep their original areas. -/
theorem upperRemainingAssembly_mpullback (s : Finset E) :
    mpullback IA IG (upperRemainingAssembly edge s)
      (sphereProductForm (Dart E)).val =
        mpullback IA IR Prod.snd (sphereProductForm RD).val := by
  let anchor := GraphCoefficients.stageAssembly s
    (fun _ ↦ (NativeTorusWeights.nativePole false, 1, 1))
  let f : Target → (UnitSphere × UnitSphere) × (RD → UnitSphere) :=
    fun z ↦ ((anchor (edge, false), anchor (edge, true)), z.2)
  have hf : ContMDiff IA (compactModel edge) ∞ f :=
    contMDiff_const.prodMk contMDiff_snd
  have hform : mpullback (compactModel edge) IG (assemble edge)
      (sphereProductForm (Dart E)).val = (compactForm edge).val := by
    simpa only [SmoothForm.coe_mpullback] using congrArg Subtype.val (assemble_mpullback edge)
  change mpullback IA IG (assemble edge ∘ f) _ = _
  rw [mpullback_comp (hf.mdifferentiable (by simp))
    ((contMDiff_assemble edge).mdifferentiable (by simp)), hform]
  change mpullback IA (compactModel edge)
    (fun z : Target ↦ ((anchor (edge, false), anchor (edge, true)), z.2))
    ((sphereAreaForm.prod sphereAreaForm).prod (sphereProductForm RD)).val = _
  rw [mpullback_prodMk_twoForm contMDiff_const contMDiff_snd,
    mpullback_const_twoForm', zero_add]

variable {V : Type} [Fintype V]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (P : StripData (sphereProductForm (Dart E)))
  {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (s : Finset E)

local instance upperAreaTraceCharts : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance upperAreaTraceManifold :
    IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local notation "L" => cobordismFixedBoundaryLower profile
  (compactSupport edge (chordFinalLower P G.vertexConstraint))
local notation "U" => cobordismFixedBoundaryUpper hR (remainingStage edge s)
local notation "j₀" => lowerEmbedding G φ edge P hprofile
local notation "j₁" => upperEmbedding edge hR s
local notation "hj₀" => lowerEmbedding_range G φ edge P hprofile
local notation "hj₁" => upperEmbedding_range edge hR s
local notation "hL₀" => lowerEmbedding_isLagrangian G φ edge P hprofile
local notation "hL₁" => upperEmbedding_isLagrangian edge hR s

/-- The actual full-product upper area is the sum of its literal trace
area and the original graph-stage area of the already chosen remaining
coordinate reader. This holds on every integral relative class. -/
theorem pairDiscArea_upper_eq_trace_add_originalStage
    (B : DiscClass (M := Target) (stripLabels L U true)) :
    pairDiscArea RD j₀ j₁ hj₀ hj₁ hL₀ hL₁ true B =
      cylindricalTraceRelativeArea hR (Fact.out (p := R < 1 / 8))
        (TopPair.singularHomologyMap (upperTraceProjection edge hR s) Zₘ 2 B) +
      nativeStageSupportArea s
        (TopPair.singularHomologyMap (upperRemainingPair edge hR s) Zₘ 2 B) := by
  let hsmall : R < 1 / 8 := Fact.out
  let c₁ := pairLabelCharts RD j₀ j₁ hj₀ hj₁ 1
  have := pairLabel_isManifold RD j₀ j₁ hj₀ hj₁ 1
  have := pairLabel_sigmaCompact RD j₀ j₁ hj₀ hj₁ 1
  let := nativeStageSupportCharts s
  have := nativeStageSupport_isManifold s
  have := nativeStageSupport_sigmaCompactSpace s
  have := (isClosed_cylindricalTrace hR (by linarith)).sigmaCompactSpace
  let i : nativeTwoLabels L U 1 → Target := Subtype.val
  have hi : ContMDiff (pairBrane RD j₀ j₁ 1).model IA ∞ i :=
    (pairLabel_isSmoothEmbedding RD j₀ j₁ hj₀ hj₁ 1).contMDiff
  let tr : nativeTwoLabels L U 1 → cylindricalTrace hR :=
    fun z ↦ ⟨z.val.1, z.property.1⟩
  let st : nativeTwoLabels L U 1 → edgeStage s :=
    fun z ↦ ⟨upperRemainingAssembly edge s z.val,
      upperRemainingAssembly_mem edge hR s z.val z.property⟩
  have htr : ContMDiff (pairBrane RD j₀ j₁ 1).model
      (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ tr :=
    (cylindricalTraceSmoothAtlas_isLagrangian hR hsmall).isSmoothEmbedding.contMDiff_iff_comp.mpr
      (contMDiff_fst.comp hi)
  have hst : ContMDiff (pairBrane RD j₀ j₁ 1).model (nativeStageModel s) ∞ st :=
    (NativeCylindricalFactor.remainingNativeStage_support_isSmoothEmbedding s).contMDiff_iff_comp.mpr
      ((upperRemainingAssembly_smooth edge s).comp hi)
  let a : SmoothTwoForm IA Target :=
    SmoothForm.mpullback Prod.fst contMDiff_fst nativeLiftedCollarForm
  let b : SmoothTwoForm IA Target :=
    SmoothForm.mpullback (upperRemainingAssembly edge s)
      (upperRemainingAssembly_smooth edge s) (sphereProductForm (Dart E))
  have ha_val : a.val = mpullback IA IT Prod.fst nativeLiftedCollarForm.val :=
    SmoothForm.coe_mpullback Prod.fst contMDiff_fst nativeLiftedCollarForm
  have hb_val : b.val = mpullback IA IG (upperRemainingAssembly edge s)
      (sphereProductForm (Dart E)).val :=
    SmoothForm.coe_mpullback (upperRemainingAssembly edge s)
      (upperRemainingAssembly_smooth edge s) (sphereProductForm (Dart E))
  have ha : mextDeriv a.val = 0 := (SmoothForm.isClosed_def _).mp
    (cylindricalTraceAmbientForm_isSymplectic.isClosed.mpullback _ contMDiff_fst)
  have hb : mextDeriv b.val = 0 := (SmoothForm.isClosed_def _).mp
    ((sphereProductForm_isSymplectic (Dart E)).isClosed.mpullback _
      (upperRemainingAssembly_smooth edge s))
  have hvanA : mpullback (pairBrane RD j₀ j₁ 1).model IA i a.val = 0 := by
    rw [ha_val, ← mpullback_comp (hi.mdifferentiable (by simp)) mdifferentiable_fst]
    change mpullback (pairBrane RD j₀ j₁ 1).model IT
      ((Subtype.val : cylindricalTrace hR → _) ∘ tr) _ = 0
    rw [mpullback_comp (htr.mdifferentiable (by simp))
      ((contMDiff_cylindricalTrace_inclusion hR hsmall).mdifferentiable (by simp)),
      cylindricalTrace_pullback_zero hR hsmall, mpullback_zero]
  have hvanB : mpullback (pairBrane RD j₀ j₁ 1).model IA i b.val = 0 := by
    rw [hb_val, ← mpullback_comp (hi.mdifferentiable (by simp))
      ((upperRemainingAssembly_smooth edge s).mdifferentiable (by simp))]
    change mpullback (pairBrane RD j₀ j₁ 1).model IG
      ((Subtype.val : edgeStage s → _) ∘ st) _ = 0
    rw [mpullback_comp (hst.mdifferentiable (by simp))
      ((support_inclusion_smooth s).mdifferentiable (by simp)),
      support_form_zero s, mpullback_zero]
  have hForm : Form = a + b := by
    apply Subtype.ext
    simp only [SmoothForm.add_toRoughForm, ha_val, hb_val,
      upperRemainingAssembly_mpullback edge s, SmoothTwoForm.prod_def,
      SmoothForm.coe_mpullback]
  let relabel := TopPair.ofSubsetMap (𝟙 (TopCat.of Target))
    (stripLabel_mapsTo_nativeTwoLabels RD true (L₀ := L) (L₁ := U))
  let B₁ := TopPair.singularHomologyMap relabel Zₘ 2 B
  have hA : relativeArea hi IsEmbedding.subtypeVal a ha hvanA B₁ =
      cylindricalTraceRelativeArea hR hsmall
        (TopPair.singularHomologyMap (upperTraceProjection edge hR s) Zₘ 2 B) := by
    have hn := relativeArea_naturality hi IsEmbedding.subtypeVal
      (contMDiff_cylindricalTrace_inclusion hR hsmall) IsEmbedding.subtypeVal
      contMDiff_fst htr (g := tr) rfl a ha hvanA
      nativeLiftedCollarForm cylindricalTraceAmbientForm_closed
      (cylindricalTrace_pullback_zero hR hsmall) ha_val.symm
    have hm : relabel ≫ continuousRelativePairMap hi IsEmbedding.subtypeVal
        (contMDiff_cylindricalTrace_inclusion hR hsmall) IsEmbedding.subtypeVal
        contMDiff_fst htr (g := tr) rfl = upperTraceProjection edge hR s :=
      TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)
    have hh := ConcreteCategory.congr_hom hn B₁
    rw [ModuleCat.comp_apply] at hh
    dsimp only [B₁] at hh
    have hcomp := ConcreteCategory.congr_hom
      (congrArg (fun f ↦ TopPair.singularHomologyMap f Zₘ 2) hm) B
    simp only [TopPair.singularHomologyMap_comp, ModuleCat.comp_apply] at hcomp
    exact hh.symm.trans
      (congrArg (fun q ↦ cylindricalTraceRelativeArea hR hsmall q) hcomp)
  have hB : relativeArea hi IsEmbedding.subtypeVal b hb hvanB B₁ =
      nativeStageSupportArea s
        (TopPair.singularHomologyMap (upperRemainingPair edge hR s) Zₘ 2 B) := by
    have hn := relativeArea_naturality hi IsEmbedding.subtypeVal
      (support_inclusion_smooth s) IsEmbedding.subtypeVal
      (upperRemainingAssembly_smooth edge s) hst (g := st) rfl b hb hvanB
      (sphereProductForm (Dart E))
      ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic (Dart E)).isClosed)
      (support_form_zero s) hb_val.symm
    have hm : relabel ≫ continuousRelativePairMap hi IsEmbedding.subtypeVal
        (support_inclusion_smooth s) IsEmbedding.subtypeVal
        (upperRemainingAssembly_smooth edge s) hst (g := st) rfl = upperRemainingPair edge hR s :=
      TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)
    have hh := ConcreteCategory.congr_hom hn B₁
    rw [ModuleCat.comp_apply] at hh
    dsimp only [B₁] at hh
    have hcomp := ConcreteCategory.congr_hom
      (congrArg (fun f ↦ TopPair.singularHomologyMap f Zₘ 2) hm) B
    simp only [TopPair.singularHomologyMap_comp, ModuleCat.comp_apply] at hcomp
    exact hh.symm.trans (congrArg (fun q ↦ nativeStageSupportArea s q) hcomp)
  have hadd := relativeArea_add hi IsEmbedding.subtypeVal a b ha hb hvanA hvanB B₁
  rw [hA, hB] at hadd
  change relativeArea hi IsEmbedding.subtypeVal (Form) (nativeForm_closed RD)
    (pairLabel_pullback_zero RD j₀ j₁ hj₀ hj₁ hL₀ hL₁ 1) B₁ = _
  simpa only [← hForm] using hadd

end JainFirst.Unconditional.ContinuationCollaredAreaDegree
