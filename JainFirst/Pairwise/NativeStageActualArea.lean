module

public import JainFirst.Native.RelativeAreaFiniteSum
public import JainFirst.Pairwise.NativeStageDegreeArea
public import JainFirst.Pairwise.NativeStageAreaSupport
import all JainFirst.Native.BlockC2RelativeNaturality
import all JainFirst.AntidiagonalRelativeArea
import all JainFirst.EquatorRelativeArea
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.TiltedTorusEmbeddings

/-!
# Actual product integration on every compact native stage

Actual smooth antidiagonal/equator squares and finite form additivity identify the original
product-form integration with its projected integration pairings. Transport through the actual
support isomorphism then proves area equals 2π times the already chosen total native degree. No
area normalization is assumed.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Classical Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.GraphCoefficients.NativeStageArea

open Floer Floer.V4 Native.Slice.Block NativeStageSupport
open scoped BigOperators ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Rₘ" => ModuleCat.of ℤ ℝ
local notation "I₂" => ModelWithCorners.prod (𝓡 2) (𝓡 2)

/-- Smoothness of the literal antidiagonal parametrization. -/
theorem stageAntidiagonal_smooth :
    ContMDiff (𝓡 2) I₂ ∞ (fun p : UnitSphere ↦ (p,-p)) :=
  isLagrangianEmbedding_antidiagonal.isSmoothEmbedding.contMDiff

/-- The public native equator parametrization retains its original sphere readout. -/
theorem stageEquatorBraneParam_apply (w : Circle) :
    equatorBraneParam w = OnePoint.homeomorphSphere ((w : ℂ) : OnePoint ℂ) := by
  unfold equatorBraneParam roundCircleInclusion
  rfl

/-- The actual smooth embedded round-circle pair in its native sphere. -/
abbrev stageEquatorRoundPair : TopPair.{0} :=
  TopPair.of (X := TopCat.of UnitSphere) (A := TopCat.of Circle)
    (TopCat.ofHom ⟨equatorBraneParam, contMDiff_equatorBraneParam.continuous⟩)
    isEmbedding_equatorBraneParam

/-- The literal sphere homeomorphism compares the two presentations of the equator. -/
def stageEquatorRoundPairIso : equatorSpherePair ≅ stageEquatorRoundPair := by
  refine (TopPair.ofSubsetIso (X := TopCat.of (OnePoint ℂ)) (Y := TopCat.of UnitSphere)
    (B := sphereEquator) (B' := Set.range stageEquatorRoundPair.map)
    OnePoint.homeomorphSphere ?_) ≪≫ (TopPair.isoOfSubsetRange stageEquatorRoundPair).symm
  intro x
  change (∃ w : Circle, ((w : ℂ) : OnePoint ℂ) = x) ↔
    ∃ w : Circle, equatorBraneParam w = OnePoint.homeomorphSphere x
  simp only [stageEquatorBraneParam_apply]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, congrArg OnePoint.homeomorphSphere hw⟩,
    fun ⟨w, hw⟩ ↦ ⟨w, OnePoint.homeomorphSphere.injective hw⟩⟩

theorem stageEquatorRoundPairIso_hom_fst :
    TopPair.Hom.fst stageEquatorRoundPairIso.hom =
      TopCat.ofHom (OnePoint.homeomorphSphere : C(OnePoint ℂ, UnitSphere)) := by
  unfold stageEquatorRoundPairIso
  erw [Iso.trans_hom, TopPair.Hom.fst_comp, TopPair.ofSubsetIso_hom,
    TopPair.ofSubsetMap_fst]
  change TopCat.ofHom (OnePoint.homeomorphSphere : C(OnePoint ℂ, UnitSphere)) ≫
    TopPair.Hom.fst stageEquatorRoundPair.isoOfSubsetRange.inv = _
  rw [TopPair.isoOfSubsetRange_inv_fst]
  exact Category.comp_id
    (TopCat.ofHom (OnePoint.homeomorphSphere : C(OnePoint ℂ, UnitSphere)))

theorem stageEquator_form_zero :
    mpullback (𝓡 1) (𝓡 2) equatorBraneParam sphereAreaForm.val = 0 := by
  funext w
  apply ContinuousAlternatingMap.eq_zero_of_finrank_lt
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) < Fintype.card (Fin 2)
  simp

/-- This actual round-circle integration is exactly the existing Riemann-sphere
relative area, after the literal induced pair map. -/
theorem stageEquatorArea_restriction :
    TopPair.singularHomologyMap stageEquatorRoundPairIso.hom Zₘ 2 ≫
      relativeArea contMDiff_equatorBraneParam isEmbedding_equatorBraneParam sphereAreaForm
        ((SmoothForm.isClosed_def _).mp isSymplectic_sphereAreaForm.isClosed)
        stageEquator_form_zero = equatorRelativeArea := by
  unfold stageEquatorRoundPairIso stageEquatorRoundPair equatorRelativeArea
    roundCirclePairIso roundArea equatorBraneParam
  rfl

variable {E : Type} [Fintype E] [DecidableEq E]

def stageReadEdge (e : E) (x : Ambient E) : UnitSphere × UnitSphere :=
  (x (e, false), x (e, true))

omit [DecidableEq E] in
theorem stageReadEdge_smooth (e : E) :
    ContMDiff (sphereProductModel (Dart E)) I₂ ∞ (stageReadEdge e) :=
  contMDiff_apply.prodMk contMDiff_apply

def stageDartForm (d : Dart E) :
    SmoothTwoForm (sphereProductModel (Dart E)) (Ambient E) :=
  SmoothForm.mpullback (fun x : Ambient E ↦ x d) contMDiff_apply sphereAreaForm

def stageEdgeForm (e : E) :
    SmoothTwoForm (sphereProductModel (Dart E)) (Ambient E) :=
  SmoothForm.mpullback (stageReadEdge e) (stageReadEdge_smooth e)
    (sphereAreaForm.prod sphereAreaForm)

omit [DecidableEq E] in
theorem stageEdgeForm_eq_dart_sum (e : E) :
    stageEdgeForm e = stageDartForm (e,false) + stageDartForm (e,true) := by
  rw [stageEdgeForm, SmoothTwoForm.prod_def, map_add,
    SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback]
  rfl

omit [DecidableEq E] in
theorem stageEdgeForm_sum :
    (∑ e : E, stageEdgeForm e) = sphereProductForm (Dart E) := by
  unfold sphereProductForm
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  rw [stageEdgeForm_eq_dart_sum, Fintype.sum_bool]
  exact add_comm _ _

omit [DecidableEq E] in
theorem stageDartForm_closed (d : Dart E) :
    mextDeriv (stageDartForm d).val = 0 :=
  (SmoothForm.isClosed_def _).mp
    (isSymplectic_sphereAreaForm.isClosed.mpullback _ contMDiff_apply)

omit [DecidableEq E] in
theorem stageEdgeForm_closed (e : E) :
    mextDeriv (stageEdgeForm e).val = 0 :=
  (SmoothForm.isClosed_def _).mp
    (isSymplectic_sphereProduct.isClosed.mpullback _ (stageReadEdge_smooth e))

def stageActiveRead (s : Finset E) (e : E) (he : e ∈ s)
    (p : NativeStageCarrier s) : UnitSphere := p.1 ⟨e, he⟩

theorem stageActiveRead_smooth (s : Finset E) (e : E) (he : e ∈ s) :
    ContMDiff (nativeStageModel s) (𝓡 2) ∞ (stageActiveRead s e he) :=
  contMDiff_apply.comp contMDiff_fst

omit [Fintype E] in
theorem stage_active_square (s : Finset E) (e : E) (he : e ∈ s) :
    stageReadEdge e ∘ nativeStageParam s =
      (fun p : UnitSphere ↦ (p,-p)) ∘ stageActiveRead s e he := by
  funext p
  apply Prod.ext <;> simp [stageReadEdge, nativeStageParam, stageActiveRead, he]

def stageCircleRead (s : Finset E) (e : E) (he : e ∉ s) (b : Bool)
    (p : NativeStageCarrier s) : Circle := p.2 ⟨(e,b), he⟩

theorem stageCircleRead_smooth (s : Finset E) (e : E) (he : e ∉ s) (b : Bool) :
    ContMDiff (nativeStageModel s) (𝓡 1) ∞ (stageCircleRead s e he b) :=
  contMDiff_apply.comp contMDiff_snd

omit [Fintype E] in
theorem stage_circle_square (s : Finset E) (e : E) (he : e ∉ s) (b : Bool) :
    (fun x : Ambient E ↦ x (e,b)) ∘ nativeStageParam s =
      equatorBraneParam ∘ stageCircleRead s e he b := by
  funext p
  simp only [Function.comp_apply, nativeStageParam, dite_eq_right he]
  rfl

theorem stageDartForm_vanish (s : Finset E) (e : E) (he : e ∉ s) (b : Bool) :
    mpullback (nativeStageModel s) (sphereProductModel (Dart E))
      (nativeStageParam s) (stageDartForm (e,b)).val = 0 := by
  have heval : ContMDiff (sphereProductModel (Dart E)) (𝓡 2) ∞
      (fun x : Ambient E ↦ x (e,b)) := contMDiff_apply
  rw [stageDartForm, SmoothForm.coe_mpullback,
    ← mpullback_comp ((contMDiff_nativeStageParam s).mdifferentiable (by simp))
      (heval.mdifferentiable (by simp)), stage_circle_square s e he b,
    mpullback_comp ((stageCircleRead_smooth s e he b).mdifferentiable (by simp))
      (contMDiff_equatorBraneParam.mdifferentiable (by simp)),
    stageEquator_form_zero, mpullback_zero]

theorem stageEdgeForm_vanish (s : Finset E) (e : E) :
    mpullback (nativeStageModel s) (sphereProductModel (Dart E))
      (nativeStageParam s) (stageEdgeForm e).val = 0 := by
  by_cases he : e ∈ s
  · rw [stageEdgeForm, SmoothForm.coe_mpullback,
      ← mpullback_comp ((contMDiff_nativeStageParam s).mdifferentiable (by simp))
        ((stageReadEdge_smooth e).mdifferentiable (by simp)), stage_active_square s e he,
      mpullback_comp ((stageActiveRead_smooth s e he).mdifferentiable (by simp))
        (stageAntidiagonal_smooth.mdifferentiable (by simp)),
      mpullback_sphereProduct_antidiagonal, mpullback_zero]
  · rw [stageEdgeForm_eq_dart_sum, SmoothForm.add_toRoughForm, mpullback_add,
      stageDartForm_vanish s e he false, stageDartForm_vanish s e he true, add_zero]

theorem embedded_active_pair_eq (s : Finset E) (e : E) (he : e ∈ s) :
    continuousRelativePairMap (contMDiff_nativeStageParam s)
        (nativeStageParam_isLagrangianEmbedding s).isSmoothEmbedding.isEmbedding
        stageAntidiagonal_smooth (isEmbedding_graph continuous_neg)
        (stageReadEdge_smooth e) (stageActiveRead_smooth s e he)
        (stage_active_square s e he) =
      nativeStageSupportMap s ≫ stageAntidiagonalPairMap s e he := by
  apply TopPair.hom_ext_of_fst
  unfold continuousRelativePairMap
  rw [TopPair.Hom.fst_comp, nativeStageSupportMap_fst]
  exact (Category.id_comp
    (TopCat.ofHom (X := TopCat.of (Ambient E))
      (Y := TopCat.of (UnitSphere × UnitSphere))
      ((ContinuousMap.eval (e,false)).prodMk (ContinuousMap.eval (e,true))))).symm

theorem embedded_circle_pair_eq (s : Finset E) (e : E) (he : e ∉ s) (b : Bool) :
    continuousRelativePairMap (contMDiff_nativeStageParam s)
        (nativeStageParam_isLagrangianEmbedding s).isSmoothEmbedding.isEmbedding
        contMDiff_equatorBraneParam isEmbedding_equatorBraneParam
        contMDiff_apply (stageCircleRead_smooth s e he b)
        (stage_circle_square s e he b) =
      nativeStageSupportMap s ≫ stageEquatorPairMap s e he b ≫ stageEquatorRoundPairIso.hom := by
  apply TopPair.hom_ext_of_fst
  unfold continuousRelativePairMap
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, stageEquatorRoundPairIso_hom_fst,
    nativeStageSupportMap_fst]
  dsimp only [stageEquatorPairMap]
  erw [TopPair.ofSubsetMap_fst]
  apply TopCat.ext
  intro x
  erw [TopCat.comp_app, TopCat.comp_app, TopCat.id_app]
  change x (e,b) = OnePoint.homeomorphSphere (OnePoint.homeomorphSphere.symm (x (e,b)))
  exact (OnePoint.homeomorphSphere.apply_symm_apply _).symm

theorem nativeStageEmbedded_edge_area_active (s : Finset E) (e : E) (he : e ∈ s)
    (B : ↥((nativeStageEmbeddedPair s).singularHomology Zₘ 2)) :
    relativeArea (contMDiff_nativeStageParam s)
        (nativeStageParam_isLagrangianEmbedding s).isSmoothEmbedding.isEmbedding
        (stageEdgeForm e) (stageEdgeForm_closed e) (stageEdgeForm_vanish s e) B =
      antidiagonalRelativeArea
        (TopPair.singularHomologyMap (stageAntidiagonalPairMap s e he) Zₘ 2
          (TopPair.singularHomologyMap (nativeStageSupportMap s) Zₘ 2 B)) := by
  have h := relativeArea_naturality (contMDiff_nativeStageParam s)
    (nativeStageParam_isLagrangianEmbedding s).isSmoothEmbedding.isEmbedding
    contMDiff_antidiagonal (isEmbedding_graph continuous_neg)
    (stageReadEdge_smooth e) (stageActiveRead_smooth s e he) (stage_active_square s e he)
    (stageEdgeForm e) (stageEdgeForm_closed e) (stageEdgeForm_vanish s e)
    (sphereAreaForm.prod sphereAreaForm)
    ((SmoothForm.isClosed_def _).mp isSymplectic_sphereProduct.isClosed)
    mpullback_sphereProduct_antidiagonal
    (by rw [stageEdgeForm, SmoothForm.coe_mpullback])
  have harea :
      relativeArea contMDiff_antidiagonal (isEmbedding_graph continuous_neg)
        (sphereAreaForm.prod sphereAreaForm)
        ((SmoothForm.isClosed_def _).mp isSymplectic_sphereProduct.isClosed)
        mpullback_sphereProduct_antidiagonal = antidiagonalRelativeArea := by
    unfold antidiagonalRelativeArea
    rfl
  rw [harea] at h
  have hfunctional :
      relativeArea (contMDiff_nativeStageParam s)
          (nativeStageParam_isLagrangianEmbedding s).isSmoothEmbedding.isEmbedding
          (stageEdgeForm e) (stageEdgeForm_closed e) (stageEdgeForm_vanish s e) =
        TopPair.singularHomologyMap (nativeStageSupportMap s) Zₘ 2 ≫
          TopPair.singularHomologyMap (stageAntidiagonalPairMap s e he) Zₘ 2 ≫
            antidiagonalRelativeArea := by
    rw [embedded_active_pair_eq, TopPair.singularHomologyMap_comp,
      Category.assoc] at h
    exact h.symm
  simpa only [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom hfunctional B

theorem nativeStageEmbedded_dart_area (s : Finset E) (e : E) (he : e ∉ s) (b : Bool)
    (B : ↥((nativeStageEmbeddedPair s).singularHomology Zₘ 2)) :
    relativeArea (contMDiff_nativeStageParam s)
        (nativeStageParam_isLagrangianEmbedding s).isSmoothEmbedding.isEmbedding
        (stageDartForm (e,b)) (stageDartForm_closed (e,b))
        (stageDartForm_vanish s e he b) B =
      equatorRelativeArea
        (TopPair.singularHomologyMap (stageEquatorPairMap s e he b) Zₘ 2
          (TopPair.singularHomologyMap (nativeStageSupportMap s) Zₘ 2 B)) := by
  have h := relativeArea_naturality (contMDiff_nativeStageParam s)
    (nativeStageParam_isLagrangianEmbedding s).isSmoothEmbedding.isEmbedding
    contMDiff_equatorBraneParam isEmbedding_equatorBraneParam
    contMDiff_apply (stageCircleRead_smooth s e he b) (stage_circle_square s e he b)
    (stageDartForm (e,b)) (stageDartForm_closed (e,b)) (stageDartForm_vanish s e he b)
    sphereAreaForm ((SmoothForm.isClosed_def _).mp isSymplectic_sphereAreaForm.isClosed)
    stageEquator_form_zero
    (by rw [stageDartForm, SmoothForm.coe_mpullback])
  have hB := ConcreteCategory.congr_hom h B
  rw [embedded_circle_pair_eq, TopPair.singularHomologyMap_comp,
    TopPair.singularHomologyMap_comp, ModuleCat.comp_apply, ModuleCat.comp_apply] at hB
  have harea := ConcreteCategory.congr_hom stageEquatorArea_restriction
    (TopPair.singularHomologyMap (stageEquatorPairMap s e he b) Zₘ 2
      (TopPair.singularHomologyMap (nativeStageSupportMap s) Zₘ 2 B))
  rw [ModuleCat.comp_apply] at harea
  exact hB.symm.trans harea

/-- Total physical product-form integration on the existing native stage embedding
is the sum of its literal projected relative integration pairings. -/
theorem nativeStageEmbeddedArea_eq_factorwise (s : Finset E)
    (B : ↥((nativeStageEmbeddedPair s).singularHomology Zₘ 2)) :
    relativeArea (contMDiff_nativeStageParam s)
        (nativeStageParam_isLagrangianEmbedding s).isSmoothEmbedding.isEmbedding
        (sphereProductForm (Dart E))
        ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic (Dart E)).isClosed)
        (nativeStageEmbedded_form_zero s) B =
      stageFactorwiseArea s (TopPair.singularHomologyMap (nativeStageSupportMap s) Zₘ 2 B) := by
  have hsum := relativeArea_fintype_sum (contMDiff_nativeStageParam s)
    (nativeStageParam_isLagrangianEmbedding s).isSmoothEmbedding.isEmbedding
    stageEdgeForm stageEdgeForm_closed (stageEdgeForm_vanish s) B
  have htotal :
      relativeArea (contMDiff_nativeStageParam s)
          (nativeStageParam_isLagrangianEmbedding s).isSmoothEmbedding.isEmbedding
          (sphereProductForm (Dart E))
          ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic (Dart E)).isClosed)
          (nativeStageEmbedded_form_zero s) B =
        ∑ e : E, relativeArea (contMDiff_nativeStageParam s)
          (nativeStageParam_isLagrangianEmbedding s).isSmoothEmbedding.isEmbedding
          (stageEdgeForm e) (stageEdgeForm_closed e) (stageEdgeForm_vanish s e) B := by
    simpa only [stageEdgeForm_sum] using hsum
  rw [htotal]
  change _ = (∑ e : E, stageFactorArea s e)
    (TopPair.singularHomologyMap (nativeStageSupportMap s) Zₘ 2 B)
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e ∈ s
  · rw [stageFactorArea, dite_eq_left he]
    exact nativeStageEmbedded_edge_area_active s e he B
  · rw [stageFactorArea, dite_eq_right he]
    have hadd := relativeArea_add
      (contMDiff_nativeStageParam s)
      (nativeStageParam_isLagrangianEmbedding s).isSmoothEmbedding.isEmbedding
      (stageDartForm (e,false)) (stageDartForm (e,true))
      (stageDartForm_closed (e,false)) (stageDartForm_closed (e,true))
      (stageDartForm_vanish s e he false) (stageDartForm_vanish s e he true) B
    have hedge :
        relativeArea (contMDiff_nativeStageParam s)
            (nativeStageParam_isLagrangianEmbedding s).isSmoothEmbedding.isEmbedding
            (stageEdgeForm e) (stageEdgeForm_closed e) (stageEdgeForm_vanish s e) B =
          relativeArea (contMDiff_nativeStageParam s)
              (nativeStageParam_isLagrangianEmbedding s).isSmoothEmbedding.isEmbedding
              (stageDartForm (e,false)) (stageDartForm_closed (e,false))
              (stageDartForm_vanish s e he false) B +
            relativeArea (contMDiff_nativeStageParam s)
              (nativeStageParam_isLagrangianEmbedding s).isSmoothEmbedding.isEmbedding
              (stageDartForm (e,true)) (stageDartForm_closed (e,true))
              (stageDartForm_vanish s e he true) B := by
      simpa only [stageEdgeForm_eq_dart_sum] using hadd
    rw [hedge]
    simp only [LinearMap.add_apply, LinearMap.comp_apply]
    exact congrArg₂ (· + ·) (nativeStageEmbedded_dart_area s e he false B)
      (nativeStageEmbedded_dart_area s e he true B)

/-- The native embedding-pair area, transferred only through the actual
identity-on-ambient support isomorphism. It is not defined by the degree. -/
def nativeStageRelativeArea (s : Finset E) :
    (stagePair s).singularHomology Zₘ 2 ⟶ Rₘ :=
  TopPair.singularHomologyMap (nativeStageSupportIso s).inv Zₘ 2 ≫
    relativeArea (contMDiff_nativeStageParam s)
      (nativeStageParam_isLagrangianEmbedding s).isSmoothEmbedding.isEmbedding
      (sphereProductForm (Dart E))
      ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic (Dart E)).isClosed)
      (nativeStageEmbedded_form_zero s)

/-- The actual arbitrary compact-stage product integration has exactly the
normalization of the already chosen native integer degree on every relative class. -/
theorem nativeStageRelativeArea_eq_two_pi_mul_sum_stageDegrees (s : Finset E)
    (B : ↥((stagePair s).singularHomology Zₘ 2)) :
    nativeStageRelativeArea s B =
      (2 * Real.pi) * ((∑ e : E, stageDegrees s B e : ℤ) : ℝ) := by
  let a := TopPair.singularHomologyMap (nativeStageSupportIso s).inv Zₘ 2 B
  have ha : TopPair.singularHomologyMap (nativeStageSupportMap s) Zₘ 2 a = B := by
    change TopPair.singularHomologyMap (nativeStageSupportIso s).hom Zₘ 2
      (TopPair.singularHomologyMap (nativeStageSupportIso s).inv Zₘ 2 B) = B
    rw [← ModuleCat.comp_apply, ← TopPair.singularHomologyMap_comp, Iso.inv_hom_id,
      TopPair.singularHomologyMap_id, ModuleCat.id_apply]
  rw [nativeStageRelativeArea, ModuleCat.comp_apply,
    nativeStageEmbeddedArea_eq_factorwise]
  change stageFactorwiseArea s (TopPair.singularHomologyMap (nativeStageSupportMap s) Zₘ 2 a) = _
  rw [ha,
    stageFactorwiseArea_eq_two_pi_mul_sum_stageDegrees]

def nativeStageSupportArea (s : Finset E) :
    letI := nativeStageSupportCharts s
    (stagePair s).singularHomology Zₘ 2 ⟶ Rₘ := by
  letI := nativeStageSupportCharts s
  letI := nativeStageSupport_isManifold s
  letI := nativeStageSupport_sigmaCompactSpace s
  exact relativeArea (support_inclusion_smooth s) Topology.IsEmbedding.subtypeVal
    (sphereProductForm (Dart E))
    ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic (Dart E)).isClosed)
    (support_form_zero s)

theorem nativeStage_support_square (s : Finset E) :
    letI := nativeStageSupportCharts s
    (id : Ambient E → Ambient E) ∘ nativeStageParam s =
      (Subtype.val : edgeStage s → Ambient E) ∘
        (nativeStageSupportDiffeomorph s).symm := by
  let := nativeStageSupportCharts s
  rw [← nativeStageSupportDiffeomorph_val s]
  funext p
  simp only [Function.comp_apply, id_eq, Diffeomorph.apply_symm_apply]

/-- The direct physical support-atlas integration is the preceding embedding-pair
integration; the identification is itself an actual smooth naturality square. -/
theorem nativeStageSupportArea_eq_nativeStageRelativeArea (s : Finset E) :
    nativeStageSupportArea s = nativeStageRelativeArea s := by
  let := nativeStageSupportCharts s
  let := nativeStageSupport_isManifold s
  let := nativeStageSupport_sigmaCompactSpace s
  apply (cancel_epi (TopPair.singularHomologyMap (nativeStageSupportIso s).hom Zₘ 2)).mp
  have h := relativeArea_naturality (contMDiff_nativeStageParam s)
    (nativeStageParam_isLagrangianEmbedding s).isSmoothEmbedding.isEmbedding
    (support_inclusion_smooth s) Topology.IsEmbedding.subtypeVal contMDiff_id
    (nativeStageSupportDiffeomorph s).symm.contMDiff (nativeStage_support_square s)
    (sphereProductForm (Dart E))
    ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic (Dart E)).isClosed)
    (nativeStageEmbedded_form_zero s)
    (sphereProductForm (Dart E))
    ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic (Dart E)).isClosed)
    (support_form_zero s) (mpullback_id _)
  have hmap : continuousRelativePairMap (contMDiff_nativeStageParam s)
      (nativeStageParam_isLagrangianEmbedding s).isSmoothEmbedding.isEmbedding
      (support_inclusion_smooth s) Topology.IsEmbedding.subtypeVal contMDiff_id
      (nativeStageSupportDiffeomorph s).symm.contMDiff (nativeStage_support_square s) =
        (nativeStageSupportIso s).hom := by
    apply TopPair.hom_ext_of_fst
    unfold continuousRelativePairMap
    change TopCat.ofHom (ContinuousMap.id (Ambient E)) =
      TopPair.Hom.fst (nativeStageSupportMap s)
    rw [nativeStageSupportMap_fst, TopCat.ofHom_id]
  rw [hmap] at h
  have hcancel :
      TopPair.singularHomologyMap (nativeStageSupportIso s).hom Zₘ 2 ≫
        TopPair.singularHomologyMap (nativeStageSupportIso s).inv Zₘ 2 = 𝟙 _ := by
    rw [← TopPair.singularHomologyMap_comp, Iso.hom_inv_id,
      TopPair.singularHomologyMap_id]
  rw [nativeStageRelativeArea, ← Category.assoc, hcancel, Category.id_comp]
  exact h

/-- Direct integration on the actual literal compact-stage support. -/
theorem nativeStageSupportArea_eq_two_pi_mul_sum_stageDegrees (s : Finset E)
    (B : ↥((stagePair s).singularHomology Zₘ 2)) :
    nativeStageSupportArea s B =
      (2 * Real.pi) * ((∑ e : E, stageDegrees s B e : ℤ) : ℝ) := by
  rw [nativeStageSupportArea_eq_nativeStageRelativeArea,
    nativeStageRelativeArea_eq_two_pi_mul_sum_stageDegrees]

end JainFirst.Pairwise.GraphCoefficients.NativeStageArea
