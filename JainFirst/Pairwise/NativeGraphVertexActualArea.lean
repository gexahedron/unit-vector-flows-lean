module

public import JainFirst.Pairwise.NativeVertexAreaSupport
public import JainFirst.Pairwise.NativeStageActualArea
public import JainFirst.Pairwise.NativeTrinePeriods
import all JainFirst.Native.BlockC2RelativeNaturality
import all JainFirst.TrineRelativeArea
import all JainFirst.Pairwise.NativeGraphDegrees
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians

/-!
# Actual product-form integration on the full graph vertex support

The original vertex parametrization is a product of the actual trine levels,
regrouped into the original dart coordinates. The original product form is the
sum of the actual vertex projection pullbacks. Relative integration naturality
and finite additivity therefore derive its normalization by the already chosen
native graph degree. No area or degree identity is a premise.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Classical Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.GraphCoefficients.NativeVertexArea

open Floer Floer.V4 Native.Slice.Block NativeTrineWeights NativeVertexSupport
open NativeStageArea

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Rₘ" => ModuleCat.of ℤ ℝ
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)

/-- The literal native trine inclusion, in its existing regular-level atlas. -/
theorem vertexTrine_inclusion_smooth :
    ContMDiff Iₜ I₃ ∞ (Subtype.val : TrineLevel → TrineProduct) :=
  isLagrangianEmbedding_trineLevel.isImmersion.contMDiff

/-- The actual local trine is Lagrangian for the same three-sphere product form. -/
theorem vertexTrine_form_zero :
    mpullback Iₜ I₃ (Subtype.val : TrineLevel → TrineProduct)
      trineProductForm.val = 0 := by
  have h := (SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff_mpullback_eq_zero
    (hσ := isSymplectic_trineProductForm.isNondegenerate)
    vertexTrine_inclusion_smooth).mp
      isLagrangianEmbedding_trineLevel.isLagrangianMap.isIsotropicMap
  simpa only [SmoothForm.coe_mpullback, Submodule.coe_zero] using
    congrArg (fun form : SmoothForm Iₜ TrineLevel ℝ 2 ↦ form.val) h

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ Iₜ)

omit [Fintype V] [DecidableEq E] in
/-- The existing actual three-coordinate projection is smooth. -/
theorem vertexProjection_smooth (v : V) :
    ContMDiff Iₛ I₃ ∞ (vertexProjection G φ v) := by
  change ContMDiff Iₛ I₃ ∞
    (fun x : Ambient E ↦ (x (φ v 0).val, x (φ v 1).val, x (φ v 2).val))
  exact contMDiff_apply.prodMk (contMDiff_apply.prodMk contMDiff_apply)

/-- One actual trine product-form summand on the original dart ambient. -/
def vertexFactorForm (v : V) : SmoothTwoForm Iₛ (Ambient E) :=
  SmoothForm.mpullback (vertexProjection G φ v) (vertexProjection_smooth G φ v)
    trineProductForm

omit [Fintype V] [DecidableEq E] in
theorem vertexFactorForm_eq_dart_sum (v : V) :
    vertexFactorForm G φ v = ∑ i : Fin 3, stageDartForm (φ v i).val := by
  rw [vertexFactorForm, trineProductForm, SmoothTwoForm.prod_def, map_add,
    SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback,
    SmoothTwoForm.prod_def, map_add, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_mpullback]
  simp only [Fin.sum_univ_three, add_assoc]
  rfl

omit [DecidableEq E] in
/-- Every original dart occurs once in its true vertex factor. -/
theorem vertexFactorForm_sum :
    (∑ v : V, vertexFactorForm G φ v) = sphereProductForm (Dart E) := by
  simp_rw [vertexFactorForm_eq_dart_sum]
  unfold sphereProductForm
  rw [← (vertexDartEquiv G φ).sum_comp, Fintype.sum_prod_type]
  rfl

omit [Fintype V] [DecidableEq E] in
theorem vertexFactorForm_closed (v : V) :
    mextDeriv (vertexFactorForm G φ v).val = 0 :=
  (SmoothForm.isClosed_def _).mp
    (isSymplectic_trineProductForm.isClosed.mpullback _ (vertexProjection_smooth G φ v))

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The projection square uses the original vertex embedding and the same trine factor. -/
theorem vertex_projection_square (v : V) :
    (vertexProjection G φ v) ∘ vertexBraneParam G φ =
      (Subtype.val : TrineLevel → TrineProduct) ∘
        (fun p : V → TrineLevel ↦ p v) := by
  funext p
  change (vertexBraneParam G φ p (φ v 0).val,
    vertexBraneParam G φ p (φ v 1).val,
    vertexBraneParam G φ p (φ v 2).val) = (p v).val
  simp only [vertexBraneParam_apply]
  rfl

omit [DecidableEq E] in
theorem vertexFactorForm_vanish (v : V) :
    mpullback Iᵥ Iₛ (vertexBraneParam G φ) (vertexFactorForm G φ v).val = 0 := by
  have hread : ContMDiff Iᵥ Iₜ ∞ (fun p : V → TrineLevel ↦ p v) := contMDiff_apply
  rw [vertexFactorForm, SmoothForm.coe_mpullback,
    ← mpullback_comp ((contMDiff_vertexBraneParam G φ).mdifferentiable (by simp))
      ((vertexProjection_smooth G φ v).mdifferentiable (by simp)),
    vertex_projection_square G φ v,
    mpullback_comp (hread.mdifferentiable (by simp))
      (vertexTrine_inclusion_smooth.mdifferentiable (by simp)),
    vertexTrine_form_zero, mpullback_zero]

omit [DecidableEq E] in
theorem embedded_vertex_projection_pair_eq (v : V) :
    continuousRelativePairMap (contMDiff_vertexBraneParam G φ)
        (isEmbedding_vertexBraneParam G φ)
        vertexTrine_inclusion_smooth Topology.IsEmbedding.subtypeVal
        (vertexProjection_smooth G φ v) (contMDiff_apply (i := v))
        (vertex_projection_square G φ v) =
      nativeVertexSupportMap G φ ≫ vertexPairProjection G φ v := by
  apply TopPair.hom_ext_of_fst
  unfold continuousRelativePairMap
  rw [TopPair.Hom.fst_comp, nativeVertexSupportMap_fst]
  dsimp only [vertexPairProjection]
  erw [TopPair.ofSubsetMap_fst]
  dsimp only [TopPair.ofHom, TopPair.Hom.fst]
  exact (Category.id_comp (TopCat.ofHom (vertexProjection G φ v))).symm

omit [DecidableEq E] in
/-- Actual relative integration of a summand is the actual trine integration
of its projected class, not a separately defined numerical functional. -/
theorem nativeVertexEmbedded_factor_area (v : V)
    (B : ↥((nativeVertexEmbeddedPair G φ).singularHomology Zₘ 2)) :
    relativeArea (contMDiff_vertexBraneParam G φ) (isEmbedding_vertexBraneParam G φ)
        (vertexFactorForm G φ v) (vertexFactorForm_closed G φ v)
        (vertexFactorForm_vanish G φ v) B =
      trineRelativeArea (TopPair.singularHomologyMap (vertexPairProjection G φ v) Zₘ 2
        (TopPair.singularHomologyMap (nativeVertexSupportMap G φ) Zₘ 2 B)) := by
  have hread : ContMDiff Iᵥ Iₜ ∞ (fun p : V → TrineLevel ↦ p v) := contMDiff_apply
  have h := relativeArea_naturality (contMDiff_vertexBraneParam G φ)
    (isEmbedding_vertexBraneParam G φ) vertexTrine_inclusion_smooth
    Topology.IsEmbedding.subtypeVal (vertexProjection_smooth G φ v) hread
    (vertex_projection_square G φ v)
    (vertexFactorForm G φ v) (vertexFactorForm_closed G φ v)
    (vertexFactorForm_vanish G φ v) trineProductForm
    ((SmoothForm.isClosed_def _).mp isSymplectic_trineProductForm.isClosed)
    vertexTrine_form_zero (by rw [vertexFactorForm, SmoothForm.coe_mpullback])
  have harea : relativeArea vertexTrine_inclusion_smooth Topology.IsEmbedding.subtypeVal
      trineProductForm
      ((SmoothForm.isClosed_def _).mp isSymplectic_trineProductForm.isClosed)
      vertexTrine_form_zero = trineRelativeArea := by
    unfold trineRelativeArea
    rfl
  rw [harea] at h
  have hfunctional :
      relativeArea (contMDiff_vertexBraneParam G φ) (isEmbedding_vertexBraneParam G φ)
          (vertexFactorForm G φ v) (vertexFactorForm_closed G φ v)
          (vertexFactorForm_vanish G φ v) =
        TopPair.singularHomologyMap (nativeVertexSupportMap G φ) Zₘ 2 ≫
          TopPair.singularHomologyMap (vertexPairProjection G φ v) Zₘ 2 ≫
            trineRelativeArea := by
    rw [embedded_vertex_projection_pair_eq G φ v,
      TopPair.singularHomologyMap_comp, Category.assoc] at h
    exact h.symm
  simpa only [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom hfunctional B

omit [DecidableEq E] in
/-- Total integration is the finite sum of the actual trine projection integrations. -/
theorem nativeVertexEmbeddedArea_eq_sum
    (B : ↥((nativeVertexEmbeddedPair G φ).singularHomology Zₘ 2)) :
    relativeArea (contMDiff_vertexBraneParam G φ) (isEmbedding_vertexBraneParam G φ)
        (sphereProductForm (Dart E))
        ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic (Dart E)).isClosed)
        (nativeVertexEmbedded_form_zero G φ) B =
      ∑ v : V, trineRelativeArea
        (TopPair.singularHomologyMap (vertexPairProjection G φ v) Zₘ 2
          (TopPair.singularHomologyMap (nativeVertexSupportMap G φ) Zₘ 2 B)) := by
  have h := relativeArea_fintype_sum (contMDiff_vertexBraneParam G φ)
    (isEmbedding_vertexBraneParam G φ) (vertexFactorForm G φ)
    (vertexFactorForm_closed G φ) (vertexFactorForm_vanish G φ) B
  have htotal : relativeArea (contMDiff_vertexBraneParam G φ)
      (isEmbedding_vertexBraneParam G φ) (sphereProductForm (Dart E))
      ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic (Dart E)).isClosed)
      (nativeVertexEmbedded_form_zero G φ) B =
      ∑ v : V, relativeArea (contMDiff_vertexBraneParam G φ)
        (isEmbedding_vertexBraneParam G φ) (vertexFactorForm G φ v)
        (vertexFactorForm_closed G φ v) (vertexFactorForm_vanish G φ v) B := by
    simpa only [vertexFactorForm_sum] using h
  rw [htotal]
  exact Finset.sum_congr rfl fun v _ ↦ nativeVertexEmbedded_factor_area G φ v B

omit [DecidableEq E] in
/-- Regroup the existing native degree vector by actual vertex incidences. -/
theorem vertexDegrees_total_eq_trine_sum
    (B : ↥((vertexPair G).singularHomology Zₘ 2)) :
    (∑ e : E, vertexDegrees G φ B e) =
      ∑ v : V, ∑ i : Fin 3, nativeTrineDoubleDegrees
        (TopPair.singularHomologyMap (vertexPairProjection G φ v) Zₘ 2 B) i := by
  have hnumbered (v : V) (i : Fin 3) :
      vertexDartDegree G φ (φ v i).val B = nativeTrineDoubleDegrees
        (TopPair.singularHomologyMap (vertexPairProjection G φ v) Zₘ 2 B) i := by
    have key : ∀ (w : V) (_ : w = v) (hw : G.vertex (φ v i).val = w),
        nativeTrineDoubleDegrees
          (TopPair.singularHomologyMap (vertexPairProjection G φ w) Zₘ 2 B)
          ((φ w).symm ⟨(φ v i).val, hw⟩) =
        nativeTrineDoubleDegrees
          (TopPair.singularHomologyMap (vertexPairProjection G φ v) Zₘ 2 B) i := by
      intro w hwv hw
      subst w
      rw [show (⟨(φ v i).val, hw⟩ : G.Incident v) = φ v i from rfl,
        Equiv.symm_apply_apply]
    exact key _ (φ v i).property rfl
  have hsum : (∑ e : E, vertexDegrees G φ B e) =
      ∑ v : V, ∑ i : Fin 3, vertexDartDegree G φ (φ v i).val B := by
    change (∑ e : E, (vertexDartDegree G φ (e, false) B +
      vertexDartDegree G φ (e, true) B)) = _
    have hdarts : (∑ d : Dart E, vertexDartDegree G φ d B) =
        ∑ e : E, (vertexDartDegree G φ (e, false) B +
          vertexDartDegree G φ (e, true) B) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun e _ ↦
        (Fintype.sum_bool _).trans (add_comm _ _)
    rw [← hdarts, ← (Equiv.sigmaFiberEquiv G.vertex).sum_comp, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun v _ ↦
      ((φ v).sum_comp (fun d : G.Incident v ↦ vertexDartDegree G φ d.val B)).symm
  rw [hsum]
  exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun i _ ↦ hnumbered v i

/-- The vertex integration is transferred through the actual identity-on-ambient
support isomorphism. Its definition does not use a degree. -/
def nativeVertexRelativeArea : (vertexPair G).singularHomology Zₘ 2 ⟶ Rₘ :=
  TopPair.singularHomologyMap (nativeVertexSupportIso G φ).inv Zₘ 2 ≫
    relativeArea (contMDiff_vertexBraneParam G φ) (isEmbedding_vertexBraneParam G φ)
      (sphereProductForm (Dart E))
      ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic (Dart E)).isClosed)
      (nativeVertexEmbedded_form_zero G φ)

omit [DecidableEq E] in
/-- The actual full graph vertex area has the original integer graph normalization. -/
theorem nativeVertexRelativeArea_eq_two_pi_mul_sum_vertexDegrees
    (B : ↥((vertexPair G).singularHomology Zₘ 2)) :
    nativeVertexRelativeArea G φ B =
      (2 * Real.pi) * ((∑ e : E, vertexDegrees G φ B e : ℤ) : ℝ) := by
  let a := TopPair.singularHomologyMap (nativeVertexSupportIso G φ).inv Zₘ 2 B
  have ha : TopPair.singularHomologyMap (nativeVertexSupportMap G φ) Zₘ 2 a = B := by
    change TopPair.singularHomologyMap (nativeVertexSupportIso G φ).hom Zₘ 2
      (TopPair.singularHomologyMap (nativeVertexSupportIso G φ).inv Zₘ 2 B) = B
    rw [← ModuleCat.comp_apply, ← TopPair.singularHomologyMap_comp,
      Iso.inv_hom_id, TopPair.singularHomologyMap_id, ModuleCat.id_apply]
  rw [nativeVertexRelativeArea, ModuleCat.comp_apply, nativeVertexEmbeddedArea_eq_sum]
  change (∑ v : V, trineRelativeArea (TopPair.singularHomologyMap
    (vertexPairProjection G φ v) Zₘ 2
      (TopPair.singularHomologyMap (nativeVertexSupportMap G φ) Zₘ 2 a))) = _
  rw [ha]
  calc
    _ = ∑ v : V, (2 * Real.pi) * ((∑ i : Fin 3, nativeTrineDoubleDegrees
        (TopPair.singularHomologyMap (vertexPairProjection G φ v) Zₘ 2 B) i : ℤ) : ℝ) := by
      exact Finset.sum_congr rfl fun v _ ↦ area_eq_doubleDegree_sum _
    _ = (2 * Real.pi) * ((∑ v : V, ∑ i : Fin 3, nativeTrineDoubleDegrees
        (TopPair.singularHomologyMap (vertexPairProjection G φ v) Zₘ 2 B) i : ℤ) : ℝ) := by
      rw [Int.cast_sum, Finset.mul_sum]
    _ = _ := by rw [← vertexDegrees_total_eq_trine_sum G φ B]

/-- Direct integration on the literal full vertex support in its inherited
native product-of-trines atlas. -/
def nativeVertexSupportArea :
    letI := nativeVertexSupportCharts G φ
    (vertexPair G).singularHomology Zₘ 2 ⟶ Rₘ := by
  letI := nativeVertexSupportCharts G φ
  letI := nativeVertexSupport_isManifold G φ
  letI := nativeVertexSupport_sigmaCompactSpace G φ
  exact relativeArea (vertex_support_inclusion_smooth G φ) Topology.IsEmbedding.subtypeVal
    (sphereProductForm (Dart E))
    ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic (Dart E)).isClosed)
    (vertex_support_form_zero G φ)

omit [DecidableEq E] in
theorem nativeVertex_support_square :
    letI := nativeVertexSupportCharts G φ
    (id : Ambient E → Ambient E) ∘ vertexBraneParam G φ =
      (Subtype.val : G.vertexConstraint → Ambient E) ∘
        (nativeVertexSupportDiffeomorph G φ).symm := by
  let := nativeVertexSupportCharts G φ
  rw [← nativeVertexSupportDiffeomorph_val G φ]
  funext p
  simp only [Function.comp_apply, id_eq, Diffeomorph.apply_symm_apply]

omit [DecidableEq E] in
/-- The literal support integration agrees with embedding integration via
the actual identity-on-ambient smooth commuting square. -/
theorem nativeVertexSupportArea_eq_nativeVertexRelativeArea :
    nativeVertexSupportArea G φ = nativeVertexRelativeArea G φ := by
  let := nativeVertexSupportCharts G φ
  let := nativeVertexSupport_isManifold G φ
  let := nativeVertexSupport_sigmaCompactSpace G φ
  apply (cancel_epi (TopPair.singularHomologyMap (nativeVertexSupportIso G φ).hom Zₘ 2)).mp
  have h := relativeArea_naturality (contMDiff_vertexBraneParam G φ)
    (isEmbedding_vertexBraneParam G φ)
    (vertex_support_inclusion_smooth G φ) Topology.IsEmbedding.subtypeVal contMDiff_id
    (nativeVertexSupportDiffeomorph G φ).symm.contMDiff (nativeVertex_support_square G φ)
    (sphereProductForm (Dart E))
    ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic (Dart E)).isClosed)
    (nativeVertexEmbedded_form_zero G φ)
    (sphereProductForm (Dart E))
    ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic (Dart E)).isClosed)
    (vertex_support_form_zero G φ) (mpullback_id _)
  have hmap : continuousRelativePairMap (contMDiff_vertexBraneParam G φ)
      (isEmbedding_vertexBraneParam G φ)
      (vertex_support_inclusion_smooth G φ) Topology.IsEmbedding.subtypeVal contMDiff_id
      (nativeVertexSupportDiffeomorph G φ).symm.contMDiff (nativeVertex_support_square G φ) =
        (nativeVertexSupportIso G φ).hom := by
    apply TopPair.hom_ext_of_fst
    unfold continuousRelativePairMap
    change TopCat.ofHom (ContinuousMap.id (Ambient E)) =
      TopPair.Hom.fst (nativeVertexSupportMap G φ)
    rw [nativeVertexSupportMap_fst, TopCat.ofHom_id]
  rw [hmap] at h
  have hcancel :
      TopPair.singularHomologyMap (nativeVertexSupportIso G φ).hom Zₘ 2 ≫
        TopPair.singularHomologyMap (nativeVertexSupportIso G φ).inv Zₘ 2 = 𝟙 _ := by
    rw [← TopPair.singularHomologyMap_comp, Iso.hom_inv_id,
      TopPair.singularHomologyMap_id]
  rw [nativeVertexRelativeArea, ← Category.assoc, hcancel, Category.id_comp]
  exact h

omit [DecidableEq E] in
/-- Physical integration on the actual literal full graph vertex support has
the original graph degree normalization, including the empty graph. -/
theorem nativeVertexSupportArea_eq_two_pi_mul_sum_vertexDegrees
    (B : ↥((vertexPair G).singularHomology Zₘ 2)) :
    nativeVertexSupportArea G φ B =
      (2 * Real.pi) * ((∑ e : E, vertexDegrees G φ B e : ℤ) : ℝ) := by
  rw [nativeVertexSupportArea_eq_nativeVertexRelativeArea,
    nativeVertexRelativeArea_eq_two_pi_mul_sum_vertexDegrees]

end JainFirst.Pairwise.GraphCoefficients.NativeVertexArea
