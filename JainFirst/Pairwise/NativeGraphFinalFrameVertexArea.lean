module

public import JainFirst.Pairwise.NativeGraphVertexActualArea
public import JainFirst.Pairwise.NativeGraphBackground
public import JainFirst.Pairwise.HamiltonianImageStripWeights
public import JainFirst.Floer.V4.PairExistence.ChordFlowEnergy
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import all JainFirst.Native.BlockC2RelativeNaturality
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Pairwise.HamiltonianImageStripWeights

/-!
# Actual relative integration on the final-frame full graph vertex

The original Hamiltonian time-one map moves the genuine full graph vertex
parametrization. Its exact range is the literal lower support of the existing
final-frame datum. The native product-of-trines atlas is transferred through
this actual embedding. Inverse-time-one relative-area naturality identifies
physical integration with the original vertex integration, and the same
inverse pair map transports the original integral background brane.

No nondegeneracy of a chord pair, endpoint chart, energy identity, or new choice
of degree enters this construction.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Classical Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea

open Floer Floer.V4 Native.Slice.Block NativeVertexSupport NativeVertexArea

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Rₘ" => ModuleCat.of ℤ ℝ

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (P : StripData (sphereProductForm (Dart E)))

local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Iᵥ" => nativeVertexModel V
local notation "hω" => sphereProductForm_isSymplectic (Dart E)

omit [DecidableEq E] in
/-- Smoothness of either fixed actual Hamiltonian time map. -/
theorem finalVertexFlow_smooth (s t : ℝ) :
    ContMDiff Iₛ Iₛ ∞ (chordFlow P s t) :=
  (chordFlow_contMDiff P (hω).isNondegenerate).comp
    ((contMDiff_const (c := (s,t))).prodMk contMDiff_id)

/-- The same actual endpoint homeomorphism, with its derived forward and inverse smoothness. -/
def finalVertexFlowDiffeomorph : Ambient E ≃ₘ⟮Iₛ, Iₛ⟯ Ambient E where
  toEquiv := (chordTimeOneHomeomorph P hω).toEquiv
  contMDiff_toFun := finalVertexFlow_smooth P 0 1
  contMDiff_invFun := finalVertexFlow_smooth P 1 0

/-- The original product-of-trines carrier, moved by the actual forward flow. -/
def finalVertexParam : (V → TrineLevel) → Ambient E :=
  chordFlow P 0 1 ∘ vertexBraneParam G φ

omit [DecidableEq E] in
theorem finalVertexParam_smooth : ContMDiff Iᵥ Iₛ ∞ (finalVertexParam G φ P) :=
  (finalVertexFlow_smooth P 0 1).comp (contMDiff_vertexBraneParam G φ)

omit [DecidableEq E] in
theorem finalVertexParam_isEmbedding : Topology.IsEmbedding (finalVertexParam G φ P) :=
  (chordTimeOneHomeomorph P hω).isEmbedding.comp (isEmbedding_vertexBraneParam G φ)

omit [DecidableEq E] in
/-- The genuine vertex immersion is retained by the actual ambient flow diffeomorphism. -/
theorem finalVertexParam_isSmoothEmbedding :
    Manifold.IsSmoothEmbedding Iᵥ Iₛ ∞ (finalVertexParam G φ P) :=
  isSmoothEmbedding_diffeomorph_comp
    (nativeVertexParam_isLagrangianEmbedding G φ).isSmoothEmbedding
    (finalVertexFlowDiffeomorph P)

omit [Fintype V] [DecidableEq E] in
/-- Its range is exactly the actual final-frame lower support. -/
theorem finalVertexParam_range :
    range (finalVertexParam G φ P) = chordFinalLower P G.vertexConstraint := by
  rw [finalVertexParam, range_comp, range_vertexBraneParam]

/-- The actual source-to-image homeomorphism retains the original carrier. -/
def finalVertexCarrierToSupport :
    (V → TrineLevel) ≃ₜ chordFinalLower P G.vertexConstraint :=
  (finalVertexParam_isEmbedding G φ P).toHomeomorph.trans
    (Homeomorph.setCongr (finalVertexParam_range G φ P))

omit [DecidableEq E] in
theorem finalVertexCarrierToSupport_val (p : V → TrineLevel) :
    (finalVertexCarrierToSupport G φ P p : Ambient E) = finalVertexParam G φ P p := rfl

def finalVertexSupportHomeomorph :
    chordFinalLower P G.vertexConstraint ≃ₜ (V → TrineLevel) :=
  (finalVertexCarrierToSupport G φ P).symm

omit [DecidableEq E] in
theorem finalVertexParam_supportHomeomorph (p : chordFinalLower P G.vertexConstraint) :
    finalVertexParam G φ P (finalVertexSupportHomeomorph G φ P p) = p.val := by
  have h := congrArg Subtype.val ((finalVertexCarrierToSupport G φ P).apply_symm_apply p)
  simpa only [finalVertexCarrierToSupport, finalVertexSupportHomeomorph,
    Homeomorph.trans_apply, Topology.IsEmbedding.toHomeomorph_apply_coe,
    Homeomorph.setCongr_apply] using h

/-- The literal image support inherits the exact original native trine-product model. -/
@[instance_reducible] def finalVertexSupportCharts :
    ChartedSpace (ModelPi (fun _ : V ↦ Fin 3 → ℝ))
      (chordFinalLower P G.vertexConstraint) :=
  (finalVertexSupportHomeomorph G φ P).pullbackChartedSpace

omit [DecidableEq E] in
theorem finalVertexSupport_isManifold :
    letI := finalVertexSupportCharts G φ P
    IsManifold Iᵥ ∞ (chordFinalLower P G.vertexConstraint) :=
  (finalVertexSupportHomeomorph G φ P).pullback_isManifold Iᵥ ∞

def finalVertexSupportDiffeomorph :
    letI := finalVertexSupportCharts G φ P
    chordFinalLower P G.vertexConstraint ≃ₘ⟮Iᵥ, Iᵥ⟯ (V → TrineLevel) :=
  (finalVertexSupportHomeomorph G φ P).pullbackDiffeomorph Iᵥ ∞

omit [DecidableEq E] in
theorem finalVertexSupportDiffeomorph_val :
    letI := finalVertexSupportCharts G φ P
    finalVertexParam G φ P ∘ finalVertexSupportDiffeomorph G φ P =
      (Subtype.val : chordFinalLower P G.vertexConstraint → Ambient E) := by
  funext p
  simp only [finalVertexSupportDiffeomorph, Homeomorph.coe_pullbackDiffeomorph,
    Function.comp_apply]
  exact finalVertexParam_supportHomeomorph G φ P p

omit [DecidableEq E] in
/-- Smoothness of the literal moved full-vertex inclusion. -/
theorem finalVertex_support_inclusion_smooth :
    letI := finalVertexSupportCharts G φ P
    ContMDiff Iᵥ Iₛ ∞
      (Subtype.val : chordFinalLower P G.vertexConstraint → Ambient E) := by
  let := finalVertexSupportCharts G φ P
  let := finalVertexSupport_isManifold G φ P
  rw [← finalVertexSupportDiffeomorph_val G φ P]
  exact (finalVertexParam_smooth G φ P).comp (finalVertexSupportDiffeomorph G φ P).contMDiff

omit [DecidableEq E] in
/-- The literal moved support inclusion is a smooth embedding in its inherited atlas. -/
theorem finalVertex_support_isSmoothEmbedding :
    letI := finalVertexSupportCharts G φ P
    Manifold.IsSmoothEmbedding Iᵥ Iₛ ∞
      (Subtype.val : chordFinalLower P G.vertexConstraint → Ambient E) := by
  let := finalVertexSupportCharts G φ P
  let := finalVertexSupport_isManifold G φ P
  rw [← finalVertexSupportDiffeomorph_val G φ P]
  exact isSmoothEmbedding_comp_diffeomorph (finalVertexSupportDiffeomorph G φ P)
    (finalVertexParam_isSmoothEmbedding G φ P)

omit [DecidableEq E] in
/-- Hamiltonian preservation of the actual form transfers the original vertex isotropy. -/
theorem finalVertexParam_form_zero :
    mpullback Iᵥ Iₛ (finalVertexParam G φ P)
      (sphereProductForm (Dart E)).val = 0 := by
  rw [finalVertexParam,
    mpullback_comp ((contMDiff_vertexBraneParam G φ).mdifferentiable (by simp))
      ((finalVertexFlow_smooth P 0 1).mdifferentiable (by simp)),
    chordFlow_mpullback P hω 0 1, nativeVertexEmbedded_form_zero G φ]

omit [DecidableEq E] in
theorem finalVertex_support_form_zero :
    letI := finalVertexSupportCharts G φ P
    mpullback Iᵥ Iₛ (Subtype.val : chordFinalLower P G.vertexConstraint → Ambient E)
      (sphereProductForm (Dart E)).val = 0 := by
  let := finalVertexSupportCharts G φ P
  let := finalVertexSupport_isManifold G φ P
  rw [← finalVertexSupportDiffeomorph_val G φ P,
    mpullback_comp ((finalVertexSupportDiffeomorph G φ P).contMDiff.mdifferentiable (by simp))
      ((finalVertexParam_smooth G φ P).mdifferentiable (by simp)),
    finalVertexParam_form_zero G φ P, mpullback_zero]

omit [DecidableEq E] in
include φ in
theorem finalVertexSupport_compactSpace :
    CompactSpace (chordFinalLower P G.vertexConstraint) := by
  apply isCompact_iff_compactSpace.mp
  rw [← finalVertexParam_range G φ P]
  exact isCompact_range (finalVertexParam_smooth G φ P).continuous

omit [DecidableEq E] in
include φ in
theorem finalVertexSupport_sigmaCompactSpace :
    SigmaCompactSpace (chordFinalLower P G.vertexConstraint) := by
  have := finalVertexSupport_compactSpace G φ P
  infer_instance

/-- The actual literal moved relative pair. -/
abbrev finalVertexPair : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (Ambient E)) (chordFinalLower P G.vertexConstraint)

/-- Original-background brane transported by the existing actual inverse image-pair map. -/
def finalVertexImageBrane :
    BackgroundBrane (finalVertexPair G P) (ModuleCat.of ℤ (E → ℤ)) (background (E := E)) :=
  CoefficientTransport.imageBrane G.vertexConstraint (chordTimeOneHomeomorph P hω)
    (chordTimeOneHomotopic P hω) (branes G φ none)

/-- Actual integration of the original physical form on the literal moved vertex. -/
def finalVertexSupportArea :
    letI := finalVertexSupportCharts G φ P
    (finalVertexPair G P).singularHomology Zₘ 2 ⟶ Rₘ := by
  letI := finalVertexSupportCharts G φ P
  letI := finalVertexSupport_isManifold G φ P
  letI := finalVertexSupport_sigmaCompactSpace G φ P
  exact relativeArea (finalVertex_support_inclusion_smooth G φ P)
    Topology.IsEmbedding.subtypeVal (sphereProductForm (Dart E))
    ((SmoothForm.isClosed_def _).mp (hω).isClosed) (finalVertex_support_form_zero G φ P)

/-- Inverse time one on the support, with smoothness obtained from the two actual atlases. -/
def finalVertexReverseSupport :
    letI := nativeVertexSupportCharts G φ
    letI := finalVertexSupportCharts G φ P
    chordFinalLower P G.vertexConstraint → G.vertexConstraint := by
  letI := nativeVertexSupportCharts G φ
  letI := finalVertexSupportCharts G φ P
  exact (nativeVertexSupportDiffeomorph G φ).symm ∘ finalVertexSupportDiffeomorph G φ P

omit [DecidableEq E] in
theorem finalVertexReverseSupport_smooth :
    letI := nativeVertexSupportCharts G φ
    letI := finalVertexSupportCharts G φ P
    ContMDiff Iᵥ Iᵥ ∞ (finalVertexReverseSupport G φ P) := by
  let := nativeVertexSupportCharts G φ
  let := finalVertexSupportCharts G φ P
  change ContMDiff Iᵥ Iᵥ ∞
    ((nativeVertexSupportDiffeomorph G φ).symm ∘ finalVertexSupportDiffeomorph G φ P)
  exact (nativeVertexSupportDiffeomorph G φ).symm.contMDiff.comp
    (finalVertexSupportDiffeomorph G φ P).contMDiff

omit [DecidableEq E] in
/-- The square uses the literal inverse Hamiltonian time-one map on the ambient. -/
theorem finalVertex_reverse_square :
    letI := nativeVertexSupportCharts G φ
    letI := finalVertexSupportCharts G φ P
    chordFlow P 1 0 ∘
        (Subtype.val : chordFinalLower P G.vertexConstraint → Ambient E) =
      (Subtype.val : G.vertexConstraint → Ambient E) ∘ finalVertexReverseSupport G φ P := by
  let := nativeVertexSupportCharts G φ
  let := finalVertexSupportCharts G φ P
  rw [← finalVertexSupportDiffeomorph_val G φ P,
    ← nativeVertexSupportDiffeomorph_val G φ]
  funext p
  simp only [Function.comp_apply, finalVertexParam, finalVertexReverseSupport,
    Diffeomorph.apply_symm_apply, chordFlow_trans P (hω).isNondegenerate, chordFlow_self]

omit [DecidableEq E] in
/-- Relative integration is transported by the actual inverse pair isomorphism,
whose ambient component is the inverse time-one flow. -/
theorem finalVertexSupportArea_eq_inverse_pair_map_comp_original :
    finalVertexSupportArea G φ P =
      TopPair.singularHomologyMap
          (CoefficientTransport.imagePairIso G.vertexConstraint
            (chordTimeOneHomeomorph P hω)).inv Zₘ 2 ≫
        nativeVertexSupportArea G φ := by
  let := nativeVertexSupportCharts G φ
  let := finalVertexSupportCharts G φ P
  let := nativeVertexSupport_isManifold G φ
  let := finalVertexSupport_isManifold G φ P
  let := nativeVertexSupport_sigmaCompactSpace G φ
  let := finalVertexSupport_sigmaCompactSpace G φ P
  have h := relativeArea_naturality (finalVertex_support_inclusion_smooth G φ P)
    Topology.IsEmbedding.subtypeVal (vertex_support_inclusion_smooth G φ)
    Topology.IsEmbedding.subtypeVal (finalVertexFlow_smooth P 1 0)
    (finalVertexReverseSupport_smooth G φ P) (finalVertex_reverse_square G φ P)
    (sphereProductForm (Dart E)) ((SmoothForm.isClosed_def _).mp (hω).isClosed)
    (finalVertex_support_form_zero G φ P)
    (sphereProductForm (Dart E)) ((SmoothForm.isClosed_def _).mp (hω).isClosed)
    (vertex_support_form_zero G φ) (chordFlow_mpullback P hω 1 0)
  have hmap : continuousRelativePairMap (finalVertex_support_inclusion_smooth G φ P)
      Topology.IsEmbedding.subtypeVal (vertex_support_inclusion_smooth G φ)
      Topology.IsEmbedding.subtypeVal (finalVertexFlow_smooth P 1 0)
      (finalVertexReverseSupport_smooth G φ P) (finalVertex_reverse_square G φ P) =
        (CoefficientTransport.imagePairIso G.vertexConstraint
          (chordTimeOneHomeomorph P hω)).inv := by
    apply TopPair.hom_ext_of_fst
    unfold continuousRelativePairMap
    rw [CoefficientTransport.imagePairIso_inv_fst] ; rfl
  rw [hmap] at h
  exact h.symm

omit [Fintype V] [DecidableEq E] in
/-- This is evaluation of the same original integer brane after the actual inverse pair map. -/
theorem finalVertexImageBrane_evaluate
    (B : ↥((finalVertexPair G P).singularHomology Zₘ 2)) :
    (finalVertexImageBrane G φ P).evaluate B = vertexDegrees G φ
      (TopPair.singularHomologyMap
        (CoefficientTransport.imagePairIso G.vertexConstraint
          (chordTimeOneHomeomorph P hω)).inv Zₘ 2 B) := by
  exact (CoefficientTransport.imageBrane_evaluate (X := Ambient E)
    (M := ModuleCat.of ℤ (E → ℤ)) (χ := background (E := E))
    G.vertexConstraint (chordTimeOneHomeomorph P hω)
    (chordTimeOneHomotopic P hω) (branes G φ none) B).trans
      (branes_evaluate G φ none (TopPair.singularHomologyMap
        (CoefficientTransport.imagePairIso G.vertexConstraint
          (chordTimeOneHomeomorph P hω)).inv Zₘ 2 B))

omit [DecidableEq E] in
/-- Physical integration on the genuine moved vertex has the normalization of
the transported original background brane, rather than a degree chosen from area. -/
theorem finalVertexSupportArea_eq_two_pi_mul_sum_imageBrane
    (B : ↥((finalVertexPair G P).singularHomology Zₘ 2)) :
    finalVertexSupportArea G φ P B =
      (2 * Real.pi) * ((∑ e : E, (finalVertexImageBrane G φ P).evaluate B e : ℤ) : ℝ) := by
  rw [finalVertexSupportArea_eq_inverse_pair_map_comp_original, ModuleCat.comp_apply,
    nativeVertexSupportArea_eq_two_pi_mul_sum_vertexDegrees, finalVertexImageBrane_evaluate]
  rfl

end JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea
