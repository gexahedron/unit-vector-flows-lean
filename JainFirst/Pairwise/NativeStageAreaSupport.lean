module

public import JainFirst.Pairwise.StageBraneGeometry
public import JainFirst.Pairwise.NativeGraphDegrees
public import TauCeti.Geometry.Manifold.PullbackGroupoid
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# The actual compact-stage support atlas and pair isomorphism

The existing native product parametrization gives the homeomorphism onto the literal support.
Pulling back its atlas derives support smoothness and form vanishing. The comparison pair map
fixes the actual ambient coordinates.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Classical Function Set TauCeti
open scoped BigOperators ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Pairwise.GraphCoefficients.NativeStageSupport

open Floer

variable {E : Type} [Fintype E] [DecidableEq E]

local notation "Iₛ" => sphereProductModel (Dart E)

/-- The literal native product parametrization identifies its carrier with the
literal stage support, with the original subspace topology. -/
def nativeStageCarrierToSupport (s : Finset E) :
    NativeStageCarrier s ≃ₜ edgeStage s :=
  (nativeStageParam_isLagrangianEmbedding s).isSmoothEmbedding.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_nativeStageParam s))

theorem nativeStageCarrierToSupport_val (s : Finset E) (p : NativeStageCarrier s) :
    (nativeStageCarrierToSupport s p : Ambient E) = nativeStageParam s p := rfl

/-- The inverse actual parametrization, used to pull the carrier atlas to the support. -/
def nativeStageSupportHomeomorph (s : Finset E) :
    edgeStage s ≃ₜ NativeStageCarrier s :=
  (nativeStageCarrierToSupport s).symm

theorem nativeStageParam_supportHomeomorph (s : Finset E) (p : edgeStage s) :
    nativeStageParam s (nativeStageSupportHomeomorph s p) = p.val := by
  have h := congrArg Subtype.val ((nativeStageCarrierToSupport s).apply_symm_apply p)
  simpa only [nativeStageCarrierToSupport, nativeStageSupportHomeomorph,
    Homeomorph.trans_apply, Topology.IsEmbedding.toHomeomorph_apply_coe,
    Homeomorph.setCongr_apply] using h

/-- The actual product atlas transported to the literal stage support. -/
@[instance_reducible] def nativeStageSupportCharts (s : Finset E) :
    ChartedSpace
      (ModelProd (ModelPi fun _ : (↑s : Type) ↦ EuclideanSpace ℝ (Fin 2))
        (ModelPi fun _ : StageEquatorDart s ↦ EuclideanSpace ℝ (Fin 1)))
      (edgeStage s) :=
  (nativeStageSupportHomeomorph s).pullbackChartedSpace

theorem nativeStageSupport_isManifold (s : Finset E) :
    letI := nativeStageSupportCharts s
    IsManifold (nativeStageModel s) ∞ (edgeStage s) :=
  (nativeStageSupportHomeomorph s).pullback_isManifold (nativeStageModel s) ∞

/-- The support with the pulled-back atlas is diffeomorphic to the existing native carrier. -/
def nativeStageSupportDiffeomorph (s : Finset E) :
    letI := nativeStageSupportCharts s
    edgeStage s ≃ₘ⟮nativeStageModel s, nativeStageModel s⟯ NativeStageCarrier s :=
  (nativeStageSupportHomeomorph s).pullbackDiffeomorph (nativeStageModel s) ∞

theorem nativeStageSupportDiffeomorph_val (s : Finset E) :
    letI := nativeStageSupportCharts s
    nativeStageParam s ∘ nativeStageSupportDiffeomorph s =
      (Subtype.val : edgeStage s → Ambient E) := by
  funext p
  simp only [nativeStageSupportDiffeomorph, Homeomorph.coe_pullbackDiffeomorph,
    Function.comp_apply]
  exact nativeStageParam_supportHomeomorph s p

/-- Smoothness of the literal support inclusion is derived from the native parametrization. -/
theorem support_inclusion_smooth (s : Finset E) :
    letI := nativeStageSupportCharts s
    ContMDiff (nativeStageModel s) Iₛ ∞ (Subtype.val : edgeStage s → Ambient E) := by
  let := nativeStageSupportCharts s
  have := nativeStageSupport_isManifold s
  rw [← nativeStageSupportDiffeomorph_val s]
  exact (contMDiff_nativeStageParam s).comp (nativeStageSupportDiffeomorph s).contMDiff

/-- The actual parametrization pulls the actual product sphere form back to zero. -/
theorem nativeStageEmbedded_form_zero (s : Finset E) :
    mpullback (nativeStageModel s) Iₛ (nativeStageParam s)
      (sphereProductForm (Dart E)).val = 0 := by
  have h := (SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff_mpullback_eq_zero
    (hσ := (sphereProductForm_isSymplectic (Dart E)).isNondegenerate)
    (contMDiff_nativeStageParam s)).mp
      (nativeStageParam_isLagrangianEmbedding s).isLagrangianMap.isIsotropicMap
  simpa only [SmoothForm.coe_mpullback, Submodule.coe_zero] using
    congrArg (fun form : SmoothForm (nativeStageModel s) (NativeStageCarrier s) ℝ 2 ↦ form.val) h

/-- The literal support inclusion pulls the actual product sphere form back to zero. -/
theorem support_form_zero (s : Finset E) :
    letI := nativeStageSupportCharts s
    mpullback (nativeStageModel s) Iₛ (Subtype.val : edgeStage s → Ambient E)
      (sphereProductForm (Dart E)).val = 0 := by
  let := nativeStageSupportCharts s
  have := nativeStageSupport_isManifold s
  rw [← nativeStageSupportDiffeomorph_val s,
    mpullback_comp ((nativeStageSupportDiffeomorph s).contMDiff.mdifferentiable (by simp))
      ((contMDiff_nativeStageParam s).mdifferentiable (by simp)),
    nativeStageEmbedded_form_zero s, mpullback_zero]

/-- Compactness comes from the actual finite sphere/circle product parametrization. -/
theorem nativeStageSupport_compactSpace (s : Finset E) : CompactSpace (edgeStage s) := by
  apply isCompact_iff_compactSpace.mp
  rw [← range_nativeStageParam s]
  exact isCompact_range (contMDiff_nativeStageParam s).continuous

theorem nativeStageSupport_sigmaCompactSpace (s : Finset E) :
    SigmaCompactSpace (edgeStage s) := by
  have := nativeStageSupport_compactSpace s
  infer_instance

/-- The pair defined by the original actual product embedding. -/
abbrev nativeStageEmbeddedPair (s : Finset E) : TopPair.{0} :=
  TopPair.of (X := TopCat.of (Ambient E))
    (A := TopCat.of (NativeStageCarrier s))
    (TopCat.ofHom ⟨nativeStageParam s, (contMDiff_nativeStageParam s).continuous⟩)
    (nativeStageParam_isLagrangianEmbedding s).isSmoothEmbedding.isEmbedding

/-- The pair map from the actual embedded presentation to the literal stage support;
its ambient component is the identity. -/
def nativeStageSupportMap (s : Finset E) : nativeStageEmbeddedPair s ⟶ stagePair s :=
  TopPair.ofHom (𝟙 (TopCat.of (Ambient E)))
    (TopCat.ofHom (nativeStageCarrierToSupport s : C(NativeStageCarrier s, edgeStage s)))
    (by
      apply TopCat.ext
      intro p
      exact nativeStageCarrierToSupport_val s p)

theorem nativeStageSupportMap_fst (s : Finset E) :
    TopPair.Hom.fst (nativeStageSupportMap s) = 𝟙 (TopCat.of (Ambient E)) := rfl

/-- The actual boundary homeomorphism gives the inverse pair map; no inverse is supplied. -/
def nativeStageSupportIso (s : Finset E) : nativeStageEmbeddedPair s ≅ stagePair s where
  hom := nativeStageSupportMap s
  inv := TopPair.ofHom (𝟙 (TopCat.of (Ambient E)))
    (TopCat.ofHom (nativeStageSupportHomeomorph s : C(edgeStage s, NativeStageCarrier s)))
    (by
      apply TopCat.ext
      intro p
      exact nativeStageParam_supportHomeomorph s p)
  hom_inv_id := TopPair.hom_ext_of_fst _ (Category.id_comp _)
  inv_hom_id := TopPair.hom_ext_of_fst _ (Category.id_comp _)

theorem isIso_nativeStageSupportMap (s : Finset E) : IsIso (nativeStageSupportMap s) := by
  change IsIso (nativeStageSupportIso s).hom
  infer_instance

/-- The same identity-on-ambient comparison induces the actual integral relative
homology isomorphism in every degree. -/
def nativeStageSupportHomologyIso (s : Finset E) (n : ℕ) :
    (nativeStageEmbeddedPair s).singularHomology (ModuleCat.of ℤ ℤ) n ≅
      (stagePair s).singularHomology (ModuleCat.of ℤ ℤ) n :=
  TopPair.singularHomologyMapIso (ModuleCat.of ℤ ℤ) (nativeStageSupportIso s) n

end JainFirst.Pairwise.GraphCoefficients.NativeStageSupport
