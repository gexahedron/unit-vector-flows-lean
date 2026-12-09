module

public import JainFirst.Pairwise.NativeGraphDegrees
public import JainFirst.Floer.V4.PairExistence.GraphLagrangians
public import TauCeti.Geometry.Manifold.PullbackGroupoid
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.Cards.Generators2Branes
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# The actual full graph vertex support and its native atlas

The source is one genuine regular-level trine per graph vertex. The original
incidence enumeration assembles those factors in the original dart coordinates.
Its exact range is the full vertex constraint, including the empty graph.
The support atlas, literal inclusion, vanishing of the original product form and
identity-on-ambient relative pair isomorphism are all derived from that actual
parametrization. No relative-area normalization is a premise.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Classical Function Set TauCeti
open scoped BigOperators ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

open Floer Floer.V4

/-- The native product of the actual regular-level trine models. -/
abbrev nativeVertexModel (V : Type) [Fintype V] :=
  ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))

variable {V E : Type} [Fintype V] [Fintype E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iᵥ" => nativeVertexModel V
local notation "Iₛ" => sphereProductModel (Dart E)

/-- The already constructed full graph parametrization is a genuine
Lagrangian embedding for the actual product sphere form. -/
theorem nativeVertexParam_isLagrangianEmbedding :
    (sphereProductForm_isSymplectic (Dart E)).isNondegenerate.IsLagrangianEmbedding
      Iᵥ (vertexBraneParam G φ) := by
  have h := (Floer.V4.graphBranes_valid G φ Floer.V2.Label.vertex).2.1
  change (sphereProductForm_isSymplectic (Dart E)).isNondegenerate.IsLagrangianEmbedding
    Iᵥ (vertexBraneParam G φ) at h
  exact h

/-- The genuine product-of-trines parametrization identifies its source with
the literal full vertex support and its original subspace topology. -/
def nativeVertexCarrierToSupport : (V → TrineLevel) ≃ₜ G.vertexConstraint :=
  (isEmbedding_vertexBraneParam G φ).toHomeomorph.trans
    (Homeomorph.setCongr (range_vertexBraneParam G φ))

theorem nativeVertexCarrierToSupport_val (p : V → TrineLevel) :
    (nativeVertexCarrierToSupport G φ p : Ambient E) = vertexBraneParam G φ p := rfl

/-- The inverse actual parametrization transfers the native atlas to the support. -/
def nativeVertexSupportHomeomorph : G.vertexConstraint ≃ₜ (V → TrineLevel) :=
  (nativeVertexCarrierToSupport G φ).symm

theorem vertexBraneParam_supportHomeomorph (p : G.vertexConstraint) :
    vertexBraneParam G φ (nativeVertexSupportHomeomorph G φ p) = p.val := by
  have h := congrArg Subtype.val ((nativeVertexCarrierToSupport G φ).apply_symm_apply p)
  simpa only [nativeVertexCarrierToSupport, nativeVertexSupportHomeomorph,
    Homeomorph.trans_apply, Topology.IsEmbedding.toHomeomorph_apply_coe,
    Homeomorph.setCongr_apply] using h

/-- The actual native product atlas pulled to the full vertex subset. -/
@[instance_reducible] def nativeVertexSupportCharts :
    ChartedSpace (ModelPi (fun _ : V ↦ Fin 3 → ℝ)) G.vertexConstraint :=
  (nativeVertexSupportHomeomorph G φ).pullbackChartedSpace

theorem nativeVertexSupport_isManifold :
    letI := nativeVertexSupportCharts G φ
    IsManifold Iᵥ ∞ G.vertexConstraint :=
  (nativeVertexSupportHomeomorph G φ).pullback_isManifold Iᵥ ∞

/-- With the derived atlas, the literal support is diffeomorphic to the
original product of actual trine levels. -/
def nativeVertexSupportDiffeomorph :
    letI := nativeVertexSupportCharts G φ
    G.vertexConstraint ≃ₘ⟮Iᵥ, Iᵥ⟯ (V → TrineLevel) :=
  (nativeVertexSupportHomeomorph G φ).pullbackDiffeomorph Iᵥ ∞

theorem nativeVertexSupportDiffeomorph_val :
    letI := nativeVertexSupportCharts G φ
    vertexBraneParam G φ ∘ nativeVertexSupportDiffeomorph G φ =
      (Subtype.val : G.vertexConstraint → Ambient E) := by
  funext p
  simp only [nativeVertexSupportDiffeomorph, Homeomorph.coe_pullbackDiffeomorph,
    Function.comp_apply]
  exact vertexBraneParam_supportHomeomorph G φ p

/-- The inclusion into the original dart-sphere ambient is smooth. -/
theorem vertex_support_inclusion_smooth :
    letI := nativeVertexSupportCharts G φ
    ContMDiff Iᵥ Iₛ ∞ (Subtype.val : G.vertexConstraint → Ambient E) := by
  let := nativeVertexSupportCharts G φ
  have := nativeVertexSupport_isManifold G φ
  rw [← nativeVertexSupportDiffeomorph_val G φ]
  exact (contMDiff_vertexBraneParam G φ).comp (nativeVertexSupportDiffeomorph G φ).contMDiff

/-- The actual vertex parametrization annihilates the original physical
product sphere form, by its established Lagrangian geometry. -/
theorem nativeVertexEmbedded_form_zero :
    mpullback Iᵥ Iₛ (vertexBraneParam G φ)
      (sphereProductForm (Dart E)).val = 0 := by
  have h := (SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff_mpullback_eq_zero
    (hσ := (sphereProductForm_isSymplectic (Dart E)).isNondegenerate)
    (contMDiff_vertexBraneParam G φ)).mp
      (nativeVertexParam_isLagrangianEmbedding G φ).isLagrangianMap.isIsotropicMap
  simpa only [SmoothForm.coe_mpullback, Submodule.coe_zero] using
    congrArg (fun form : SmoothForm Iᵥ (V → TrineLevel) ℝ 2 ↦ form.val) h

/-- The literal vertex inclusion, with its derived actual atlas, also
annihilates that same original product sphere form. -/
theorem vertex_support_form_zero :
    letI := nativeVertexSupportCharts G φ
    mpullback Iᵥ Iₛ (Subtype.val : G.vertexConstraint → Ambient E)
      (sphereProductForm (Dart E)).val = 0 := by
  let := nativeVertexSupportCharts G φ
  have := nativeVertexSupport_isManifold G φ
  rw [← nativeVertexSupportDiffeomorph_val G φ,
    mpullback_comp ((nativeVertexSupportDiffeomorph G φ).contMDiff.mdifferentiable (by simp))
      ((contMDiff_vertexBraneParam G φ).mdifferentiable (by simp)),
    nativeVertexEmbedded_form_zero G φ, mpullback_zero]

include φ in
theorem nativeVertexSupport_compactSpace : CompactSpace G.vertexConstraint := by
  apply isCompact_iff_compactSpace.mp
  rw [← range_vertexBraneParam G φ]
  exact isCompact_range (contMDiff_vertexBraneParam G φ).continuous

include φ in
theorem nativeVertexSupport_sigmaCompactSpace : SigmaCompactSpace G.vertexConstraint := by
  have := nativeVertexSupport_compactSpace G φ
  infer_instance

/-- The relative pair presented by the actual embedded product of trines. -/
abbrev nativeVertexEmbeddedPair : TopPair.{0} :=
  TopPair.of (X := TopCat.of (Ambient E)) (A := TopCat.of (V → TrineLevel))
    (TopCat.ofHom ⟨vertexBraneParam G φ, (contMDiff_vertexBraneParam G φ).continuous⟩)
    (isEmbedding_vertexBraneParam G φ)

/-- The actual support comparison fixes every original ambient dart. -/
def nativeVertexSupportMap : nativeVertexEmbeddedPair G φ ⟶ vertexPair G :=
  TopPair.ofHom (𝟙 (TopCat.of (Ambient E)))
    (TopCat.ofHom (nativeVertexCarrierToSupport G φ : C(V → TrineLevel, G.vertexConstraint)))
    (by
      apply TopCat.ext
      intro p
      exact nativeVertexCarrierToSupport_val G φ p)

theorem nativeVertexSupportMap_fst :
    TopPair.Hom.fst (nativeVertexSupportMap G φ) = 𝟙 (TopCat.of (Ambient E)) := rfl

/-- The inverse comes from the actual inverse parametrization. The ambient
component remains the identity in both directions. -/
def nativeVertexSupportIso : nativeVertexEmbeddedPair G φ ≅ vertexPair G where
  hom := nativeVertexSupportMap G φ
  inv := TopPair.ofHom (𝟙 (TopCat.of (Ambient E)))
    (TopCat.ofHom (nativeVertexSupportHomeomorph G φ : C(G.vertexConstraint, V → TrineLevel)))
    (by
      apply TopCat.ext
      intro p
      exact vertexBraneParam_supportHomeomorph G φ p)
  hom_inv_id := TopPair.hom_ext_of_fst _ (Category.id_comp _)
  inv_hom_id := TopPair.hom_ext_of_fst _ (Category.id_comp _)

theorem isIso_nativeVertexSupportMap : IsIso (nativeVertexSupportMap G φ) := by
  change IsIso (nativeVertexSupportIso G φ).hom
  infer_instance

/-- The induced actual integral relative-homology isomorphism in every degree. -/
def nativeVertexSupportHomologyIso (n : ℕ) :
    (nativeVertexEmbeddedPair G φ).singularHomology (ModuleCat.of ℤ ℤ) n ≅
      (vertexPair G).singularHomology (ModuleCat.of ℤ ℤ) n :=
  TopPair.singularHomologyMapIso (ModuleCat.of ℤ ℤ) (nativeVertexSupportIso G φ) n

end JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
