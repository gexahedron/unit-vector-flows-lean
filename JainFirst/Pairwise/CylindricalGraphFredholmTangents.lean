module

public import JainFirst.Pairwise.CylindricalGraphBraneAttachment
public import JainFirst.Pairwise.MixedStageCobordismRelativeLowerFactors
import all JainFirst.Pairwise.MixedStageCobordismRelativeLowerFactors
import all TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.Pairwise.NativeCylindricalEndsSimultaneousImage

/-!
# Tangent geometry of the original cylindrical ends

The compact end embeddings below use exactly the existing full original dart
parametrizations, followed by the constructed selected-edge coordinate map.
Their transversality to the original moved vertex is deduced from the retained
physical endpoint nondegeneracy.  No cylindrical transversality certificate is
assumed.

The local range lemma identifies the tangent of an actual embedded Lagrangian
with any full Lagrangian end chart whose image lies in it.  It will apply to
the literal open horizontal cylinders in the completed trace, including all
polar points of their compact factors.
-/

@[expose] public noncomputable section

open Function Manifold Module Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.CylindricalGraphFredholm

open Floer Floer.V4 GraphTrace NativeInterface.V2 NativeCylindricalGraph
  NativeCylindricalReindex NativeCylindricalOriginalEnds
  GraphCoefficients.NativeVertexSupport CylindricalGraphBraneAttachment

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

section LocalRange

variable {E H M F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁}
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {form : SmoothTwoForm I M} (hform : form.IsNondegenerate)
  {f : N₀ → M} {g : N₁ → M}

/-- A full Lagrangian local parametrization contained in the actual embedded
Lagrangian has precisely its actual tangent image.  The lift into the original
embedding is constructed from range membership and is proved smooth. -/
theorem tangent_range_eq_of_local_range
    (hf : ContMDiff I₀ I ∞ f) (hLf : hform.IsLagrangianMap I₀ f)
    (hg : hform.IsLagrangianEmbedding I₁ g)
    (U : TopologicalSpace.Opens N₀) (hU : ∀ x : U, f x.val ∈ range g)
    (x : U) (y : N₁) (hxy : f x.val = g y) :
    (mfderiv I₀ I f x.val).range = (mfderiv I₁ I g y).range := by
  let lift : U → N₁ := fun z ↦ (hU z).choose
  have hlift (z : U) : g (lift z) = f z.val := (hU z).choose_spec
  have heq : g ∘ lift = f ∘ (Subtype.val : U → N₀) := funext hlift
  have hs : ContMDiff I₀ I₁ ∞ lift := by
    rw [hg.isSmoothEmbedding.contMDiff_iff_comp, heq]
    exact hf.comp contMDiff_subtype_val
  have hpoint : lift x = y := hg.isSmoothEmbedding.isEmbedding.injective
    ((hlift x).trans hxy)
  have hchain := mfderiv_comp x
    (hg.isImmersion.contMDiff.mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp))
  have hchain' : (mfderiv I₀ I (g ∘ lift) x).range =
      (mfderiv I₀ I₁ lift x).range.map (mfderiv I₁ I g (lift x)).toLinearMap := by
    rw [hchain, ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp]
  rw [heq, TauCeti.Manifold.range_mfderiv_comp_subtype_val] at hchain'
  have hle : (mfderiv I₀ I f x.val).range ≤ (mfderiv I₁ I g y).range := by
    rw [hchain', hpoint]
    intro v hv
    obtain ⟨w, -, rfl⟩ := Submodule.mem_map.mp hv
    exact ⟨w, rfl⟩
  have hdim₀ := (SmoothTwoForm.IsNondegenerate.isLagrangianMap_iff_forall.mp hLf x.val).two_mul_finrank
  have hdim₁ := (SmoothTwoForm.IsNondegenerate.isLagrangianMap_iff_forall.mp
    hg.isLagrangianMap y).two_mul_finrank
  change 2 * finrank ℝ (show Submodule ℝ E from (mfderiv I₀ I f x.val).range) =
    finrank ℝ E at hdim₀
  change 2 * finrank ℝ (show Submodule ℝ E from (mfderiv I₁ I g y).range) =
    finrank ℝ E at hdim₁
  have hdim : finrank ℝ (show Submodule ℝ E from (mfderiv I₀ I f x.val).range) =
      finrank ℝ (show Submodule ℝ E from (mfderiv I₁ I g y).range) := by omega
  exact Submodule.eq_of_le_of_finrank_eq hle hdim

end LocalRange

section LinearProducts

/-- Complementary factor pairs remain complementary on their literal product. -/
theorem isCompl_prod {E F : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {L₀ L₁ : Submodule ℝ E}
    {Q₀ Q₁ : Submodule ℝ F} (hL : IsCompl L₀ L₁) (hQ : IsCompl Q₀ Q₁) :
    IsCompl (L₀.prod Q₀) (L₁.prod Q₁) := by
  constructor
  · rw [disjoint_iff, Submodule.prod_inf_prod, hL.inf_eq_bot, hQ.inf_eq_bot,
      Submodule.prod_bot]
  · rw [codisjoint_iff, Submodule.prod_sup_prod, hL.sup_eq_top, hQ.sup_eq_top,
      Submodule.prod_top]

/-- A graph with nonzero imaginary slope is transverse to the horizontal line. -/
theorem planar_graph_isCompl_horizontal {m : ℝ} (hm : m ≠ 0) :
    IsCompl (ℝ ∙ (⟨1, m⟩ : ℂ)) (ℝ ∙ (1 : ℂ)) := by
  have hn : (⟨1, m⟩ : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    exact one_ne_zero this
  apply (Submodule.isCompl_iff_disjoint _ _ (by
    simp only [finrank_span_singleton hn, finrank_span_singleton one_ne_zero,
      Complex.finrank_real_complex]
    omega)).mpr
  rw [Submodule.disjoint_def]
  intro z hz hw
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hz
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hw
  have hi := congrArg Complex.im (ha.trans hb.symm)
  have ham : a * m = 0 := by simpa using hi
  have ha0 : a = 0 := (mul_eq_zero.mp ham).resolve_right hm
  rw [← ha, ha0, zero_smul]

/-- The derivative of the original smooth graph gives that same complementary
line, without replacing the graph by an abstract line presentation. -/
theorem planar_tangent_isCompl_horizontal {profile : ℝ → ℝ}
    (hprofile : ContDiff ℝ ∞ profile) (x : ℝ) (hx : deriv profile x ≠ 0) :
    IsCompl (show Submodule ℝ ℂ from
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (cobordismFixedPlanarParam profile) x).range)
      (ℝ ∙ (1 : ℂ)) := by
  rw [mixedStageCobordismRelativePlanarTangent_eq hprofile]
  exact planar_graph_isCompl_horizontal hx

end LinearProducts

section OriginalCompactEnds

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)

local notation "IC" => compactModel edge
local notation "hC" =>
  (SmoothTwoForm.IsNondegenerate.prod
    (SmoothTwoForm.IsNondegenerate.prod isSymplectic_sphereAreaForm.isNondegenerate
      isSymplectic_sphereAreaForm.isNondegenerate)
    (SmoothTwoForm.IsSymplectic.isNondegenerate
      (sphereProductForm_isSymplectic (RemainingDart edge))))

/-- The same original compact end carrier in the constructed full coordinates. -/
def compactEndParam (i : Finset E × Bool) : NativeStageCarrier i.1 → Compact edge :=
  coordinates edge ∘ nativeTraceEndStageParam hR hsmall edge i

theorem compactEndParam_isSmoothEmbedding (i : Finset E × Bool) :
    Manifold.IsSmoothEmbedding (nativeStageModel i.1) IC ∞
      (compactEndParam edge hR hsmall i) :=
  (coordinateDiffeomorph edge).isSmoothEmbedding_comp (by simp)
    (nativeTraceEndStageParam_isLagrangianEmbedding hR hsmall edge i).isSmoothEmbedding

/-- The end embedding retains the original compact carrier, including its poles. -/
def compactEndEmbedding (i : Finset E × Bool) :
    SmoothEmbedding (nativeStageModel i.1) IC ∞ (NativeStageCarrier i.1) (Compact edge) :=
  SmoothEmbedding.ofIsSmoothEmbedding _ (compactEndParam_isSmoothEmbedding edge hR hsmall i)

@[simp] theorem compactEndEmbedding_apply (i : Finset E × Bool)
    (p : NativeStageCarrier i.1) :
    compactEndEmbedding edge hR hsmall i p = compactEndParam edge hR hsmall i p :=
  SmoothEmbedding.ofIsSmoothEmbedding_apply _ _ _

@[simp] theorem compactEndEmbedding_coe (i : Finset E × Bool) :
    (compactEndEmbedding edge hR hsmall i : NativeStageCarrier i.1 → Compact edge) =
      compactEndParam edge hR hsmall i :=
  funext (compactEndEmbedding_apply edge hR hsmall i)

/-- Read the existing moved embedding as its original flow parametrization. -/
theorem movedLowerEmbedding_coe (P : StripData (sphereProductForm (Dart E))) :
    (movedLowerEmbedding G φ edge P : (V → TrineLevel) → Compact edge) =
      movedLowerParam G φ edge P :=
  funext (movedLowerEmbedding_apply G φ edge P)

theorem compactEndParam_isLagrangian (i : Finset E × Bool) :
    (hC).IsLagrangianEmbedding (nativeStageModel i.1)
      (compactEndParam edge hR hsmall i) := by
  apply (SmoothTwoForm.IsNondegenerate.isLagrangianEmbedding_iff_of_isSmoothEmbedding
    (compactEndParam_isSmoothEmbedding edge hR hsmall i)).mpr
  exact (SmoothTwoForm.IsNondegenerate.isLagrangianMap_diffeomorph_comp_iff
    (hσ₂ := hC) (coordinateDiffeomorph edge) (coordinates_mpullback edge)).mpr
      (nativeTraceEndStageParam_isLagrangianEmbedding hR hsmall edge i).isLagrangianMap

omit [Fintype E] in
theorem compactEndParam_range (i : Finset E × Bool) :
    range (compactEndParam edge hR hsmall i) =
      compactSupport edge (range (nativeTraceEndStageParam hR hsmall edge i)) := by
  rw [compactEndParam, range_comp]
  exact image_coordinates_support edge _

/-- Retained original Hamiltonian endpoint nondegeneracy becomes transverse
intersection of these exact compact embeddings after the actual time-one flow. -/
theorem compactEnd_tangent_isCompl (P : StripData (sphereProductForm (Dart E)))
    (i : Finset E × Bool)
    (hEnd : NondegenerateChordEndpoints
      (I₀ := nativeVertexModel V) (I₁ := nativeStageModel i.1)
      P (vertexBraneParam G φ) (nativeTraceEndStageParam hR hsmall edge i))
    (p : V → TrineLevel) (q : NativeStageCarrier i.1)
    (hpq : movedLowerParam G φ edge P p = compactEndParam edge hR hsmall i q) :
    IsCompl (mfderiv (nativeVertexModel V) IC (movedLowerParam G φ edge P) p).range
      (mfderiv (nativeStageModel i.1) IC (compactEndParam edge hR hsmall i) q).range := by
  have hnd : NondegeneratePair P (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
      (vertexBraneParam G φ) (nativeTraceEndStageParam hR hsmall edge i) (chordFlow P 0) :=
    nondegeneratePair_chordFlow P (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
      (vertexBraneParam G φ) (nativeTraceEndStageParam hR hsmall edge i)
      (nativeVertexParam_isLagrangianEmbedding G φ)
      (nativeTraceEndStageParam_isLagrangianEmbedding hR hsmall edge i)
      (mixedStage_complementary_dimensions G φ i.1).symm hEnd
  have hfull : chordFlow P 0 1 (vertexBraneParam G φ p) =
      nativeTraceEndStageParam hR hsmall edge i q :=
    (coordinateDiffeomorph edge).injective hpq
  have hc := chordFlowForward_tangent_isCompl P
    (sphereProductForm_isSymplectic (Dart E)) hnd p q hfull
  change IsCompl
    (mfderiv (nativeVertexModel V) IC
      ((coordinateDiffeomorph edge) ∘ (chordFlow P 0 1 ∘ vertexBraneParam G φ)) p).range
    (mfderiv (nativeStageModel i.1) IC
      ((coordinateDiffeomorph edge) ∘ nativeTraceEndStageParam hR hsmall edge i) q).range
  rw [(coordinateDiffeomorph edge).range_mfderiv_diffeomorph_comp (by simp),
    (coordinateDiffeomorph edge).range_mfderiv_diffeomorph_comp (by simp),
    show (chordFlow P 0 1 ∘ vertexBraneParam G φ) p =
      nativeTraceEndStageParam hR hsmall edge i q from hfull]
  exact Submodule.isCompl_map
    ((coordinateDiffeomorph edge).mfderivToContinuousLinearEquiv (by simp)
      (nativeTraceEndStageParam hR hsmall edge i q)).toLinearEquiv hc

end OriginalCompactEnds

end JainFirst.Pairwise.CylindricalGraphFredholm
