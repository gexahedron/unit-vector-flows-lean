module

public import JainFirst.Pairwise.NativeCylindricalBrokenCharacters
public import JainFirst.Pairwise.NativeGraphFinalFrameVertexArea
public import JainFirst.Pairwise.CylindricalGraphBraneAttachment
public import JainFirst.Unconditional.CrossBlock.Energy.LowerFactor
import all JainFirst.Pairwise.NativeGraphFinalFrameVertexArea
import all JainFirst.Pairwise.NativeCylindricalBrokenCharacters
import all JainFirst.Pairwise.NativeImageCylinderCoefficients
import all TauCeti.Topology.Category.TopPair
import all Mathlib.Topology.Category.TopPair

/-!
# Physical lower-label area and the original graph degrees

The lower boundary is the actual fixed planar graph times the original
Hamiltonian image of the vertex brane. Contract its graph coordinate,
retain every original sphere coordinate, and apply relative integration
naturality to the original inverse-flow graph character. The whole lower
coefficient cylinder is used only for the already fixed degree evaluation;
physical integration is on the genuine Lagrangian graph label.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCollaredAreaDegree

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open GraphTrace NativeCylindricalReindex NativeCylindricalGraph
open CylindricalGraphBraneAttachment NativeCylindricalBroken.Characters
open GraphCoefficients.NativeVertexSupport GraphCoefficients.NativeFinalFrameVertexArea
open JainFirst.Unconditional.CrossBlock JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 16

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  (P : StripData (sphereProductForm (Dart E)))
  {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)

local notation "RD" => RemainingDart edge
local notation "Ambient" => (Dart E → UnitSphere)
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "IG" => sphereProductModel (Dart E)
local notation "IV" => nativeVertexModel V
local notation "IA" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "Form" => nativeLiftedCollarForm.prod (sphereProductForm RD)
local notation "L" => cobordismFixedBoundaryLower profile
  (compactSupport edge (chordFinalLower P G.vertexConstraint))
local notation "hω" => sphereProductForm_isSymplectic (Dart E)

/-- Forget only the exact planar graph and assemble every original dart. -/
def lowerGraphProjectionPair :
    TopPair.ofSubset (X := TopCat.of Target) L ⟶ finalVertexPair G P :=
  TopPair.ofSubsetMap (TopCat.ofHom (originalFullProjection edge)) (fun _ hz ↦ hz.2)

/-- Insert the original full graph at the point over zero of the same planar graph. -/
def lowerGraphInclusion (profile : ℝ → ℝ) : C(Ambient, Target) :=
  (lowerInclusionMap RD profile).comp (coordinatesC edge)

omit [Fintype V] in
/-- The actual insertion retains the original moved-vertex support. -/
theorem lowerGraphInclusion_mem (x : chordFinalLower P G.vertexConstraint) :
    lowerGraphInclusion edge profile x.val ∈ L := by
  refine ⟨⟨0, rfl⟩, ?_⟩
  exact (coordinates_mem_compactSupport edge _ x.val).mpr x.property

/-- The relative inclusion is at the same actual fixed lower label. -/
def lowerGraphInclusionPair :
    finalVertexPair G P ⟶ TopPair.ofSubset (X := TopCat.of Target) L :=
  TopPair.ofSubsetMap (TopCat.ofHom (lowerGraphInclusion edge profile))
    (fun x hx ↦ lowerGraphInclusion_mem G edge P (profile := profile) ⟨x, hx⟩)

omit [Fintype V] in
include hprofile in
/-- The physical contraction of the graph makes this full-dart projection
and insertion inverse on relative homology. -/
theorem lowerGraphProjection_inclusion_homology :
    TopPair.singularHomologyMap (lowerGraphProjectionPair G edge P (profile := profile)) Zₘ 2 ≫
      TopPair.singularHomologyMap (lowerGraphInclusionPair G edge P (profile := profile)) Zₘ 2 =
        𝟙 _ := by
  have hcomp : lowerGraphProjectionPair G edge P (profile := profile) ≫
      lowerGraphInclusionPair G edge P (profile := profile) =
      mixedStageCobordismLowerProjectionPair profile
        (compactSupport edge (chordFinalLower P G.vertexConstraint)) ≫
      mixedStageCobordismLowerInclusionPair profile
        (compactSupport edge (chordFinalLower P G.vertexConstraint)) := by
    apply TopPair.hom_ext_of_fst
    apply TopCat.ext
    intro x
    change lowerGraphInclusion edge profile (assemble edge (x.1.2, x.2)) =
      ((cobordismFixedPlanarParam profile 0, x.1.2), x.2)
    dsimp only [lowerGraphInclusion, ContinuousMap.comp_apply, coordinatesC,
      ContinuousMap.coe_mk, lowerInclusionMap]
    rw [coordinates_assemble]
  rw [← TopPair.singularHomologyMap_comp, hcomp, TopPair.singularHomologyMap_comp]
  exact mixedStageCobordismLowerProjectionPair_comp_inclusion_homology profile
    (compactSupport edge (chordFinalLower P G.vertexConstraint)) hprofile.continuous 2

/-- The insertion is smooth in all original graph coordinates. -/
theorem lowerGraphInclusion_smooth :
    ContMDiff IG IA ∞ (lowerGraphInclusion edge profile) :=
  (contMDiff_lowerInclusionMap RD profile).comp (contMDiff_coordinates edge)

/-- The fixed planar graph contributes zero to the pulled-back physical form. -/
theorem lowerGraphInclusion_mpullback :
    mpullback IG IA (lowerGraphInclusion edge profile) (Form).val =
      (sphereProductForm (Dart E)).val := by
  change mpullback IG IA ((lowerInclusionMap RD profile) ∘ coordinates edge) (Form).val = _
  rw [mpullback_comp ((contMDiff_coordinates edge).mdifferentiable (by simp))
    ((contMDiff_lowerInclusionMap RD profile).mdifferentiable (by simp)),
    mpullback_lowerInclusion_nativeForm]
  simpa only [SmoothForm.coe_mpullback, lowerFactorForm, compactForm,
    SmoothTwoForm.prod_def] using congrArg Subtype.val (coordinates_mpullback edge)

variable {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (s : Finset E)

local instance lowerDegreeTraceCharts : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance lowerDegreeTraceManifold :
    IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local notation "U" => cobordismFixedBoundaryUpper hR (remainingStage edge s)
local notation "j₀" => lowerEmbedding G φ edge P hprofile
local notation "j₁" => upperEmbedding edge hR s
local notation "hj₀" => lowerEmbedding_range G φ edge P hprofile
local notation "hj₁" => upperEmbedding_range edge hR s
local notation "hL₀" => lowerEmbedding_isLagrangian G φ edge P hprofile
local notation "hL₁" => upperEmbedding_isLagrangian edge hR s

/-- On the original graph slice, full-product relative integration is the
actual original Hamiltonian-image vertex integration. -/
theorem pairDiscArea_lowerGraphInclusion
    (B : ↥((finalVertexPair G P).singularHomology Zₘ 2)) :
    pairDiscArea RD j₀ j₁ hj₀ hj₁ hL₀ hL₁ false
      (TopPair.singularHomologyMap (lowerGraphInclusionPair G edge P (profile := profile)) Zₘ 2 B) =
        finalVertexSupportArea G φ P B := by
  let c₀ := pairLabelCharts RD j₀ j₁ hj₀ hj₁ 0
  have := pairLabel_isManifold RD j₀ j₁ hj₀ hj₁ 0
  have := pairLabel_sigmaCompact RD j₀ j₁ hj₀ hj₁ 0
  let := finalVertexSupportCharts G φ P
  have := finalVertexSupport_isManifold G φ P
  have := finalVertexSupport_sigmaCompactSpace G φ P
  let gfun : chordFinalLower P G.vertexConstraint → nativeTwoLabels L U 0 :=
    fun x ↦ ⟨lowerGraphInclusion edge profile x.val,
      lowerGraphInclusion_mem G edge P x⟩
  have hg : ContMDiff IV (pairBrane RD j₀ j₁ 0).model ∞ gfun :=
    (pairLabel_isSmoothEmbedding RD j₀ j₁ hj₀ hj₁ 0).contMDiff_iff_comp.mpr
      ((lowerGraphInclusion_smooth edge (profile := profile)).comp
        (finalVertex_support_inclusion_smooth G φ P))
  have hnat := relativeArea_naturality
    (finalVertex_support_inclusion_smooth G φ P) IsEmbedding.subtypeVal
    (pairLabel_isSmoothEmbedding RD j₀ j₁ hj₀ hj₁ 0).contMDiff IsEmbedding.subtypeVal
    (lowerGraphInclusion_smooth edge (profile := profile)) hg (g := gfun) rfl
    (sphereProductForm (Dart E)) ((SmoothForm.isClosed_def _).mp (hω).isClosed)
    (finalVertex_support_form_zero G φ P)
    Form (nativeForm_closed RD) (pairLabel_pullback_zero RD j₀ j₁ hj₀ hj₁ hL₀ hL₁ 0)
    (lowerGraphInclusion_mpullback edge (profile := profile))
  have hmap : lowerGraphInclusionPair G edge P (profile := profile) ≫
      TopPair.ofSubsetMap (𝟙 (TopCat.of Target))
        (stripLabel_mapsTo_nativeTwoLabels RD false) =
      continuousRelativePairMap
        (finalVertex_support_inclusion_smooth G φ P) IsEmbedding.subtypeVal
        (pairLabel_isSmoothEmbedding RD j₀ j₁ hj₀ hj₁ 0).contMDiff IsEmbedding.subtypeVal
        (lowerGraphInclusion_smooth edge (profile := profile)) hg (g := gfun) rfl :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)
  have he := ConcreteCategory.congr_hom hnat B
  rw [ModuleCat.comp_apply, ← hmap, TopPair.singularHomologyMap_comp, ModuleCat.comp_apply] at he
  exact he

/-- The original lower-label physical area is the original moved graph
area of its full-dart projection, with no replaced class or support. -/
theorem pairDiscArea_lower_eq_original
    (B : DiscClass (M := Target) (stripLabels L U false)) :
    pairDiscArea RD j₀ j₁ hj₀ hj₁ hL₀ hL₁ false B =
      finalVertexSupportArea G φ P
        (TopPair.singularHomologyMap (lowerGraphProjectionPair G edge P (profile := profile)) Zₘ 2 B) := by
  have hid := ConcreteCategory.congr_hom
    (lowerGraphProjection_inclusion_homology G edge P hprofile) B
  simp only [ModuleCat.comp_apply, ModuleCat.id_apply] at hid
  conv_lhs => rw [← hid]
  exact pairDiscArea_lowerGraphInclusion G φ edge P hprofile hR s _

omit [Fintype V] in
/-- The original global degree's lower restriction is the same inverse-flow
graph character, on the same full-dart projection. -/
theorem movingEvaluation_lower_disc_eq_original
    (B : DiscClass (M := Target) (stripLabels L U false)) :
    movingEvaluation G φ edge (chordTimeOneHomeomorph P hω)
      (chordTimeOneHomotopic P hω) hR (Fact.out (p := R < 1 / 8)) s profile
      (PolygonClass.disc (X := TopCat.of Target) (stripLabels L U) false B) =
    (finalVertexImageBrane G φ P).evaluate
      (TopPair.singularHomologyMap (lowerGraphProjectionPair G edge P (profile := profile)) Zₘ 2 B) := by
  let inclusion := PolygonClass.labelPairMap
        (X := TopCat.of Target) (Y := TopCat.of Target)
        (movingLabels G edge (chordTimeOneHomeomorph P hω) hR s profile)
        (commonLabels G edge (chordTimeOneHomeomorph P hω) hR s)
        (𝟙 (TopCat.of Target)) id
        (movingLabels_mapsTo G edge (chordTimeOneHomeomorph P hω) hR s profile) false
  have hdisc : movingEvaluation G φ edge (chordTimeOneHomeomorph P hω)
      (chordTimeOneHomotopic P hω) hR (Fact.out (p := R < 1 / 8)) s profile
      (PolygonClass.disc (X := TopCat.of Target) (stripLabels L U) false B) =
      (commonLowerBrane G φ edge (chordTimeOneHomeomorph P hω)
        (chordTimeOneHomotopic P hω)).evaluate
        (TopPair.singularHomologyMap inclusion Zₘ 2 B) :=
    movingEvaluation_disc G φ edge (chordTimeOneHomeomorph P hω)
      (chordTimeOneHomotopic P hω) hR (Fact.out (p := R < 1 / 8)) s profile false B
  rw [hdisc, commonLowerBrane_evaluate, finalVertexImageBrane_evaluate]
  have hmap : inclusion ≫
        commonLowerAssembly G edge (chordTimeOneHomeomorph P hω) ≫
        GraphCoefficients.imageCylinderProjection G (chordTimeOneHomeomorph P hω) =
      lowerGraphProjectionPair G edge P (profile := profile) := by
    apply TopPair.hom_ext_of_fst
    exact TopCat.ext fun _ ↦ rfl
  have hhom := congrArg (fun f ↦ TopPair.singularHomologyMap f Zₘ 2) hmap
  have he := ConcreteCategory.congr_hom hhom B
  simp only [TopPair.singularHomologyMap_comp, ModuleCat.comp_apply] at he
  exact congrArg (fun q ↦ GraphCoefficients.vertexDegrees G φ
    (TopPair.singularHomologyMap
      (CoefficientTransport.imagePairIso G.vertexConstraint
        (chordTimeOneHomeomorph P hω)).inv Zₘ 2 q)) he

/-- **The lower physical area equals `2π` times the sum of the already
registered original graph degrees.** No degree is defined using area. -/
theorem pairDiscArea_lower_eq_two_pi_mul_originalDegree
    (B : DiscClass (M := Target) (stripLabels L U false)) :
    pairDiscArea RD j₀ j₁ hj₀ hj₁ hL₀ hL₁ false B =
      (2 * Real.pi) * ((∑ e : E,
        movingEvaluation G φ edge (chordTimeOneHomeomorph P hω)
          (chordTimeOneHomotopic P hω) hR (Fact.out (p := R < 1 / 8)) s profile
          (PolygonClass.disc (X := TopCat.of Target) (stripLabels L U) false B) e : ℤ) : ℝ) := by
  rw [pairDiscArea_lower_eq_original G φ edge P hprofile hR s B,
    finalVertexSupportArea_eq_two_pi_mul_sum_imageBrane G φ P,
    movingEvaluation_lower_disc_eq_original G φ edge P hR s B]

end JainFirst.Unconditional.ContinuationCollaredAreaDegree
