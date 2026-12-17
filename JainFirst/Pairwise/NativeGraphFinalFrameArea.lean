module

public import JainFirst.Pairwise.NativeGraphFinalFrameVertexArea
public import JainFirst.Pairwise.NativeGraphClosedArea
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import all JainFirst.NativeInterface.V2.Application

/-!
# Actual moved-vertex and all-stage family area for the same Hamiltonian datum

The original datum P moves only the true vertex lower support by its actual
forward time-one map. Every upper stage remains the original literal compact
stage. The lower coefficient brane is the original graph brane transported by
the existing actual inverse image-pair map over the same ambient background;
all upper coefficient branes are the original ones. No degree is chosen from
area, and no new Hamiltonian, graph family or coefficient lift is selected.

Physical product-form integration on each literal support, followed by the
actual closed-class disc decomposition, gives the common area-degree formula.
The explicit source label none makes the finite family nonempty even for an
empty edge type. This module makes no strip-energy or endpoint-gauge claim.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Classical Set TauCeti
open scoped BigOperators ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace JainFirst.Pairwise.GraphCoefficients.NativeGraphFinalFrameArea

open Floer Floer.V4 NativeInterface.V2
open NativeVertexSupport NativeStageSupport NativeStageArea NativeFinalFrameVertexArea
open JainFirst.Unconditional.Extraction.EnergyArea

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (P : StripData (sphereProductForm (Dart E)))

local notation "Iₛ" => sphereProductModel (Dart E)

/-- The exact final-time lower image and every unchanged original compact stage. -/
def finalFrameLabels : Option (Finset E) → Set (Ambient E)
  | none => chordFinalLower P G.vertexConstraint
  | some s => edgeStage s

abbrev finalFrameLabelPair (j : Option (Finset E)) : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (Ambient E)) (finalFrameLabels G P j)

/-- Forward Hamiltonian flow changes no native source model. -/
abbrev finalFrameLabelModel (j : Option (Finset E)) :=
  (mixedStageLabelBrane G φ j).model

/-- Each literal support has its actual inherited native atlas. -/
@[instance_reducible] def finalFrameLabelSupportCharts (j : Option (Finset E)) :
    ChartedSpace (mixedStageLabelBrane G φ j).chartSpace (finalFrameLabels G P j) := by
  cases j with
  | none =>
      dsimp +instances only [finalFrameLabels, mixedStageLabelBrane]
      rw [NativeGraphArea.graphBranes_vertex_record G φ]
      exact finalVertexSupportCharts G φ P
  | some s => exact nativeStageSupportCharts s

theorem finalFrameLabelSupport_isManifold (j : Option (Finset E)) :
    letI := finalFrameLabelSupportCharts G φ P j
    IsManifold (finalFrameLabelModel G φ j) ∞ (finalFrameLabels G P j) := by
  cases j with
  | none =>
      dsimp +instances only [finalFrameLabels, finalFrameLabelModel,
        finalFrameLabelSupportCharts, mixedStageLabelBrane]
      exact finalVertexSupport_isManifold G φ P
  | some s => exact nativeStageSupport_isManifold s

include φ in
theorem finalFrameLabelSupport_sigmaCompactSpace (j : Option (Finset E)) :
    SigmaCompactSpace (finalFrameLabels G P j) := by
  cases j with
  | none => exact finalVertexSupport_sigmaCompactSpace G φ P
  | some s => exact nativeStageSupport_sigmaCompactSpace s

/-- The same inherited atlas supplies a genuine smooth embedding of each
literal support, including the actual time-one vertex image. -/
theorem finalFrameLabel_support_isSmoothEmbedding (j : Option (Finset E)) :
    letI := finalFrameLabelSupportCharts G φ P j
    Manifold.IsSmoothEmbedding (finalFrameLabelModel G φ j) Iₛ ∞
      (Subtype.val : finalFrameLabels G P j → Ambient E) := by
  cases j with
  | none =>
      dsimp +instances only [finalFrameLabels, finalFrameLabelModel,
        finalFrameLabelSupportCharts, mixedStageLabelBrane]
      exact finalVertex_support_isSmoothEmbedding G φ P
  | some s =>
      change letI := nativeStageSupportCharts s
        Manifold.IsSmoothEmbedding (nativeStageModel s) Iₛ ∞
          (Subtype.val : edgeStage s → Ambient E)
      let := nativeStageSupportCharts s
      let := nativeStageSupport_isManifold s
      rw [← nativeStageSupportDiffeomorph_val s]
      exact isSmoothEmbedding_comp_diffeomorph (nativeStageSupportDiffeomorph s)
        (nativeStageParam_isLagrangianEmbedding s).isSmoothEmbedding

theorem finalFrameLabel_support_inclusion_smooth (j : Option (Finset E)) :
    letI := finalFrameLabelSupportCharts G φ P j
    ContMDiff (finalFrameLabelModel G φ j) Iₛ ∞
      (Subtype.val : finalFrameLabels G P j → Ambient E) := by
  let : ChartedSpace (mixedStageLabelBrane G φ j).chartSpace
      (finalFrameLabels G P j) := finalFrameLabelSupportCharts G φ P j
  exact (finalFrameLabel_support_isSmoothEmbedding G φ P j).contMDiff

/-- The original physical sphere product form vanishes on every actual label. -/
theorem finalFrameLabel_support_form_zero (j : Option (Finset E)) :
    letI := finalFrameLabelSupportCharts G φ P j
    mpullback (finalFrameLabelModel G φ j) Iₛ
      (Subtype.val : finalFrameLabels G P j → Ambient E)
      (sphereProductForm (Dart E)).val = 0 := by
  cases j with
  | none =>
      dsimp +instances only [finalFrameLabels, finalFrameLabelModel,
        finalFrameLabelSupportCharts, mixedStageLabelBrane]
      exact finalVertex_support_form_zero G φ P
  | some s => exact support_form_zero s

/-- The actual lower image brane and the original upper branes all lie over
the very same original integral graph background. -/
def finalFrameBranes (j : Option (Finset E)) :
    BackgroundBrane (finalFrameLabelPair G P j)
      (ModuleCat.of ℤ (E → ℤ)) (background (E := E)) :=
  match j with
  | none => finalVertexImageBrane G φ P
  | some s => branes G φ (some s)

omit [Fintype V] [DecidableEq E] in
/-- The original full-graph vertex character is read after the true inverse
time-one pair map, rather than replaced by an area-defined integer. -/
theorem finalFrameBranes_vertex_evaluate
    (B : ↥((finalFrameLabelPair G P none).singularHomology Zₘ 2)) :
    (finalFrameBranes G φ P none).evaluate B = vertexDegrees G φ
      (TopPair.singularHomologyMap
        (CoefficientTransport.imagePairIso G.vertexConstraint
          (chordTimeOneHomeomorph P (sphereProductForm_isSymplectic (Dart E)))).inv Zₘ 2 B) :=
  finalVertexImageBrane_evaluate G φ P B

/-- The full family character uses precisely these original or genuinely
transported original branes over the unchanged original background. -/
def finalFramePolygonDegrees :
    PolygonClass (TopCat.of (Ambient E)) (finalFrameLabels G P) →ₗ[ℤ] (E → ℤ) :=
  PolygonClass.evaluate (X := TopCat.of (Ambient E))
    (M := ModuleCat.of ℤ (E → ℤ)) (χ := background (E := E))
    (finalFrameLabels G P) (finalFrameBranes G φ P)

def finalFrameFamilyTotalDegree :
    PolygonClass (TopCat.of (Ambient E)) (finalFrameLabels G P) →ₗ[ℤ] ℤ :=
  (∑ e : E, (LinearMap.proj e : (E → ℤ) →ₗ[ℤ] ℤ)).comp
    (finalFramePolygonDegrees G φ P)

/-- Physical integration of the same original product form on the exact
moved-vertex/all-original-stage family and its actual per-label atlases. -/
def finalFrameFamilyArea :
    PolygonClass (TopCat.of (Ambient E)) (finalFrameLabels G P) →ₗ[ℤ] ℝ := by
  letI (j : Option (Finset E)) :
      ChartedSpace (mixedStageLabelBrane G φ j).chartSpace (finalFrameLabels G P j) :=
    finalFrameLabelSupportCharts G φ P j
  letI (j : Option (Finset E)) :
      IsManifold (finalFrameLabelModel G φ j) ∞ (finalFrameLabels G P j) :=
    finalFrameLabelSupport_isManifold G φ P j
  letI (j : Option (Finset E)) : SigmaCompactSpace (finalFrameLabels G P j) :=
    finalFrameLabelSupport_sigmaCompactSpace G φ P j
  exact areaEvaluationFamily (finalFrameLabels G P) (finalFrameLabelModel G φ)
    (sphereProductForm (Dart E))
    ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic (Dart E)).isClosed)
    (finalFrameLabel_support_inclusion_smooth G φ P) (finalFrameLabel_support_form_zero G φ P)

omit [Fintype V] [DecidableEq E] in
theorem finalFramePolygonDegrees_disc (j : Option (Finset E))
    (B : ↥((finalFrameLabelPair G P j).singularHomology Zₘ 2)) :
    finalFramePolygonDegrees G φ P
      (PolygonClass.disc (X := TopCat.of (Ambient E)) (finalFrameLabels G P) j B) =
        (finalFrameBranes G φ P j).evaluate B := by
  rw [finalFramePolygonDegrees, PolygonClass.evaluate_disc]

omit [Fintype V] [DecidableEq E] in
theorem finalFrameFamilyTotalDegree_disc (j : Option (Finset E))
    (B : ↥((finalFrameLabelPair G P j).singularHomology Zₘ 2)) :
    finalFrameFamilyTotalDegree G φ P
      (PolygonClass.disc (X := TopCat.of (Ambient E)) (finalFrameLabels G P) j B) =
        ∑ e : E, (finalFrameBranes G φ P j).evaluate B e := by
  change (∑ e : E, (LinearMap.proj e : (E → ℤ) →ₗ[ℤ] ℤ))
    (finalFramePolygonDegrees G φ P _) = _
  rw [finalFramePolygonDegrees_disc, LinearMap.sum_apply]
  rfl

/-- Each label normalization is derived from integration on that exact
literal support and its actual original or transported coefficient brane. -/
theorem finalFrameFamilyArea_disc (j : Option (Finset E))
    (B : ↥((finalFrameLabelPair G P j).singularHomology Zₘ 2)) :
    finalFrameFamilyArea G φ P
        (PolygonClass.disc (X := TopCat.of (Ambient E)) (finalFrameLabels G P) j B) =
      (2 * Real.pi) * ((∑ e : E, (finalFrameBranes G φ P j).evaluate B e : ℤ) : ℝ) := by
  let (j : Option (Finset E)) :
      ChartedSpace (mixedStageLabelBrane G φ j).chartSpace (finalFrameLabels G P j) :=
    finalFrameLabelSupportCharts G φ P j
  let (j : Option (Finset E)) :
      IsManifold (finalFrameLabelModel G φ j) ∞ (finalFrameLabels G P j) :=
    finalFrameLabelSupport_isManifold G φ P j
  let (j : Option (Finset E)) : SigmaCompactSpace (finalFrameLabels G P j) :=
    finalFrameLabelSupport_sigmaCompactSpace G φ P j
  rw [finalFrameFamilyArea, areaEvaluationFamily_disc]
  cases j with
  | none =>
      dsimp only [finalFrameLabelPair, finalFrameLabels] at B
      dsimp +instances only [finalFrameLabels, finalFrameLabelModel,
        finalFrameLabelSupportCharts, mixedStageLabelBrane, finalFrameBranes]
      change finalVertexSupportArea G φ P B =
        (2 * Real.pi) * ((∑ e : E, (finalVertexImageBrane G φ P).evaluate B e : ℤ) : ℝ)
      exact finalVertexSupportArea_eq_two_pi_mul_sum_imageBrane G φ P B
  | some s =>
      change nativeStageSupportArea s B =
        (2 * Real.pi) * ((∑ e : E, (branes G φ (some s)).evaluate B e : ℤ) : ℝ)
      rw [branes_evaluate]
      exact nativeStageSupportArea_eq_two_pi_mul_sum_stageDegrees s B

/-- On every zero-complete-boundary class in this exact same-datum family,
physical area is 2π times the transported original total graph character. -/
theorem finalFrameFamilyArea_eq_two_pi_mul_totalDegree
    (a : PolygonClass (TopCat.of (Ambient E)) (finalFrameLabels G P))
    (ha : PolygonClass.boundary (X := TopCat.of (Ambient E)) (finalFrameLabels G P) a = 0) :
    finalFrameFamilyArea G φ P a =
      (2 * Real.pi) * (finalFrameFamilyTotalDegree G φ P a : ℝ) := by
  let := compactStageAmbient_simplyConnected (E := E)
  obtain ⟨z, hz⟩ := StripCompactness.exists_disc_sum_of_simplyConnected
    (X := TopCat.of (Ambient E)) (finalFrameLabels G P)
    (fun _ ↦ NativeTorusWeights.nativePole false) none a ha
  rw [hz, map_sum, map_sum, Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [finalFrameFamilyTotalDegree_disc]
  exact finalFrameFamilyArea_disc G φ P j (z j)

theorem finalFrameFamilyArea_sub_eq_two_pi_mul_degree_sub
    (a b : PolygonClass (TopCat.of (Ambient E)) (finalFrameLabels G P))
    (hab : PolygonClass.boundary (X := TopCat.of (Ambient E)) (finalFrameLabels G P) a =
      PolygonClass.boundary (X := TopCat.of (Ambient E)) (finalFrameLabels G P) b) :
    finalFrameFamilyArea G φ P a - finalFrameFamilyArea G φ P b =
      (2 * Real.pi) *
        ((finalFrameFamilyTotalDegree G φ P a - finalFrameFamilyTotalDegree G φ P b : ℤ) : ℝ) := by
  have hz : PolygonClass.boundary (X := TopCat.of (Ambient E))
      (finalFrameLabels G P) (a-b) = 0 := by rw [map_sub, hab, sub_self]
  simpa only [map_sub] using finalFrameFamilyArea_eq_two_pi_mul_totalDegree G φ P (a-b) hz

end JainFirst.Pairwise.GraphCoefficients.NativeGraphFinalFrameArea
