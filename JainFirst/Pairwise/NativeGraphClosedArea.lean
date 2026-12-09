module

public import JainFirst.Pairwise.NativeGraphVertexActualArea
public import JainFirst.Pairwise.NativeStageClosedArea
public import JainFirst.Pairwise.MixedStageMaslovSections
import all JainFirst.NativeInterface.V2.Application

/-!
# Physical area on the actual vertex and all compact graph stages

The labels and the integer background branes are the already existing native
graph family. Its lower label is the genuine full graph vertex constraint, and
each upper label is the actual compact stage specified by that label. Each
literal support carries the smooth atlas inherited from its actual native
parametrization. The original product sphere form defines the common area.

The physical single-label integration theorems, followed by the actual disc
decomposition of a closed labelled class, derive area as `2π` times the sum of
the already chosen graph degrees. There is no area-normalization premise and no
degree chosen from area. The label `none` is always present, including when the
edge type is empty; no nonemptiness of the graph is required.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Classical Set TauCeti
open scoped BigOperators ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace JainFirst.Pairwise.GraphCoefficients.NativeGraphArea

open Floer NativeInterface.V2
open NativeVertexSupport NativeVertexArea NativeStageSupport NativeStageArea
open JainFirst.Unconditional.Extraction.EnergyArea

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iₛ" => sphereProductModel (Dart E)

omit [DecidableEq E] in
private theorem graphBranes_vertex_record_private :
    NativeInterface.V2.graphBranes G φ Floer.V2.Label.vertex =
      ({ modelSpace := V → Fin 3 → ℝ
         chartSpace := ModelPi (fun _ : V ↦ Fin 3 → ℝ)
         model := ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
         carrier := V → TrineLevel
         embedding := Floer.V4.vertexBraneParam G φ } : BraneData Iₛ (Ambient E)) := rfl

omit [DecidableEq E] in
/-- Read the original vertex brane as its exact existing full record, including
all dependent normed and chart-topology instance fields. -/
theorem graphBranes_vertex_record :
    NativeInterface.V2.graphBranes G φ Floer.V2.Label.vertex =
      ({ modelSpace := V → Fin 3 → ℝ
         chartSpace := ModelPi (fun _ : V ↦ Fin 3 → ℝ)
         model := ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
         carrier := V → TrineLevel
         embedding := Floer.V4.vertexBraneParam G φ } : BraneData Iₛ (Ambient E)) := by
  exact graphBranes_vertex_record_private G φ

/-- The native model of the actual brane at this original graph label. -/
abbrev graphLabelModel (j : Option (Finset E)) :=
  (mixedStageLabelBrane G φ j).model

/-- The literal support receives exactly its existing native vertex or native
compact-stage support atlas. -/
@[instance_reducible] def graphLabelSupportCharts (j : Option (Finset E)) :
    ChartedSpace (mixedStageLabelBrane G φ j).chartSpace (labels G j) := by
  cases j with
  | none =>
      dsimp +instances only [labels, mixedStageLabelBrane]
      rw [graphBranes_vertex_record G φ]
      exact nativeVertexSupportCharts G φ
  | some s => exact nativeStageSupportCharts s

theorem graphLabelSupport_isManifold (j : Option (Finset E)) :
    letI := graphLabelSupportCharts G φ j
    IsManifold (graphLabelModel G φ j) ∞ (labels G j) := by
  cases j with
  | none =>
      dsimp +instances only [labels, graphLabelModel, graphLabelSupportCharts, mixedStageLabelBrane]
      exact nativeVertexSupport_isManifold G φ
  | some s => exact nativeStageSupport_isManifold s

include φ in
theorem graphLabelSupport_sigmaCompactSpace (j : Option (Finset E)) :
    SigmaCompactSpace (labels G j) := by
  cases j with
  | none => exact nativeVertexSupport_sigmaCompactSpace G φ
  | some s => exact nativeStageSupport_sigmaCompactSpace s

/-- The actual literal support inclusion is smooth in that label's inherited atlas. -/
theorem graphLabel_support_inclusion_smooth (j : Option (Finset E)) :
    letI := graphLabelSupportCharts G φ j
    ContMDiff (graphLabelModel G φ j) Iₛ ∞ (Subtype.val : labels G j → Ambient E) := by
  cases j with
  | none =>
      dsimp +instances only [labels, graphLabelModel, graphLabelSupportCharts, mixedStageLabelBrane]
      exact vertex_support_inclusion_smooth G φ
  | some s => exact support_inclusion_smooth s

/-- The same original physical product form vanishes on every actual label. -/
theorem graphLabel_support_form_zero (j : Option (Finset E)) :
    letI := graphLabelSupportCharts G φ j
    mpullback (graphLabelModel G φ j) Iₛ (Subtype.val : labels G j → Ambient E)
      (sphereProductForm (Dart E)).val = 0 := by
  cases j with
  | none =>
      dsimp +instances only [labels, graphLabelModel, graphLabelSupportCharts, mixedStageLabelBrane]
      exact vertex_support_form_zero G φ
  | some s => exact support_form_zero s

/-- Physical integration of the original product form on the exact existing
native labelled graph family. Models and atlases may differ with the label. -/
def graphFamilyArea :
    PolygonClass (TopCat.of (Ambient E)) (labels G) →ₗ[ℤ] ℝ := by
  letI (j : Option (Finset E)) :
      ChartedSpace (mixedStageLabelBrane G φ j).chartSpace (labels G j) :=
    graphLabelSupportCharts G φ j
  letI (j : Option (Finset E)) : IsManifold (graphLabelModel G φ j) ∞ (labels G j) :=
    graphLabelSupport_isManifold G φ j
  letI (j : Option (Finset E)) : SigmaCompactSpace (labels G j) :=
    graphLabelSupport_sigmaCompactSpace G φ j
  exact areaEvaluationFamily (labels G) (graphLabelModel G φ)
    (sphereProductForm (Dart E))
    ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic (Dart E)).isClosed)
    (graphLabel_support_inclusion_smooth G φ) (graphLabel_support_form_zero G φ)

/-- Sum of the coordinates of the original integral graph character. Its
background, relative branes and degree vector are unchanged. -/
def graphFamilyTotalDegree :
    PolygonClass (TopCat.of (Ambient E)) (labels G) →ₗ[ℤ] ℤ :=
  (∑ e : E, (LinearMap.proj e : (E → ℤ) →ₗ[ℤ] ℤ)).comp (polygonDegrees G φ)

omit [Fintype V] [DecidableEq E] in
theorem graphFamilyTotalDegree_disc (j : Option (Finset E))
    (B : ↥((labelPair G j).singularHomology Zₘ 2)) :
    graphFamilyTotalDegree G φ
      (PolygonClass.disc (X := TopCat.of (Ambient E)) (labels G) j B) =
        ∑ e : E, labelDegrees G φ j B e := by
  change (∑ e : E, (LinearMap.proj e : (E → ℤ) →ₗ[ℤ] ℤ))
    (polygonDegrees G φ _) = _
  rw [polygonDegrees_disc, LinearMap.sum_apply]
  rfl

/-- Every label's area restriction is derived from integration on that exact
support: the full vertex theorem at `none`, and the actual compact-stage
integration theorem at `some s`. -/
theorem graphFamilyArea_disc (j : Option (Finset E))
    (B : ↥((labelPair G j).singularHomology Zₘ 2)) :
    graphFamilyArea G φ
        (PolygonClass.disc (X := TopCat.of (Ambient E)) (labels G) j B) =
      (2 * Real.pi) * ((∑ e : E, labelDegrees G φ j B e : ℤ) : ℝ) := by
  let (j : Option (Finset E)) :
      ChartedSpace (mixedStageLabelBrane G φ j).chartSpace (labels G j) :=
    graphLabelSupportCharts G φ j
  let (j : Option (Finset E)) : IsManifold (graphLabelModel G φ j) ∞ (labels G j) :=
    graphLabelSupport_isManifold G φ j
  let (j : Option (Finset E)) : SigmaCompactSpace (labels G j) :=
    graphLabelSupport_sigmaCompactSpace G φ j
  rw [graphFamilyArea, areaEvaluationFamily_disc]
  cases j with
  | none =>
      dsimp only [labelPair, labels] at B
      dsimp +instances only [labels, graphLabelModel, graphLabelSupportCharts, mixedStageLabelBrane,
        labelDegrees]
      change nativeVertexSupportArea G φ B =
        (2 * Real.pi) * ((∑ e : E, vertexDegrees G φ B e : ℤ) : ℝ)
      exact nativeVertexSupportArea_eq_two_pi_mul_sum_vertexDegrees G φ B
  | some s =>
      change nativeStageSupportArea s B =
        (2 * Real.pi) * ((∑ e : E, stageDegrees s B e : ℤ) : ℝ)
      exact nativeStageSupportArea_eq_two_pi_mul_sum_stageDegrees s B

/-- A zero-complete-boundary class in the original full graph family has
physical area `2π` times its existing total integral graph degree. The only
class hypothesis is its actual complete boundary equation. -/
theorem graphFamilyArea_eq_two_pi_mul_totalDegree
    (a : PolygonClass (TopCat.of (Ambient E)) (labels G))
    (ha : PolygonClass.boundary (X := TopCat.of (Ambient E)) (labels G) a = 0) :
    graphFamilyArea G φ a =
      (2 * Real.pi) * (graphFamilyTotalDegree G φ a : ℝ) := by
  let := compactStageAmbient_simplyConnected (E := E)
  obtain ⟨z, hz⟩ := StripCompactness.exists_disc_sum_of_simplyConnected
    (X := TopCat.of (Ambient E)) (labels G)
    (fun _ ↦ NativeTorusWeights.nativePole false) none a ha
  rw [hz, map_sum, map_sum, Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [graphFamilyTotalDegree_disc]
  exact graphFamilyArea_disc G φ j (z j)

/-- Equal complete boundary data give the exact physical area difference on
the same original vertex-and-stage family, retaining all original labels. -/
theorem graphFamilyArea_sub_eq_two_pi_mul_degree_sub
    (a b : PolygonClass (TopCat.of (Ambient E)) (labels G))
    (hab : PolygonClass.boundary (X := TopCat.of (Ambient E)) (labels G) a =
      PolygonClass.boundary (X := TopCat.of (Ambient E)) (labels G) b) :
    graphFamilyArea G φ a - graphFamilyArea G φ b =
      (2 * Real.pi) *
        ((graphFamilyTotalDegree G φ a - graphFamilyTotalDegree G φ b : ℤ) : ℝ) := by
  have hz : PolygonClass.boundary (X := TopCat.of (Ambient E)) (labels G) (a-b) = 0 := by
    rw [map_sub, hab, sub_self]
  simpa only [map_sub] using graphFamilyArea_eq_two_pi_mul_totalDegree G φ (a-b) hz

end JainFirst.Pairwise.GraphCoefficients.NativeGraphArea
