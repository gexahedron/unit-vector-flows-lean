module

public import JainFirst.Pairwise.NativeGraphFinalFrameArea
public import JainFirst.Pairwise.MixedStageFinalFrameEndCharts
public import JainFirst.Pairwise.StripFamilyAreaClass
public import JainFirst.Pairwise.ClosedCharacterRelabel
public import JainFirst.Pairwise.MixedStageDiscClassDifference
public import JainFirst.StripCompactnessStripClassesCore
import all JainFirst.Pairwise.StripNativeLabelledClass
import all JainFirst.Floer.StripClassCore
import all JainFirst.Pairwise.HamiltonianImageStripData
import all JainFirst.Pairwise.HamiltonianImageStripWeights
import all JainFirst.NativeInterface.V2.Application
import Mathlib.Tactic.FinCases

/-!
# Physical energy and the original graph character for the same selected datum

The supplied original datum P is retained. Its actual final frame has zero
Hamiltonian, the actual pulled complex family, the genuine time-one image of
the full vertex, and the unchanged selected compact stage. Its cap charts are
derived from P's already established native nondegeneracy. Actual per-label
integration, true cap representatives, exact energy preservation and the
original image-brane endpoint gauge yield the energy difference formula.

The final theorem extends the same already selected P and its own all-stage
certificate. There is no independent height selection and no assertion about
arbitrary degenerate unperturbed zero-H graph intersections. The degree is
always the original graph background/brane character, not selected from area.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Classical Function Manifold Set TauCeti
open scoped BigOperators ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace JainFirst.Pairwise.GraphCoefficients.SelectedEnergyDegree

open Floer Floer.V4 NativeInterface.V2 NativeVertexSupport NativeStageSupport NativeStageArea
open NativeFinalFrameVertexArea NativeGraphFinalFrameArea
open JainFirst.Unconditional.Extraction.EnergyArea

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (P : StripData (sphereProductForm (Dart E))) (s : Finset E)

local notation "Iₛ" => sphereProductModel (Dart E)
local notation "σ" => sphereProductForm (Dart E)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "Mₛ" => Ambient E
local notation "Xₛ" => TopCat.of (Ambient E)
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))

/-- The two original native boundary names in their square order. -/
def selectedNativeIndex (j : Fin 2) : Option (Finset E) :=
  mixedStagePairLabels s (finTwoEquiv j)

def selectedNativeLabels : Fin 2 → Set Mₛ :=
  nativeTwoLabels (chordFinalLower P G.vertexConstraint) (edgeStage s)

abbrev selectedNativeModel (j : Fin 2) :=
  finalFrameLabelModel G φ (selectedNativeIndex s j)

/-- Exactly the true moved-vertex atlas and the actual unchanged stage atlas. -/
@[instance_reducible] def selectedNativeCharts (j : Fin 2) :
    ChartedSpace (mixedStageLabelBrane G φ (selectedNativeIndex s j)).chartSpace
      (selectedNativeLabels G P s j) := by
  refine Fin.cases ?_
    (fun i : Fin 1 => Fin.cases ?_ (fun k : Fin 0 => Fin.elim0 k) i) j
  · change ChartedSpace (mixedStageLabelBrane G φ none).chartSpace
      (finalFrameLabels G P none)
    exact finalFrameLabelSupportCharts G φ P none
  · change ChartedSpace (mixedStageLabelBrane G φ (some s)).chartSpace
      (finalFrameLabels G P (some s))
    exact finalFrameLabelSupportCharts G φ P (some s)

theorem selectedNative_isManifold (j : Fin 2) :
    letI := selectedNativeCharts G φ P s j
    IsManifold (selectedNativeModel G φ s j) ∞ (selectedNativeLabels G P s j) := by
  fin_cases j
  · change letI := finalFrameLabelSupportCharts G φ P none
      IsManifold (finalFrameLabelModel G φ none) ∞ (finalFrameLabels G P none)
    exact finalFrameLabelSupport_isManifold G φ P none
  · change letI := finalFrameLabelSupportCharts G φ P (some s)
      IsManifold (finalFrameLabelModel G φ (some s)) ∞ (finalFrameLabels G P (some s))
    exact finalFrameLabelSupport_isManifold G φ P (some s)

include φ in
theorem selectedNative_sigmaCompactSpace (j : Fin 2) :
    SigmaCompactSpace (selectedNativeLabels G P s j) := by
  fin_cases j
  · exact finalVertexSupport_sigmaCompactSpace G φ P
  · exact nativeStageSupport_sigmaCompactSpace s

theorem selectedNative_isSmoothEmbedding (j : Fin 2) :
    letI := selectedNativeCharts G φ P s j
    Manifold.IsSmoothEmbedding (selectedNativeModel G φ s j) Iₛ ∞
      (Subtype.val : selectedNativeLabels G P s j → Mₛ) := by
  fin_cases j
  · change letI := finalFrameLabelSupportCharts G φ P none
      Manifold.IsSmoothEmbedding (finalFrameLabelModel G φ none) Iₛ ∞
        (Subtype.val : finalFrameLabels G P none → Mₛ)
    exact finalFrameLabel_support_isSmoothEmbedding G φ P none
  · change letI := finalFrameLabelSupportCharts G φ P (some s)
      Manifold.IsSmoothEmbedding (finalFrameLabelModel G φ (some s)) Iₛ ∞
        (Subtype.val : finalFrameLabels G P (some s) → Mₛ)
    exact finalFrameLabel_support_isSmoothEmbedding G φ P (some s)

theorem selectedNative_form_zero (j : Fin 2) :
    letI := selectedNativeCharts G φ P s j
    mpullback (selectedNativeModel G φ s j) Iₛ
      (Subtype.val : selectedNativeLabels G P s j → Mₛ) (σ).val = 0 := by
  fin_cases j
  · change letI := finalFrameLabelSupportCharts G φ P none
      mpullback (finalFrameLabelModel G φ none) Iₛ
        (Subtype.val : finalFrameLabels G P none → Mₛ) (σ).val = 0
    exact finalFrameLabel_support_form_zero G φ P none
  · change letI := finalFrameLabelSupportCharts G φ P (some s)
      mpullback (finalFrameLabelModel G φ (some s)) Iₛ
        (Subtype.val : finalFrameLabels G P (some s) → Mₛ) (σ).val = 0
    exact finalFrameLabel_support_form_zero G φ P (some s)

/-- Actual inverse-time-one image brane below and the same original upper
brane, merely indexed in the order of the native square. -/
def selectedNativeBranes (j : Fin 2) :
    BackgroundBrane (TopPair.ofSubset (X := Xₛ) (selectedNativeLabels G P s j))
      (ModuleCat.of ℤ (E → ℤ)) (background (E := E)) :=
  chordFinalFrameBranes P hσ (branes G φ none) (branes G φ (some s)) (finTwoEquiv j)

def selectedNativeDegrees : PolygonClass Xₛ (selectedNativeLabels G P s) →ₗ[ℤ] (E → ℤ) :=
  PolygonClass.evaluate (X := Xₛ)
      (M := ModuleCat.of ℤ (E → ℤ)) (χ := background (E := E)) (selectedNativeLabels G P s) (selectedNativeBranes G φ P s)

def selectedNativeTotalDegree : PolygonClass Xₛ (selectedNativeLabels G P s) →ₗ[ℤ] ℤ :=
  (∑ e : E, (LinearMap.proj e : (E → ℤ) →ₗ[ℤ] ℤ)).comp (selectedNativeDegrees G φ P s)

def selectedNativeArea : PolygonClass Xₛ (selectedNativeLabels G P s) →ₗ[ℤ] ℝ := by
  letI (j : Fin 2) :
      ChartedSpace (mixedStageLabelBrane G φ (selectedNativeIndex s j)).chartSpace
        (selectedNativeLabels G P s j) := selectedNativeCharts G φ P s j
  letI (j : Fin 2) : IsManifold (selectedNativeModel G φ s j) ∞
      (selectedNativeLabels G P s j) := selectedNative_isManifold G φ P s j
  letI (j : Fin 2) : SigmaCompactSpace (selectedNativeLabels G P s j) :=
    selectedNative_sigmaCompactSpace G φ P s j
  exact areaEvaluationFamily (selectedNativeLabels G P s) (selectedNativeModel G φ s) σ
    ((SmoothForm.isClosed_def _).mp (hσ).isClosed)
    (fun j ↦ (selectedNative_isSmoothEmbedding G φ P s j).contMDiff)
    (selectedNative_form_zero G φ P s)

theorem selectedNativeArea_disc (j : Fin 2)
    (B : ↥((TopPair.ofSubset (X := Xₛ) (selectedNativeLabels G P s j)).singularHomology Zₘ 2)) :
    selectedNativeArea G φ P s (PolygonClass.disc (X := Xₛ) (selectedNativeLabels G P s) j B) =
      (2 * Real.pi) * ((∑ e : E, (selectedNativeBranes G φ P s j).evaluate B e : ℤ) : ℝ) := by
  let (j : Fin 2) :
      ChartedSpace (mixedStageLabelBrane G φ (selectedNativeIndex s j)).chartSpace
        (selectedNativeLabels G P s j) := selectedNativeCharts G φ P s j
  let (j : Fin 2) : IsManifold (selectedNativeModel G φ s j) ∞
      (selectedNativeLabels G P s j) := selectedNative_isManifold G φ P s j
  let (j : Fin 2) : SigmaCompactSpace (selectedNativeLabels G P s j) :=
    selectedNative_sigmaCompactSpace G φ P s j
  let (k : Option (Finset E)) :
      ChartedSpace (mixedStageLabelBrane G φ k).chartSpace (finalFrameLabels G P k) :=
    finalFrameLabelSupportCharts G φ P k
  let (k : Option (Finset E)) : IsManifold (finalFrameLabelModel G φ k) ∞
      (finalFrameLabels G P k) := finalFrameLabelSupport_isManifold G φ P k
  let (k : Option (Finset E)) : SigmaCompactSpace (finalFrameLabels G P k) :=
    finalFrameLabelSupport_sigmaCompactSpace G φ P k
  rw [selectedNativeArea, areaEvaluationFamily_disc]
  fin_cases j
  · change ↥((finalFrameLabelPair G P none).singularHomology Zₘ 2) at B
    have h := finalFrameFamilyArea_disc G φ P none B
    rw [finalFrameFamilyArea, areaEvaluationFamily_disc] at h
    exact h
  · change ↥((finalFrameLabelPair G P (some s)).singularHomology Zₘ 2) at B
    have h := finalFrameFamilyArea_disc G φ P (some s) B
    rw [finalFrameFamilyArea, areaEvaluationFamily_disc] at h
    exact h

theorem selectedNativeArea_closed
    (a : PolygonClass Xₛ (selectedNativeLabels G P s))
    (ha : PolygonClass.boundary (X := Xₛ) (selectedNativeLabels G P s) a = 0) :
    selectedNativeArea G φ P s a =
      (2 * Real.pi) * ((∑ e : E, selectedNativeDegrees G φ P s a e : ℤ) : ℝ) := by
  let := compactStageAmbient_simplyConnected (E := E)
  obtain ⟨z, hz⟩ := StripCompactness.exists_disc_sum_of_simplyConnected
    (X := Xₛ) (selectedNativeLabels G P s) (fun _ ↦ NativeTorusWeights.nativePole false) 0 a ha
  have htotal (j : Fin 2) : selectedNativeTotalDegree G φ P s
      (PolygonClass.disc (X := Xₛ) (selectedNativeLabels G P s) j (z j)) =
        ∑ e : E, (selectedNativeBranes G φ P s j).evaluate (z j) e := by
    change (∑ e : E, (LinearMap.proj e : (E → ℤ) →ₗ[ℤ] ℤ))
      (selectedNativeDegrees G φ P s _) = _
    rw [selectedNativeDegrees, PolygonClass.evaluate_disc, LinearMap.sum_apply]
    rfl
  have harea : selectedNativeArea G φ P s a =
      (2 * Real.pi) * (selectedNativeTotalDegree G φ P s a : ℝ) := by
    rw [hz, map_sum, map_sum, Int.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [htotal]
    exact selectedNativeArea_disc G φ P s j (z j)
  have hsum : selectedNativeTotalDegree G φ P s a =
      ∑ e : E, selectedNativeDegrees G φ P s a e := by
    change (∑ e : E, (LinearMap.proj e : (E → ℤ) →ₗ[ℤ] ℤ))
      (selectedNativeDegrees G φ P s a) = _
    rw [LinearMap.sum_apply]
    rfl
  rw [hsum] at harea
  exact harea

omit [DecidableEq E] in
private theorem nativeUnrelabel_difference_closed
    {L₀ L₁ : Set Mₛ} {D : StripData σ}
    {input output : HamiltonianChord D L₀ L₁} (u v : Strip D input output) :
    PolygonClass.boundary (X := Xₛ) (nativeTwoLabels L₀ L₁)
      (nativeClassUnrelabel (M := Mₛ) L₀ L₁ (u.polygonClass - v.polygonClass)) = 0 := by
  rw [map_sub, Strip.polygonClass_eq_signedSquareClass (I := Iₛ) (D := D) u,
    Strip.polygonClass_eq_signedSquareClass (I := Iₛ) (D := D) v]
  unfold nativeClassUnrelabel
  rw [signedSquareClass_map (Y := Mₛ) (W := Mₛ) (O := Bool) (A := Fin 2),
    signedSquareClass_map (Y := Mₛ) (W := Mₛ) (O := Bool) (A := Fin 2)]
  change PolygonClass.boundary (X := Xₛ) (nativeTwoLabels L₀ L₁)
    (signedSquareClass (nativeTwoLabels L₀ L₁) 0 1 u.map u.atLower u.atUpper -
      signedSquareClass (nativeTwoLabels L₀ L₁) 0 1 v.map v.atLower v.atUpper) = 0
  exact (closedSignedSquareDifference (X := Xₛ) (nativeTwoLabels L₀ L₁) 0 1
    u.map v.map u.atLower u.atUpper v.atLower v.atUpper
    (fun t ↦ (u.atOutput t).trans (v.atOutput t).symm)
    (fun t ↦ (u.atInput t).trans (v.atInput t).symm)).property

variable {P s}

/-- Exact physical energy difference for the SAME original datum and its
already established stage nondegeneracy; no degree or area certificate is an input. -/
theorem mixedStage_energy_sub_eq_two_pi_mul_original_character
    (hnd : NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel s)
      P (hσ).isNondegenerate (vertexBraneParam G φ) (nativeStageParam s) (chordFlow P 0))
    {input output : mixedStageChord G P s} (u v : Strip P input output) :
    u.energy - v.energy = (2 * Real.pi) *
      ((∑ e : E, PolygonClass.evaluate (X := Xₛ)
      (M := ModuleCat.of ℤ (E → ℤ)) (χ := background (E := E)) (stripLabels G.vertexConstraint (edgeStage s))
        (stripBoundaryBranes (branes G φ none) (branes G φ (some s)))
        (u.polygonClass - v.polygonClass) e : ℤ) : ℝ) := by
  let L₀ := chordFinalLower P G.vertexConstraint
  let L₁ := edgeStage s
  let u' := chordFinalFrameStrip hσ u
  let v' := chordFinalFrameStrip hσ v
  let a := nativeClassUnrelabel L₀ L₁ (u'.polygonClass - v'.polygonClass)
  let (j : Fin 2) :
      ChartedSpace (mixedStageLabelBrane G φ (selectedNativeIndex s j)).chartSpace
        (selectedNativeLabels G P s j) := selectedNativeCharts G φ P s j
  let (j : Fin 2) : IsManifold (selectedNativeModel G φ s j) ∞
      (selectedNativeLabels G P s j) := selectedNative_isManifold G φ P s j
  let (j : Fin 2) : SigmaCompactSpace (selectedNativeLabels G P s j) :=
    selectedNative_sigmaCompactSpace G φ P s j
  let := compactStageAmbient_simplyConnected (E := E)
  have ha : PolygonClass.boundary (X := Xₛ) (selectedNativeLabels G P s) a = 0 :=
    nativeUnrelabel_difference_closed u' v'
  obtain ⟨ψm, Qm, hxm, hzm, _, _, _, hm₀, hm₁, hfm, _⟩ :=
    mixedStageFinalFrame_endCharts_of_nondegenerate G φ hnd output
  obtain ⟨ψp, Qp, hxp, hzp, _, _, _, hp₀, hp₁, hfp, _⟩ :=
    mixedStageFinalFrame_endCharts_of_nondegenerate G φ hnd input
  have hcap (w : Strip P input output) :
      selectedNativeArea G φ P s
          (nativeClassUnrelabel L₀ L₁ (chordFinalFrameStrip hσ w).polygonClass) =
        (chordFinalFrameStrip hσ w).energy -
          ((chordFinalFrameChord P hσ input).hamiltonianIntegral -
            (chordFinalFrameChord P hσ output).hamiltonianIntegral) := by
    let (j : Fin 2) :
        ChartedSpace (mixedStageLabelBrane G φ (selectedNativeIndex s j)).chartSpace
          (nativeTwoLabels L₀ L₁ j) := selectedNativeCharts G φ P s j
    let (j : Fin 2) : IsManifold (selectedNativeModel G φ s j) ∞
        (nativeTwoLabels L₀ L₁ j) := selectedNative_isManifold G φ P s j
    let (j : Fin 2) : SigmaCompactSpace (nativeTwoLabels L₀ L₁ j) :=
      selectedNative_sigmaCompactSpace G φ P s j
    exact (chordFinalFrameStrip hσ w).areaEvaluationFamily_nativeClass_eq_energy_sub_hamiltonian
      (I := Iₛ) (M := Mₛ)
      (F := fun j : Fin 2 => (mixedStageLabelBrane G φ (selectedNativeIndex s j)).modelSpace)
      (H' := fun j : Fin 2 => (mixedStageLabelBrane G φ (selectedNativeIndex s j)).chartSpace)
      (I' := selectedNativeModel G φ s)
      (hσ).isNondegenerate ((SmoothForm.isClosed_def _).mp (hσ).isClosed)
      (selectedNative_isSmoothEmbedding G φ P s) (selectedNative_form_zero G φ P s)
      ψm ψp hxm hxp hzm hzp (chordFinalFrameChord_apply P hσ output)
      (chordFinalFrameChord_apply P hσ input) hm₀ hm₁ hp₀ hp₁ hfm hfp
  have henergy : selectedNativeArea G φ P s a = u.energy - v.energy := by
    dsimp only [a]
    rw [map_sub, map_sub, hcap u, hcap v, chordFinalFrameStrip_energy, chordFinalFrameStrip_energy]
    ring
  have hchar := evaluate_restriction_closed (ι := Fin 2) (κ := Bool) (X := Xₛ)
    (M := ModuleCat.of ℤ (E → ℤ)) (χ := background (E := E)) (stripLabels L₀ L₁)
    (chordFinalFrameBranes P hσ (branes G φ none) (branes G φ (some s))) finTwoEquiv
    (fun _ ↦ NativeTorusWeights.nativePole false) 0 a ha
  have hback : characterRestrictionClassMap (ι := Fin 2) (κ := Bool) (X := Xₛ)
      (stripLabels L₀ L₁) finTwoEquiv a =
      u'.polygonClass - v'.polygonClass := by
    dsimp only [a]
    rw [map_sub, map_sub, u'.nativeClassUnrelabel_back_polygonClass,
      v'.nativeClassUnrelabel_back_polygonClass]
  rw [hback] at hchar
  change _ = selectedNativeDegrees G φ P s a at hchar
  have hgauge := chordFinalFrameStrip_sameEnds_degree_difference P hσ
    (branes G φ none) (branes G φ (some s)) u v
  calc
    u.energy - v.energy = selectedNativeArea G φ P s a := henergy.symm
    _ = (2 * Real.pi) * ((∑ e : E, selectedNativeDegrees G φ P s a e : ℤ) : ℝ) :=
      selectedNativeArea_closed G φ P s a ha
    _ = _ := by
      exact congrArg (fun z : E → ℤ => (2 * Real.pi) * ((∑ e : E, z e : ℤ) : ℝ))
        (hchar.symm.trans hgauge)

omit [Fintype V] [DecidableEq E] in
/-- Closed original two-side classes use exactly the existing full graph
character after the canonical identity-ambient pair class map. -/
theorem original_character_eq_graph_of_closed
    (a : PolygonClass Xₛ (stripLabels G.vertexConstraint (edgeStage s)))
    (ha : PolygonClass.boundary (X := Xₛ) (stripLabels G.vertexConstraint (edgeStage s)) a = 0) :
    PolygonClass.evaluate (X := Xₛ)
      (M := ModuleCat.of ℤ (E → ℤ)) (χ := background (E := E)) (stripLabels G.vertexConstraint (edgeStage s))
      (stripBoundaryBranes (branes G φ none) (branes G φ (some s))) a =
        polygonDegrees G φ (mixedStagePairClassMap G s a) := by
  let := compactStageAmbient_simplyConnected (E := E)
  obtain ⟨z, hz⟩ := StripCompactness.exists_disc_sum_of_simplyConnected
    (X := Xₛ) (stripLabels G.vertexConstraint (edgeStage s))
    (fun _ ↦ NativeTorusWeights.nativePole false) false a ha
  rw [hz, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro b _
  cases b
  · have hleft := PolygonClass.evaluate_disc (X := Xₛ)
      (M := ModuleCat.of ℤ (E → ℤ)) (χ := background (E := E))
      (stripLabels G.vertexConstraint (edgeStage s))
      (stripBoundaryBranes (branes G φ none) (branes G φ (some s))) false (z false)
    have hright := polygonDegrees_disc G φ none (z false)
    have hmap := congrArg (fun c => polygonDegrees G φ c)
      (mixedStagePairClassMap_disc_lower G s (z false))
    exact hleft.trans ((branes_evaluate G φ none (z false)).trans
      (hright.symm.trans hmap.symm))
  · have hleft := PolygonClass.evaluate_disc (X := Xₛ)
      (M := ModuleCat.of ℤ (E → ℤ)) (χ := background (E := E))
      (stripLabels G.vertexConstraint (edgeStage s))
      (stripBoundaryBranes (branes G φ none) (branes G φ (some s))) true (z true)
    have hright := polygonDegrees_disc G φ (some s) (z true)
    have hmap := congrArg (fun c => polygonDegrees G φ c)
      (mixedStagePairClassMap_disc_upper G s (z true))
    exact hleft.trans ((branes_evaluate G φ (some s) (z true)).trans
      (hright.symm.trans hmap.symm))

/-- Physical energy is controlled by the SAME original global graph degree
on the exact same original native class difference, with full ordered ends. -/
theorem mixedStage_energy_sub_eq_two_pi_mul_graphDegree
    (hnd : NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel s)
      P (hσ).isNondegenerate (vertexBraneParam G φ) (nativeStageParam s) (chordFlow P 0))
    {input output : mixedStageChord G P s} (u v : Strip P input output) :
    u.energy - v.energy = (2 * Real.pi) *
      ((∑ e : E, polygonDegrees G φ
        (mixedStagePairClassMap G s (u.polygonClass - v.polygonClass)) e : ℤ) : ℝ) := by
  have ha : PolygonClass.boundary (X := Xₛ) (stripLabels G.vertexConstraint (edgeStage s))
      (u.polygonClass - v.polygonClass) = 0 := by
    rw [map_sub, u.boundary_polygonClass_eq v, sub_self]
  have h := mixedStage_energy_sub_eq_two_pi_mul_original_character G φ hnd u v
  rw [original_character_eq_graph_of_closed G φ (s := s) _ ha] at h
  exact h

/-- Extend the SAME already fixed datum and its actual all-stage certificate.
No selector is called here, so joint compact-stage/outgoing selections remain intact. -/
theorem mixedStage_fixedDatum_energyDegree_allStages
    (hnd : ∀ s : Finset E, NondegeneratePair
      (I₀ := Iᵥ) (I₁ := nativeStageModel s) P (hσ).isNondegenerate
      (vertexBraneParam G φ) (nativeStageParam s) (chordFlow P 0)) :
    ∀ (s : Finset E) {input output : mixedStageChord G P s} (u v : Strip P input output),
      u.energy - v.energy = (2 * Real.pi) *
        ((∑ e : E, polygonDegrees G φ
          (mixedStagePairClassMap G s (u.polygonClass - v.polygonClass)) e : ℤ) : ℝ) := by
  intro s input output u v
  exact mixedStage_energy_sub_eq_two_pi_mul_graphDegree G φ (hnd s) u v

end JainFirst.Pairwise.GraphCoefficients.SelectedEnergyDegree
