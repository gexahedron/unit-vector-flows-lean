module

public import JainFirst.Pairwise.NativeCylindricalEndWeightedImage
import all JainFirst.Pairwise.ClockedSquareCoefficientGauge
import all JainFirst.Pairwise.NativeGraphStrips
import all JainFirst.Floer.StripQuotientClass
import all JainFirst.Floer.SignedSquareClassCore

/-! Attach the enlarged coefficient system to the EXISTING graph evaluation.
The two mixed evaluations need not be definitionally identical. The identity
map and the actual equal disc lifts give a derived generator endpoint gauge.
Composing it with the actual final-frame gauge identifies the original graph
weights on the SAME selected datum. No continuation between independent data,
whole-isolated-space finiteness or desired evaluation equality is assumed. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "T" => ChordInterval
variable {V E : Type} [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
variable {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (e : E)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "σ" => sphereProductForm (Dart E)
local notation "hω" => sphereProductForm_isSymplectic (Dart E)

/-- The actual old graph evaluation and enlarged-family evaluation agree on
all disc characters; their mixed normalizations differ only at generators. -/
theorem exists_nativeTraceEndFalse_normalizationGauge (P : StripData (I := Iₛ) (M := Ambient E) σ) (s : Finset E) :
    ∃ gauge : HamiltonianChord P G.vertexConstraint (edgeStage s) → (E → ℤ),
      ∀ {x y : HamiltonianChord P G.vertexConstraint (edgeStage s)} (u : Strip P x y),
        nativeTraceEndPolygonDegrees G φ hR hsmall e
          (nativeTraceEndPairClassMap G hR hsmall e (s,false) u.polygonClass) -
        polygonDegrees G φ (stageClassMap G s u.polygonClass) = gauge x - gauge y := by
  let : SimplyConnectedSpace (Ambient E) := NativeStageArea.compactStageAmbient_simplyConnected (E := E)
  let τ : Bool → T := Bool.rec 0 1
  let L := labels G
  let K := nativeTraceEndLabels G hR hsmall e
  let ρ := stageLabel s
  let υ := nativeTraceEndPairLabels (s,false)
  let f : C(T × Ambient E,Ambient E) := ⟨Prod.snd,continuous_snd⟩
  have hf (b : Bool) (x : Ambient E) (hx : x ∈ L (ρ b)) : f (τ b,x) ∈ K (υ b) := by
    cases b <;> exact hx
  let old : PolygonClass (TopCat.of (Ambient E)) L →ₗ[ℤ] (E → ℤ) := polygonDegrees G φ
  let new : PolygonClass (TopCat.of (Ambient E)) K →ₗ[ℤ] (E → ℤ) :=
    nativeTraceEndPolygonDegrees G φ hR hsmall e
  have hdisc (b : Bool)
      (d : ↥((TopPair.ofSubset (X := TopCat.of (Ambient E)) (L (ρ b))).singularHomology Zₘ 2)) :
      new (PolygonClass.disc (X := TopCat.of (Ambient E)) K (υ b) (TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (B := L (ρ b)) (B' := K (υ b)) (clockedSlice τ f b)
          (clockedSlice_mapsTo τ L ρ K υ f hf b)) Zₘ 2 d)) =
        old (PolygonClass.disc (X := TopCat.of (Ambient E)) L (ρ b) d) := by
    unfold old new
    rw [nativeTraceEndPolygonDegrees_disc, polygonDegrees_disc]
    cases b with
    | false =>
      have he : TopPair.ofSubsetMap (B := L (ρ false)) (B' := K (υ false))
          (clockedSlice τ f false) (clockedSlice_mapsTo τ L ρ K υ f hf false) =
          𝟙 (TopPair.ofSubset (X := TopCat.of (Ambient E)) G.vertexConstraint) := by
        apply TopPair.hom_ext_of_fst
        erw [TopPair.ofSubsetMap_fst, TopPair.Hom.fst_id]
        apply TopCat.ext
        intro x
        change x = x
        rfl
      rw [he]
      change (branes G φ none).evaluate
        (TopPair.singularHomologyMap
          (𝟙 (TopPair.ofSubset (X := TopCat.of (Ambient E)) G.vertexConstraint)) Zₘ 2 d) =
        labelDegrees G φ none d
      rw [TopPair.singularHomologyMap_id, ModuleCat.id_apply]
      exact branes_evaluate G φ none d
    | true =>
      have he : TopPair.ofSubsetMap (B := L (ρ true)) (B' := K (υ true))
          (clockedSlice τ f true) (clockedSlice_mapsTo τ L ρ K υ f hf true) =
          𝟙 (TopPair.ofSubset (X := TopCat.of (Ambient E)) (edgeStage s)) := by
        apply TopPair.hom_ext_of_fst
        erw [TopPair.ofSubsetMap_fst, TopPair.Hom.fst_id]
        apply TopCat.ext
        intro x
        change x = x
        rfl
      rw [he]
      change (branes G φ (some s)).evaluate
        (TopPair.singularHomologyMap
          (𝟙 (TopPair.ofSubset (X := TopCat.of (Ambient E)) (edgeStage s))) Zₘ 2 d) =
        stageDegrees s d
      rw [TopPair.singularHomologyMap_id, ModuleCat.id_apply]
      exact branes_evaluate G φ (some s) d
  let x₀ : Ambient E := Classical.choice inferInstance
  obtain ⟨gauge,hg⟩ := exists_clockedSquare_endpoint_gauge (X := Ambient E) (Y := Ambient E) τ L ρ K υ f hf
    false true rfl rfl x₀ old new hdisc
    (fun x : HamiltonianChord P G.vertexConstraint (edgeStage s) ↦ x.val)
    (fun x ↦ x.property.1) (fun x ↦ x.property.2.1)
  refine ⟨gauge,fun {x y} u ↦ ?_⟩
  have h := hg x y u.map u.atLower u.atUpper
    (ContinuousMap.ext u.atInput) (ContinuousMap.ext u.atOutput)
  change new (PolygonClass.map (X := TopCat.of (Ambient E)) (Y := TopCat.of (Ambient E))
      (stripLabels G.vertexConstraint (edgeStage s)) K (𝟙 (TopCat.of (Ambient E))) υ
      (nativeTraceEndPairLabels_mapsTo G hR hsmall e (s,false)) u.polygonClass) -
    old (PolygonClass.map (X := TopCat.of (Ambient E)) (Y := TopCat.of (Ambient E))
      (stripLabels G.vertexConstraint (edgeStage s)) L (𝟙 (TopCat.of (Ambient E))) ρ
      (stageLabel_mapsTo G s) u.polygonClass) = gauge x - gauge y
  rw [Strip.polygonClass_eq_signedSquareClass]
  erw [signedSquareClass_map, signedSquareClass_map]
  exact h

def nativeTraceEndFalseNormalizationGauge (P : StripData (I := Iₛ) (M := Ambient E) σ) (s : Finset E) :
    HamiltonianChord P G.vertexConstraint (edgeStage s) → (E → ℤ) :=
  (exists_nativeTraceEndFalse_normalizationGauge G φ hR hsmall e (P := P) s).choose

/-- Actual original graph classes on every complete translation orbit. -/
theorem nativeTraceEndFalseModuli_normalization (P : StripData (I := Iₛ) (M := Ambient E) σ) (s : Finset E)
    {x y : HamiltonianChord P G.vertexConstraint (edgeStage s)} (q : StripModuli x y) :
    nativeTraceEndModuliEvaluation G φ hR hsmall e (P := P) (s,false) q -
      polygonDegrees G φ (stageClassMap G s q.polygonClass) =
        nativeTraceEndFalseNormalizationGauge G φ hR hsmall e (P := P) s x -
        nativeTraceEndFalseNormalizationGauge G φ hR hsmall e (P := P) s y := by
  induction q using Quotient.inductionOn with
  | h u =>
    exact (exists_nativeTraceEndFalse_normalizationGauge G φ hR hsmall e (P := P) s).choose_spec u.val

/-- One derived endpoint gauge now compares the ACTUAL existing graph
stage evaluation with the same-datum image evaluation on the whole carrier. -/
theorem nativeTraceEndFalseImageModuli_evaluation (P : StripData (I := Iₛ) (M := Ambient E) σ) (s : Finset E)
    {x y : HamiltonianChord P G.vertexConstraint (edgeStage s)} (q : StripModuli x y) :
    nativeTraceEndImageModuliEvaluation G φ hR hsmall e (P := P) (s,false)
        (chordFinalFrameModuliHomeomorph (I := Iₛ) (P := P) hω q) -
      polygonDegrees G φ (stageClassMap G s q.polygonClass) =
        (nativeTraceEndGlobalGauge G φ hR hsmall e (P := P) (s,false) x +
          nativeTraceEndFalseNormalizationGauge G φ hR hsmall e (P := P) s x) -
        (nativeTraceEndGlobalGauge G φ hR hsmall e (P := P) (s,false) y +
          nativeTraceEndFalseNormalizationGauge G φ hR hsmall e (P := P) s y) := by
  have h₀ := nativeTraceEndGlobalModuli_evaluation G φ hR hsmall e (P := P) (s,false) q
  have h₁ := nativeTraceEndFalseModuli_normalization G φ hR hsmall e (P := P) s q
  calc
    _ = (nativeTraceEndImageModuliEvaluation G φ hR hsmall e (P := P) (s,false)
          (chordFinalFrameModuliHomeomorph (I := Iₛ) (P := P) hω q) -
          nativeTraceEndModuliEvaluation G φ hR hsmall e (P := P) (s,false) q) +
        (nativeTraceEndModuliEvaluation G φ hR hsmall e (P := P) (s,false) q -
          polygonDegrees G φ (stageClassMap G s q.polygonClass)) := by abel
    _ = _ := by rw [h₀,h₁]; abel

end JainFirst.Pairwise.GraphCoefficients
