module

public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Interfaces
public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.FlowBound
public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.Coordinates
public import JainFirst.Pairwise.HamiltonianImageStripCarriers
import all JainFirst.NativeInterface.V2.Application
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Package T: the end frame transport (agent `dtt`, closing theorem)

Frozen statement `EndFrameTransport` (`Diagonal/Interfaces.lean:268`), proved with no further hypothesis
(`endFrameTransport`). Route (survey `research/agents/cyl_end_data/diagonal/survey/PLAN.md`, §3 step 9):

1. **Original frame → final frame** on `Dart E → S²`: the generic lemma
   `actualStripStateRegular_finalFrame_of_original_moved` (`ImageEnd/Transport/Generic.lean:378`) applied to the end
   strip `w` and its final-frame strip `chordFinalFrameStrip w` (`HamiltonianImageStripCarriers.lean:42`), with the
   vertex brane and the end stage brane; the norm bound is `chordFrameNormBound_of_sphereProduct` (compactness; the
   frozen statement takes an arbitrary datum `P`, so no height Hamiltonian is available).
2. **Selected-edge coordinate change**: `actualStripStateRegular_of_modelChange` (`Transport/ModelChange.lean`) along
   the constant family `coordinates edge`, tangent equivalences and model isometry the coordinate extraction, map
   transform `coordinatesMap edge`, residual identity `compactData_stripResidual` (the final frame is zero-H); the
   final-frame branes are identified with the compact ones: `embeddingBrane k₀` is the coordinate image of the moved
   vertex brane (`hk₀`), `embeddingBrane (compactEndEmbedding … i)` the coordinate image of the end stage brane
   (`compactEndEmbedding_coe`).
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
  JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

local notation "Square" => ChordInterval × ChordInterval
local notation "S" => 𝓘(ℝ, ℝ × ℝ)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

local notation "Full" => (Dart E → UnitSphere)
local notation "Iπ" => sphereProductModel (Dart E)
local notation "IV" => nativeVertexModel V
local notation "IK" => compactModel edge
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Fcompact" => ((EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
    (RemainingDart edge → EuclideanSpace ℝ (Fin 2)))
local notation "hσF" => sphereProductForm_isSymplectic (Dart E)
local notation "B₀" => graphBranes G φ JainFirst.Floer.V2.Label.vertex
local notation "Bend" i:max => nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i

/-! ## The four branes, read through their parametrizations -/

/-- Tangents of the vertex brane moved by a map `g`. -/
theorem movedVertexBrane_tangentAt_iff (g : Full → Full) (z : Full) (v : TangentSpace Iπ z) :
    (movedBrane B₀ g).TangentAt z v ↔
      ∃ y : V → TrineLevel, (g ∘ vertexBraneParam G φ) y = z ∧
        ∃ a : TangentSpace IV y, (mfderiv IV Iπ (g ∘ vertexBraneParam G φ) y a : Fibre) = v :=
  braneData_tangentAt_iff_exists (movedBrane B₀ g) z v

/-- Tangents of the end stage brane. -/
theorem endStageBrane_tangentAt_iff (i : Finset E × Bool) (z : Full) (v : TangentSpace Iπ z) :
    (Bend i).TangentAt z v ↔
      ∃ y : NativeStageCarrier i.1, nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i y = z ∧
        ∃ a : TangentSpace (nativeStageModel i.1) y,
          (mfderiv (nativeStageModel i.1) Iπ (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i)
            y a : Fibre) = v :=
  braneData_tangentAt_iff_exists (Bend i) z v

/-- Tangents of the brane of an embedding into the compact factor. -/
theorem embeddingBrane_tangentAt_iff_exists {B HJ N : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B] [TopologicalSpace HJ] {J : ModelWithCorners ℝ B HJ} [J.Boundaryless]
    [TopologicalSpace N] [ChartedSpace HJ N] [IsManifold J ∞ N]
    (j : SmoothEmbedding J IK ∞ N (Compact edge)) (x : Compact edge)
    (v : TangentSpace IK x) :
    (cobordismFixedBoundary_embeddingBrane j).TangentAt x v ↔
      ∃ y : N, j y = x ∧ ∃ a : TangentSpace J y, (mfderiv J IK j y a : Fcompact) = v :=
  braneData_tangentAt_iff_exists (cobordismFixedBoundary_embeddingBrane j) x v

/-- **Lower brane correspondence.** The compact brane of `k₀ = coordinates ∘ φ₀¹ ∘ vertex` is the coordinate image of
the vertex brane moved by the time-one flow. -/
theorem movedVertexBrane_tangentAt_iff_compact (P : StripData (sphereProductForm (Dart E)))
    (k₀ : SmoothEmbedding IV IK ∞ (V → TrineLevel) (Compact edge))
    (hk₀ : ∀ n, k₀ n = coordinates edge (chordFlow P 0 1 (vertexBraneParam G φ n)))
    (z : Full) (u : TangentSpace Iπ z) :
    (movedBrane B₀ (chordFlow P 0 1)).TangentAt z u ↔
      (cobordismFixedBoundary_embeddingBrane k₀).TangentAt (coordinates edge z)
        (coordinateTangentEquiv edge z u) := by
  have hk : (⇑k₀ : (V → TrineLevel) → Compact edge) =
      coordinates edge ∘ (chordFlow P 0 1 ∘ vertexBraneParam G φ) := funext hk₀
  have hf (y : V → TrineLevel) :
      MDifferentiableAt IV Iπ (chordFlow P 0 1 ∘ vertexBraneParam G φ) y :=
    (mdifferentiableAt_chordFlow P (hσF).isNondegenerate 0 1 _).comp y
      ((contMDiff_vertexBraneParam G φ y).mdifferentiableAt (by simp))
  rw [movedVertexBrane_tangentAt_iff, embeddingBrane_tangentAt_iff_exists, hk]
  exact (exists_mfderiv_comp_iff₂ (chordFlow P 0 1 ∘ vertexBraneParam G φ) hf (coordinates edge)
    (injective_coordinates edge)
    (fun p ↦ ((contMDiff_coordinates edge) p).mdifferentiableAt (by simp))
    (injective_mfderiv_coordinates edge) rfl (coordinates_derivative_eq edge z u)).symm

/-- **Upper brane correspondence.** The compact end brane is the coordinate image of the end stage brane. -/
theorem endStageBrane_tangentAt_iff_compact (i : Finset E × Bool) (z : Full) (u : TangentSpace Iπ z) :
    (Bend i).TangentAt z u ↔
      (cobordismFixedBoundary_embeddingBrane
        (compactEndEmbedding edge hR (Fact.out (p := R < 1 / 8)) i)).TangentAt (coordinates edge z)
        (coordinateTangentEquiv edge z u) := by
  have hf (y : NativeStageCarrier i.1) :
      MDifferentiableAt (nativeStageModel i.1) Iπ
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i) y :=
    ((contMDiff_nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i) y).mdifferentiableAt
      (by simp)
  rw [endStageBrane_tangentAt_iff, embeddingBrane_tangentAt_iff_exists, compactEndEmbedding_coe]
  exact (exists_mfderiv_comp_iff₂ (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i) hf
    (coordinates edge) (injective_coordinates edge)
    (fun p ↦ ((contMDiff_coordinates edge) p).mdifferentiableAt (by simp))
    (injective_mfderiv_coordinates edge) rfl (coordinates_derivative_eq edge z u)).symm

/-! ## The closing theorem -/

/-- **Package T (closing theorem).** A realized regular physical end strip `w` (vertex brane, end stage brane) has a
realized regular compact final-frame image `v = coordinates ∘ φ_{t→1} ∘ w` (compact moved vertex brane `k₀`, compact
end brane), at the same weight. No hypothesis beyond the frozen statement. -/
theorem endFrameTransport : EndFrameTransport G φ edge hR := by
  intro P i x y w k₀ hk₀ x' y' v hvw δ hreg
  let v₁ := chordFinalFrameStrip (hσF) w
  -- step 1: original frame → final frame
  have hb (n : V → TrineLevel) : MDifferentiableAt (B₀).model Iπ (B₀).embedding n :=
    ((graphBranes_embedded G φ JainFirst.Floer.V2.Label.vertex).1 n).mdifferentiableAt (by simp)
  have hsupp : (B₀).support = G.vertexConstraint := range_vertexBraneParam G φ
  have h₁ : ActualStripStateRegular (movedBrane B₀ (chordFlow P 0 1)) (Bend i) δ v₁ :=
    actualStripStateRegular_finalFrame_of_original_moved P (hσF) B₀ (Bend i) hb (by rw [hsupp])
      (nativeTraceEndStageBrane_support hR (Fact.out (p := R < 1 / 8)) edge i)
      (chordFrameNormBound_of_sphereProduct P) w v₁ rfl hreg
  -- step 2: the selected-edge coordinate change
  have hhv : coordinatesMap edge v₁.map = v.map :=
    ContinuousMap.ext fun q ↦ (hvw q).symm
  have hres : ∀ m : C(Square, Full), ContMDiffOn S Iπ ∞ (stripMap m) closedStrip →
      ∀ w' ∈ openStrip,
        (stripResidual (compactData edge (chordFinalFrameData P (hσF))) (coordinatesMap edge m) w' : Fcompact) =
          coordinateTangentEquiv edge (stripMap m w') (stripResidual (chordFinalFrameData P (hσF)) m w') :=
    fun m hm w' hw' ↦
      compactData_stripResidual edge (chordFinalFrameData P (hσF)) (fun _ _ ↦ rfl) m hm hw'
  have hnorm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (z : Full) (u : TangentSpace Iπ z),
      ‖tangentSpaceCastModel IK (coordinates edge z) (coordinateTangentEquiv edge z u)‖ ≤
          1 * ‖tangentSpaceCastModel Iπ z u‖ ∧
        ‖tangentSpaceCastModel Iπ z u‖ ≤
          1 * ‖tangentSpaceCastModel IK (coordinates edge z) (coordinateTangentEquiv edge z u)‖ := by
    intro _ _ z u
    have h : ‖tangentSpaceCastModel IK (coordinates edge z) (coordinateTangentEquiv edge z u)‖ =
        ‖tangentSpaceCastModel Iπ z u‖ :=
      (coordinateModelIsometry edge).norm_map u
    rw [h, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  exact actualStripStateRegular_of_modelChange (fun _ ↦ coordinates edge)
    (fun _ z ↦ coordinateTangentEquiv edge z) (coordinatesMap edge) (coordinateModelIsometry edge)
    (cobordismFixedBoundary_embeddingBrane k₀)
    (cobordismFixedBoundary_embeddingBrane (compactEndEmbedding edge hR (Fact.out (p := R < 1 / 8)) i))
    (movedBrane B₀ (chordFlow P 0 1)) (Bend i)
    ((contMDiff_coordinates edge).comp contMDiff_snd) (fun _ ↦ injective_coordinates edge)
    (fun _ z u ↦ coordinateTangentEquiv_apply edge z u) (fun _ _ _ ↦ rfl) hres
    (movedVertexBrane_tangentAt_iff_compact G φ edge P k₀ hk₀)
    (endStageBrane_tangentAt_iff_compact edge hR i) one_pos hnorm rfl rfl v v₁ hhv h₁

end JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport
