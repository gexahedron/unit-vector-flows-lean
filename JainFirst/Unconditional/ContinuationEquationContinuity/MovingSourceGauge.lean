module

public import JainFirst.Unconditional.ContinuationEquationContinuity.MovingCanonical
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesProjection
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesProjectionProfiles

/-!
# Actual source gauges for the retained moving geometry

The original moving source planes are exactly the geometric trace planes of
the pulled-back compact tube. One smooth projector is chosen per original
fixed brane on the common compact side carriers. Its fixed space is proved
to equal the same retained plane. The physical planar pushforward is left in
the original nonlinear readout and does not change this source construction.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 240000

local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Amb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Base" => CobordismFixedBoundaryFeatures Fibre Amb
local notation "Feature" => Point × (ℝ × Base)

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- Full actual moving feature jets and the exact retained source planes
produce the genuine source-gauge family. All projector profile continuity and
the base identity are supplied by the existing weighted gauge constructor. -/
theorem nonempty_sourceGauge_ofMovingTrace
    (j₀ : SmoothEmbedding I₀ IM ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ IM ∞ N₁ Target)
    {N : ℝ} (v : ℝ → C(Square, Target))
    (Fr : ∀ R, N ≤ R → CobordismFixedBoundaryAmbientFrame
      (cobordismFixedBoundary_fullAmbientInclusion D) (v R))
    (planes : ∀ R, N ≤ R → Bool → ℝ → Submodule ℝ Fibre)
    (hTrace : MovingTraceFamily j₀ j₁ v Fr planes)
    (f : Ici N → C(Square, Feature))
    (hFeature : ∀ R : Ici N, ∀ q,
      (f R q).2.2 = cobordismFixedBoundaryFeature
        (cobordismFixedBoundary_fullAmbientInclusion D) (v R) (Fr R R.property).matrix q)
    (hf : ∀ R, ContDiffOn ℝ ∞ (stripMap (f R)) Floer.closedStrip)
    {KF : Set Feature} (hKF : IsCompact KF) (hVal : ∀ R q, f R q ∈ KF)
    (hActual : ∀ g ∈ KF,
      ActualFrameFeature (cobordismFixedBoundary_fullAmbientInclusion D) g.2.2)
    {B : ℝ} (hB : ∀ R z, z ∈ Floer.closedStrip →
      ‖fderivWithin ℝ (stripMap (f R)) Floer.closedStrip z‖ ≤ B)
    (hj : ∀ R, TendstoUniformlyOn (fun R' ↦ featureJet (f R')) (featureJet (f R))
      (𝓝 R) Floer.closedStrip)
    (a : Ici N) :
    Nonempty (ContinuousWeightedSourceGaugeFamily (fun R : Ici N ↦ planes R R.property) a) := by
  classical
  let incl := cobordismFixedBoundary_fullAmbientInclusion D
  obtain ⟨ha₀, ha₁, -⟩ := hTrace.1 a a.property
  obtain ⟨x₀, -⟩ := ha₀ chordStart
  obtain ⟨x₁, -⟩ := ha₁ chordStart
  have _ : Nonempty N₀ := ⟨x₀⟩
  have _ : Nonempty N₁ := ⟨x₁⟩
  obtain ⟨K₀, K₁, hK₀, hK₀i, hK₁, hK₁i, hK⟩ := hTrace.2
  let KB : Set Base := (Prod.snd ∘ Prod.snd) '' KF
  have hKB : IsCompact KB := hKF.image (continuous_snd.comp continuous_snd)
  have hAB : ∀ g ∈ KB, ActualFrameFeature incl g := by
    rintro g ⟨f, hf, rfl⟩
    exact hActual f hf
  have hFrame (R : Ici N) (q : Square) :
      cobordismFixedBoundaryFeature incl (v R) (Fr R R.property).matrix q ∈ KB := by
    exact ⟨f R q, hVal R q, hFeature R q⟩
  obtain ⟨projector0, hProjector0, hExact₀⟩ := exists_uniformTraceProjectorReadout incl j₀ hKB hAB hK₀ hK₀i
  obtain ⟨projector1, hProjector1, hExact₁⟩ := exists_uniformTraceProjectorReadout incl j₁ hKB hAB hK₁ hK₁i
  let projector : Bool → Feature → (Fibre →L[ℝ] Fibre) :=
    fun b g ↦ if b then projector1 g.2.2 else projector0 g.2.2
  have hProjector (b : Bool) : ContDiff ℝ ∞ (projector b) := by
    cases b
    · exact hProjector0.comp (contDiff_snd.comp contDiff_snd)
    · exact hProjector1.comp (contDiff_snd.comp contDiff_snd)
  have hEval (R : Ici N) (b : Bool) (s : ℝ) :
      stripMap (f R) (s, (projectorWidth b : ℝ)) = f R (stripParameter s, projectorWidth b) := by
    simp only [stripMap, projIcc_of_mem zero_le_one (projectorWidth b).property]
  have hExact (R : Ici N) (b : Bool) (s : ℝ) :
      let p := projector b (stripMap (f R) (s, (projectorWidth b : ℝ)))
      (∀ w, p (p w) = p w) ∧ (∀ w, p w = w ↔ w ∈ planes R R.property b s) := by
    obtain ⟨h₀, h₁, hPlanes⟩ := hTrace.1 R R.property
    dsimp only
    rw [hEval]
    cases b
    · change (∀ w, projector0 ((f R (stripParameter s, chordStart)).2.2)
          (projector0 ((f R (stripParameter s, chordStart)).2.2) w) =
          projector0 ((f R (stripParameter s, chordStart)).2.2) w) ∧
          (∀ w, projector0 ((f R (stripParameter s, chordStart)).2.2) w = w ↔
            w ∈ planes R R.property false s)
      rw [hFeature, hPlanes]
      have h := hExact₀ (v R) (Fr R R.property) (stripParameter s, chordStart)
        (h₀ (stripParameter s)).choose (h₀ (stripParameter s)).choose_spec
        (hK R R.property (stripParameter s)).1 (hFrame R _)
      exact ⟨h.2.1, h.2.2⟩
    · change (∀ w, projector1 ((f R (stripParameter s, chordFinish)).2.2)
          (projector1 ((f R (stripParameter s, chordFinish)).2.2) w) =
          projector1 ((f R (stripParameter s, chordFinish)).2.2) w) ∧
          (∀ w, projector1 ((f R (stripParameter s, chordFinish)).2.2) w = w ↔
            w ∈ planes R R.property true s)
      rw [hFeature, hPlanes]
      have h := hExact₁ (v R) (Fr R R.property) (stripParameter s, chordFinish)
        (h₁ (stripParameter s)).choose (h₁ (stripParameter s)).choose_spec
        (hK R R.property (stripParameter s)).2 (hFrame R _)
      exact ⟨h.2.1, h.2.2⟩
  refine ⟨sourceGaugeFromFeatureJets f hf hKF hVal hB hj
    (fun R : Ici N ↦ planes R R.property) projector hProjector ?_ ?_ a⟩
  · intro R b s
    apply ContinuousLinearMap.ext
    intro w
    exact (hExact R b s).1 w
  · intro R b s w
    exact (hExact R b s).2 w

end JainFirst.Unconditional.ContinuationEquationContinuity
