module

public import JainFirst.Unconditional.ContinuationEquationContinuity.CompactSelection
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesProjection
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesProjectionProfiles

/-!
# Actual source gauges from the selected compact geometry

The common compact side carriers and exact original trace planes are retained
by the geometric section constructor. One smooth projector is chosen per side
before the neck. Its fixed points are proved to be precisely the selected
native boundary planes, so the existing weighted source-gauge theorem applies.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open ContinuationBreakingFrames
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ

variable {D : Type} [Fintype D]
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Amb" => D → Vec3
local notation "Base" => CobordismFixedBoundaryFeatures Fibre Amb
local notation "Feature" => ℝ × Base

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- Restriction to either actual side is the same compactified feature
evaluation used by the geometric trace plane. -/
theorem stripMap_projectorWidth {X : Type} [TopologicalSpace X]
    (f : C(Square, X)) (b : Bool) (s : ℝ) :
    stripMap f (s,(projectorWidth b : ℝ)) = f (stripParameter s,projectorWidth b) := by
  simp only [stripMap, projIcc_of_mem zero_le_one (projectorWidth b).property]

/-- Full actual feature jets and the original compact trace geometry
produce the genuine original-weight source-gauge family. Projector and
gauge continuity are conclusions, not independent input assumptions. -/
theorem nonempty_sourceGauge_ofCompactTrace
    (j₀ : SmoothEmbedding I₀ (sphereProductModel D) ∞ N₀ (D → UnitSphere))
    (j₁ : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere))
    {N : ℝ} (P : ℝ → C(Square, D → UnitSphere))
    (Fr : ∀ R, N ≤ R → CobordismFixedBoundaryAmbientFrame
      (cobordismFixedBoundary_sphereProductInclusion D) (P R))
    (planes : ∀ R, N ≤ R → Bool → ℝ → Submodule ℝ Fibre)
    (hTrace : CompactTraceFamily j₀ j₁ P Fr planes)
    (f : Ici N → C(Square, Feature))
    (hFeature : ∀ R : Ici N, ∀ q,
      (f R q).2 = cobordismFixedBoundaryFeature
        (cobordismFixedBoundary_sphereProductInclusion D) (P R) (Fr R R.property).matrix q)
    (hf : ∀ R, ContDiffOn ℝ ∞ (stripMap (f R)) Floer.closedStrip)
    {KF : Set Feature} (hKF : IsCompact KF) (hVal : ∀ R q, f R q ∈ KF)
    (hActual : ∀ g ∈ KF,
      ActualFrameFeature (cobordismFixedBoundary_sphereProductInclusion D) g.2)
    {B : ℝ} (hB : ∀ R z, z ∈ Floer.closedStrip →
      ‖fderivWithin ℝ (stripMap (f R)) Floer.closedStrip z‖ ≤ B)
    (hj : ∀ R, TendstoUniformlyOn (fun R' ↦ featureJet (f R')) (featureJet (f R))
      (𝓝 R) Floer.closedStrip)
    (a : Ici N) :
    Nonempty (ContinuousWeightedSourceGaugeFamily (fun R : Ici N ↦ planes R R.property) a) := by
  classical
  let incl := cobordismFixedBoundary_sphereProductInclusion D
  obtain ⟨ha₀,ha₁,-⟩ := hTrace.1 a a.property
  obtain ⟨x₀,-⟩ := ha₀ chordStart
  obtain ⟨x₁,-⟩ := ha₁ chordStart
  have _ : Nonempty N₀ := ⟨x₀⟩
  have _ : Nonempty N₁ := ⟨x₁⟩
  obtain ⟨K₀,K₁,hK₀,hK₀i,hK₁,hK₁i,hK⟩ := hTrace.2
  let KB : Set Base := Prod.snd '' KF
  have hKB : IsCompact KB := hKF.image continuous_snd
  have hAB : ∀ g ∈ KB, ActualFrameFeature incl g := by
    rintro g ⟨f,hf,rfl⟩
    exact hActual f hf
  have hFrame (R : Ici N) (q : Square) :
      cobordismFixedBoundaryFeature incl (P R) (Fr R R.property).matrix q ∈ KB := by
    exact ⟨f R q,hVal R q,hFeature R q⟩
  obtain ⟨projector0,hProjector0,hExact₀⟩ := exists_uniformTraceProjectorReadout incl j₀ hKB hAB hK₀ hK₀i
  obtain ⟨projector1,hProjector1,hExact₁⟩ := exists_uniformTraceProjectorReadout incl j₁ hKB hAB hK₁ hK₁i
  let projector : Bool → Feature → (Fibre →L[ℝ] Fibre) :=
    fun b g ↦ if b then projector1 g.2 else projector0 g.2
  have hProjector (b : Bool) : ContDiff ℝ ∞ (projector b) := by
    cases b
    · exact hProjector0.comp contDiff_snd
    · exact hProjector1.comp contDiff_snd
  have hExact (R : Ici N) (b : Bool) (s : ℝ) :
      let p := projector b (stripMap (f R) (s,(projectorWidth b : ℝ)))
      (∀ v, p (p v) = p v) ∧ (∀ v, p v = v ↔ v ∈ planes R R.property b s) := by
    obtain ⟨h₀,h₁,hPlanes⟩ := hTrace.1 R R.property
    dsimp only
    rw [stripMap_projectorWidth]
    cases b
    · change (∀ v, projector0 ((f R (stripParameter s,chordStart)).2)
          (projector0 ((f R (stripParameter s,chordStart)).2) v) =
          projector0 ((f R (stripParameter s,chordStart)).2) v) ∧
          (∀ v, projector0 ((f R (stripParameter s,chordStart)).2) v = v ↔
            v ∈ planes R R.property false s)
      rw [hFeature, hPlanes]
      have h := hExact₀ (P R) (Fr R R.property) (stripParameter s,chordStart)
        (h₀ (stripParameter s)).choose (h₀ (stripParameter s)).choose_spec
        (hK R R.property (stripParameter s)).1 (hFrame R _)
      exact ⟨h.2.1,h.2.2⟩
    · change (∀ v, projector1 ((f R (stripParameter s,chordFinish)).2)
          (projector1 ((f R (stripParameter s,chordFinish)).2) v) =
          projector1 ((f R (stripParameter s,chordFinish)).2) v) ∧
          (∀ v, projector1 ((f R (stripParameter s,chordFinish)).2) v = v ↔
            v ∈ planes R R.property true s)
      rw [hFeature, hPlanes]
      have h := hExact₁ (P R) (Fr R R.property) (stripParameter s,chordFinish)
        (h₁ (stripParameter s)).choose (h₁ (stripParameter s)).choose_spec
        (hK R R.property (stripParameter s)).2 (hFrame R _)
      exact ⟨h.2.1,h.2.2⟩
  refine ⟨sourceGaugeFromFeatureJets f hf hKF hVal hB hj
    (fun R : Ici N ↦ planes R R.property) projector hProjector ?_ ?_ a⟩
  · intro R b s
    apply ContinuousLinearMap.ext
    intro v
    exact (hExact R b s).1 v
  · intro R b s v
    exact (hExact R b s).2 v

end JainFirst.Unconditional.ContinuationEquationContinuity
