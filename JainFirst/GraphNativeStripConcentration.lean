module

public import JainFirst.HamiltonianStripConcentration
public import JainFirst.Floer.V4.PairExistence.GraphLagrangians
public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
public import JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.V4.PairExistence.RoundGraphBoundaryAdaptedChart
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.NativeInterface.V2.Application
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Actual concentration on the graph-labelled native strips

The Euclidean inclusion and actual graph branes discharge the analytic target
inputs. The result applies to the selected relative pair with its original
Hamiltonian and time-dependent complex structure, for every pair of chords.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

/-- The existing ambient inclusion preserves the finite-product round metric. -/
theorem sphereProductInclusion_isometry (D : Type) [Fintype D] :
    Isometry (sphereProductInclusion D) :=
  Isometry.piMap (fun _ : D ↦ (Subtype.val : UnitSphere → Vec3))
    (fun _ ↦ isometry_subtype_coe)

/-- The differential of the ambient inclusion is injective at every point of
an arbitrary finite product, including the zero-factor case. -/
theorem sphereProductInclusion_isImmersion (D : Type) [Fintype D] :
    IsImmersion (sphereProductModel D) 𝓘(ℝ, D → Vec3) ∞ (sphereProductInclusion D) := by
  apply (sphereProductInclusion_contMDiff D).isImmersion_of_injective_mfderiv (by simp)
  intro y v w h
  have hzero : mfderiv (sphereProductModel D) 𝓘(ℝ, D → Vec3) (sphereProductInclusion D)
      y (v - w) = 0 := by rw [map_sub, h, sub_self]
  have hn := norm_mvfderiv_sphereProductInclusion D y (v - w)
  have hzero' : mvfderiv (sphereProductModel D) (sphereProductInclusion D) y (v - w) = 0 := hzero
  rw [hzero', norm_zero] at hn
  apply sub_eq_zero.mp
  apply (tangentSpaceCastModel (sphereProductModel D) y).injective
  simpa only [map_zero] using norm_eq_zero.mp hn.symm

variable {V E : Type} [Fintype V] [Fintype E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pₛ" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "ω" => sphereProductForm D
local notation "L" X => V2.decoratedLabels G X
local notation "B" X => NativeInterface.V2.graphBranes G φ (V2.decoration X)

private theorem compact_graphBrane_carrier (a : V2.Label) :
    CompactSpace (NativeInterface.V2.graphBranes G φ a).carrier := by
  cases a <;> dsimp [NativeInterface.V2.graphBranes] <;> infer_instance

include φ in
/-- For any selected compatible graph pair, every bounded-energy native strip
sequence admits a continuous original-target limit away from finitely many
points. The same subsequence retains actual graph labels, local original
energy costs, and compact gradient bounds in the true Hamiltonian frame. -/
theorem exists_graphNativeStrip_concentration_subseq (P : StripData ω)
    (X Y : Option V2.Label) :
    ∃ δ > 0, ∀ {input output : HamiltonianChord P (L X) (L Y)}
      (u : ℕ → Strip P input output) {A : ℝ}, (∀ n, (u n).energy ≤ A) →
      ∃ (σ : ℕ → ℕ) (Z : Finset ℂ) (v vStraight : ℂ → Pₛ),
        StrictMono σ ∧ ↑Z ⊆ complexStrip ∧ (Z.card : ℝ) * δ ≤ A ∧
        (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ w in ball z r ∩ complexStrip, (u (σ n)).complexDensity w) ∧
        ContinuousOn v (complexStrip \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ (u (σ n)).complexMap) v atTop
          (complexStrip \ ↑Z) ∧
        (∀ z ∈ complexStrip \ ↑Z, z.im = 0 → v z ∈ L X) ∧
        (∀ z ∈ complexStrip \ ↑Z, z.im = 1 → v z ∈ L Y) ∧
        ContinuousOn vStraight (complexStrip \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ (chordFlowStraightenedStrip
          (sphereProductForm_isSymplectic D) (u (σ n))).complexMap) vStraight atTop
          (complexStrip \ ↑Z) ∧
        (∀ z ∈ complexStrip \ ↑Z, v z = chordFlow P 0 z.im (vStraight z)) ∧
        ∀ K, IsCompact K → K ⊆ complexStrip \ ↑Z →
          ∃ C, ∀ n, ∀ z ∈ K, ‖fderivWithin ℝ
            (sphereProductInclusion D ∘
              (chordFlowStraightenedStrip (sphereProductForm_isSymplectic D)
                (u (σ n))).complexMap) complexStrip z‖ ≤ C := by
  let : (B X).model.Boundaryless := graphBrane_model_boundaryless G φ (V2.decoration X)
  let : (B Y).model.Boundaryless := graphBrane_model_boundaryless G φ (V2.decoration Y)
  let : CompactSpace (B X).carrier := compact_graphBrane_carrier G φ (V2.decoration X)
  let : CompactSpace (B Y).carrier := compact_graphBrane_carrier G φ (V2.decoration Y)
  let : IsManifold (B X).model ∞ (B X).carrier := (graphBranes_valid G φ (V2.decoration X)).1
  let : IsManifold (B Y).model ∞ (B Y).carrier := (graphBranes_valid G φ (V2.decoration Y)).1
  exact exists_hamiltonianStrip_concentration_subseq P (sphereProductForm_isSymplectic D)
    (sphereProductInclusion_isometry D) (sphereProductInclusion_isImmersion D)
    (graphBranes_valid G φ (V2.decoration X)).2.1
    (graphBranes_valid G φ (V2.decoration Y)).2.1
    (NativeInterface.V2.graphBranes_support G φ (V2.decoration X)).symm
    (NativeInterface.V2.graphBranes_support G φ (V2.decoration Y)).symm

end JainFirst.Floer.V4
