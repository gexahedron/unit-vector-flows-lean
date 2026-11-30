module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialFeatureL2
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1
import all JainFirst.Floer.Strip
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap

/-!
# Square-integrable longitudinal jets for the selected relative graph pairs

The centered C¹ estimates concern the actual pair. Keeping the height
Hamiltonian identifies their straightened strip with the one used by the
chosen spatial tube and its denominator-certified product frame.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "P" => (D → UnitSphere)
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "ChartModel" X => BoundaryCoordinates (Module.finrank ℝ (V5.braneModelSpace V E (V2.decoration X)))
local notation "L" X => V2.decoratedLabels G X
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1

variable (pair : Option V2.Label → Option V2.Label → StripData (I := sphereProductModel (Dart E))
    (sphereProductForm (Dart E)))
  (hH : ∀ X Y : Option V2.Label, (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
  (hRound : RoundGraphChordGraphNeighborhoods G pair)
  (X Y : Option V2.Label)
  (input output : HamiltonianChord (I := sphereProductModel (Dart E)) (pair X Y)
    (V2.decoratedLabels G X) (V2.decoratedLabels G Y))
  (u : Strip (pair X Y) input output)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)))

local notation "u₀" => HeightGraphStripMap.ofStrip G X Y u
local notation "v" => heightGraphStripStraightenedMap G X Y φ u₀
local notation "feature" => roundGraphSpatialFeatureMap G φ u₀ T

variable (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate
  (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)) d) (T.coords d).matrix)

include hH hRound hCert in
/-- The actual selected frame's longitudinal finite-feature derivative is
square integrable on the physical strip, with this same strip and frame. -/
theorem memLp_roundGraphRelativeSpatialFeature_longitudinal_two :
    MemLp (fun w ↦ fderivWithin ℝ feature closedStrip w (1, 0)) 2
      (volume.restrict openStrip) := by
  obtain ⟨γ, hγ, hC1⟩ := exists_roundGraphRelativePair_uniform_C1 G φ pair hH hRound
  let κ := γ / 2
  have hκ : 0 < κ := half_pos hγ
  have hκγ : κ < γ := half_lt_self hγ
  have hv : v = chordFlowStraightenedMap (hσ).isNondegenerate u := by
    apply ContinuousMap.ext
    intro q
    change chordFlow (roundGraphHeightPairData G φ X Y) (q.2 : ℝ) 0 (u.map q) =
      chordFlow (pair X Y) (q.2 : ℝ) 0 (u.map q)
    unfold chordFlow chordVectorField
    rw [hH X Y]
  have hv' : v = (chordFlowStraightenedStrip hσ u).map := hv
  have hS : Set.prod (univ : Set ℝ) Width = closedStrip := by
    ext z
    exact ⟨fun hz ↦ hz.2, fun hz ↦ ⟨mem_univ _, hz⟩⟩
  let profile (ℓ : Filter ℝ) (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, ChartModel X) P (ChartModel X) ∞)
      (B : ℝ) (w : C(ChordInterval × ChordInterval, P)) (K : Set Point) : Prop :=
    ∀ᶠ s in ℓ, ∀ t ∈ Width, stripMap w (s, t) ∈ ψ.source ∧
      ‖ψ (stripMap w (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ stripMap w) K (s, t)‖ ≤
        B * Real.exp (-κ * |s|)
  have hConvert (ℓ : Filter ℝ) (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, ChartModel X) P (ChartModel X) ∞)
      (B : ℝ) (hp : profile ℓ ψ B (chordFlowStraightenedStrip hσ u).map
        (Set.prod (univ : Set ℝ) Width)) : profile ℓ ψ B v closedStrip :=
    Eq.mp (congrArg₂ (profile ℓ ψ B) hv'.symm hS) hp
  apply memLp_roundGraphSpatialFeature_longitudinal_two_of_chart_tails G φ u₀ T hCert hκ (W := ChartModel X)
  intro positive
  cases positive
  · obtain ⟨ψ, hs, hzero, hP⟩ := hC1 X Y output true
    obtain ⟨B, hB, hProf⟩ := hP input u κ hκ hκγ
    refine ⟨output.val chordStart, ψ, ?_, hs, hzero, B, hB, ?_⟩
    · intro t
      exact (congrArg (fun w : C(ChordInterval × ChordInterval, P) ↦ w (chordStart, t)) hv).trans
        (chordFlowStraightenedMap_atOutput (hσ).isNondegenerate u t)
    · exact hConvert atBot ψ B hProf
  · obtain ⟨ψ, hs, hzero, hP⟩ := hC1 X Y input false
    obtain ⟨B, hB, hProf⟩ := hP output u κ hκ hκγ
    refine ⟨input.val chordStart, ψ, ?_, hs, hzero, B, hB, ?_⟩
    · intro t
      exact (congrArg (fun w : C(ChordInterval × ChordInterval, P) ↦ w (chordFinish, t)) hv).trans
        (chordFlowStraightenedMap_atInput (hσ).isNondegenerate u t)
    · exact hConvert atTop ψ B hProf

include hH hRound hCert in
/-- The same L² derivative can be read directly from the bounded background
of the actual realized spatial chart. -/
theorem memLp_roundGraphRelativeSpatialJetBackground_longitudinal_two
    (b : Point →ᵇ RoundGraphSpatialJetFeatures E)
    (hJet : ∀ w ∈ closedStrip, b w = roundGraphSpatialJetAt G φ u₀ T w) :
    MemLp (fun w ↦ (b w).2.1) 2 (volume.restrict openStrip) := by
  refine MemLp.ae_eq ?_
    (memLp_roundGraphRelativeSpatialFeature_longitudinal_two G φ pair hH hRound X Y input output u T hCert)
  have hMeas : MeasurableSet (openStrip : Set Point) :=
    (isOpen_Ioo.preimage continuous_snd).measurableSet
  filter_upwards [ae_restrict_mem hMeas] with w hw
  exact ((roundGraphSpatialJetBackground_value_and_longitudinal G φ u₀ T b hJet).2
    (Ioo_subset_Icc_self hw)).symm

end JainFirst.Floer.V4
