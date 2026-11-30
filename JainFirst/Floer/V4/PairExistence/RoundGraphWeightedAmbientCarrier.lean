module

public import JainFirst.Native.StripAnalysis.AmbientWeightedMembership
public import JainFirst.Floer.V4.PairExistence.RoundGraphReferenceWeight
public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.Floer.V4.PairExistence.RoundGraphFrozenCollars
import all JainFirst.Floer.V4.PairExistence.ChordFlowStrip
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
import all JainFirst.NativeInterface.V2.Sobolev

/-! One fixed ambient weighted state carrier for the full relative graph strip family. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Floer.V4

open JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1850000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iₛ" => sphereProductModel (Dart E)
local notation "F" => sphereProductForm (Dart E)
local notation "Mₛ" => (Dart E → UnitSphere)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "L" X:max => V2.decoratedLabels G X
local notation "C" P:max X:max Y:max => HamiltonianChord (I := Iₛ) (P X Y) (L X) (L Y)
local notation "R" => roundGraphHeightPairData G φ
local notation "B" X:max => NativeInterface.V2.graphBranes G φ (V2.decoration X)
local notation "Wₑ" X:max =>
  BoundaryCoordinates (Module.finrank ℝ (V5.braneModelSpace V E (V2.decoration X)))
local notation "i" => sphereProductInclusion (Dart E)
local notation "μ" => (volume.restrict openStrip : Measure (ℝ × ℝ))

/-- The same weight chosen before any perturbation realizes the actual end spectra and
all-orders strip decay, and every strip lies in the fixed weighted ambient carrier for
its chord ends. The ambient coordinates use the exact common height-flow frame. -/
theorem exists_roundGraphReferencePair_uniformWeightAndAmbientMembership {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧
      ∀ (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) F),
        (∀ X Y, (pair X Y).hamiltonian = (R X Y).hamiltonian) →
        RoundGraphChordGraphNeighborhoods G pair →
        (∃ gap : ∀ X Y : Option V2.Label, C pair X Y → ℝ,
          (∀ X Y (g : C pair X Y), NativeInterface.AdmissibleWeight δ (gap X Y g) ∧
            NativeInterface.V2.EndSpectralRealization (pair X Y) (B X) (B Y)
              (chordFlow (pair X Y) 0) g (gap X Y g)) ∧
          ∀ X Y (input output : C pair X Y),
            NativeInterface.V2.ChordDecayAcceptance (pair X Y) input output δ
              (min (gap X Y input) (gap X Y output))) ∧
        ∀ X Y (input output : C pair X Y) (u : Strip (pair X Y) input output),
          MemLp (ambientStripJet i
            (ambientChordBackground (i (output.val chordStart)) (i (input.val chordStart))) δ
              (chordFlowStraightenedMap (SmoothTwoForm.IsSymplectic.isNondegenerate hσ) u)) 4 μ := by
  obtain ⟨γ, hγ, hC1⟩ := exists_roundGraphReferencePair_uniform_C1 G φ
  obtain ⟨δ, hδ, hδε, hAcc⟩ := exists_roundGraphReferencePair_uniformDecayWeight G φ (lt_min hε hγ)
  have hδγ := hδε.trans_le (min_le_right _ _)
  let rate : ℝ := (δ + γ) / 2
  have hδr : δ < rate := by dsimp [rate]; linarith
  have hrg : rate < γ := by dsimp [rate]; linarith
  have hr : 0 < rate := hδ.trans hδr
  refine ⟨δ, hδ, hδε.trans_le (min_le_left _ _), fun pair hH hRound ↦
    ⟨hAcc pair hH hRound, fun X Y input output u ↦ ?_⟩⟩
  let ends (out : Bool) : Mₛ := (if out then output else input).val chordStart
  apply memLp_ambientStripJet_of_centeredEnds (V := Wₑ X) i
    (sphereProductInclusion_contMDiff _) _
    (chordFlowStraightenedMap_smooth (SmoothTwoForm.IsSymplectic.isNondegenerate hσ) u) ends hr hδr
  intro out
  let g := referenceChord G φ pair hH X Y (if out then output else input)
  obtain ⟨ψ, hs, hzero, hjet⟩ := hC1 X Y g out
  refine ⟨ψ, hs, hzero, ?_⟩
  have hj := hjet pair hH hRound input output u rfl rate hr hrg
  have hm : (chordFlowStraightenedStrip hσ u).map =
      chordFlowStraightenedMap (SmoothTwoForm.IsSymplectic.isNondegenerate hσ) u := rfl
  rw [hm, ← closedStrip_eq_product] at hj
  exact hj

end JainFirst.Floer.V4
