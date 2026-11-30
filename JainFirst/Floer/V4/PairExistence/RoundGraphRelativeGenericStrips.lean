module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeResidual
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeJointCenterExistence
public import JainFirst.Floer.V4.PairExistence.RoundGraphReferenceWeight
public import JainFirst.Floer.V4.PairExistence.RoundGraphAmbientTailJets
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PairExistence.RoundGraphHeightPairs
import all JainFirst.Floer.V4.PairExistence.ChordFlowPhysicalFreeRegion
import all JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
import all JainFirst.Floer.Strip

/-! The common-weight generic relative pair selection for all actual strips. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12500000
set_option synthInstance.maxHeartbeats 170000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Mₛ" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "F" => sphereProductForm D
local notation "hσ" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)
local notation "Point" => (ℝ × ℝ)
local notation "i" => sphereProductInclusion D
local notation "Ref" => roundGraphHeightPairData G φ
local notation "L" Z => V2.decoratedLabels G Z
local notation "B" Z => NativeInterface.V2.graphBranes G φ (V2.decoration Z)
local notation "Λ" => HilbertParameters
local notation "Label" => Option V2.Label
local notation "C" A:max X:max Y:max => HamiltonianChord (I := Iₛ) (A X Y) (L X) (L Y)

/-- The selected compatible family has the round operator at the two
transverse boundary times, at every physical target point. -/
theorem RoundGraphRelativeHilbertPair.endTime_round {X Y : Label} {U : Set Mₛ}
    (A : RoundGraphRelativeHilbertPair G φ X Y U) (a : Λ) {t : ℝ} (ht : t = 0 ∨ t = 1)
    (x : Mₛ) :
    (A.data a).complexStructure.tangentEndomorphism (t, x) =
      (potentialProductStructure D).toEndomorphism x := by
  apply A.frozen
  intro h
  rcases ht with rfl | rfl
  · exact (lt_irrefl (0 : ℝ) (h.1.1).1)
  · exact (lt_irrefl (1 : ℝ) (h.1.1).2)

/-- One common positive weight may be chosen before the actual relative
pair family and its generic parameter. A single residual parameter set
works for every ordered label pair, every chord and every nonstationary strip. -/
theorem exists_roundGraphRelative_genericStripData {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧
      ∃ collars : Label → Label → Set Mₛ,
        (∀ X Y (g : C Ref X Y), g.val chordStart ∈ interior (collars X Y)) ∧
        ∃ family : ∀ X Y, RoundGraphRelativeHilbertPair G φ X Y (collars X Y),
          (∀ a : Λ, RoundGraphChordGraphNeighborhoods G (fun X Y ↦ (family X Y).data a)) ∧
          ∃ a : Λ, let pair := fun X Y ↦ (family X Y).data a
            RoundGraphChordGraphNeighborhoods G pair ∧
            (∃ gap : ∀ X Y : Label, C pair X Y → ℝ,
              (∀ X Y (g : C pair X Y), NativeInterface.AdmissibleWeight δ (gap X Y g) ∧
                EndSpectralRealization (pair X Y) (B X) (B Y) (chordFlow (pair X Y) 0) g (gap X Y g)) ∧
              ∀ X Y (input output : C pair X Y),
                ChordDecayAcceptance (pair X Y) input output δ (min (gap X Y input) (gap X Y output))) ∧
            ∀ X Y (input output : C pair X Y) (u : Strip (pair X Y) input output),
              u.Nonstationary →
              Nonempty (RoundGraphRelativeStripRegular G φ (family X Y) a u δ) := by
  classical
  obtain ⟨εF, hεF, hCenters⟩ := exists_roundGraphRelativeJointCenters G φ
  obtain ⟨γ, hγ, hEnd⟩ := exists_roundGraphReferencePair_uniform_ambientChordJets G φ
  obtain ⟨δ, hδ, hSmall, hAccept⟩ :=
    exists_roundGraphReferencePair_uniformDecayWeight G φ (lt_min hε (lt_min hεF hγ))
  have hδγ := hSmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hδεF := hSmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  let rate := (δ + γ) / 2
  have hRate : δ < rate := by dsimp [rate]; linarith
  have hRateγ : rate < γ := by dsimp [rate]; linarith
  obtain ⟨collars, _, hInterior, family, hFamily⟩ := exists_roundGraphRelativeHilbertPairs G φ
  let pair (a : Λ) (X Y : Label) := (family X Y).data a
  let hH (a : Λ) (X Y : Label) := (family X Y).sameHamiltonian a
  have hGeneric := residual_roundGraphRelative_regularPairs G φ collars family hδ hRate
    (fun a X Y input output u ↦ hEnd (pair a) (hH a) (hFamily a).1 X Y input output u
      rate (hδ.trans hRate) hRateγ) (by
    intro a
    dsimp only
    intro X Y input output u hu
    obtain ⟨W, hW, hWne, hFree⟩ := (hFamily a).2 X Y input output u hu
    exact hCenters collars family a (hFamily a).1 X Y (hInterior X Y)
      input output u δ hδ hδεF W hW hWne hFree)
  obtain ⟨a, ha⟩ := (dense_of_mem_residual hGeneric).nonempty
  exact ⟨δ, hδ, hSmall.trans_le (min_le_left _ _), collars, hInterior, family,
    fun p ↦ (hFamily p).1, a, (hFamily a).1,
    hAccept (pair a) (hH a) (hFamily a).1, ha⟩

end JainFirst.Floer.V4
