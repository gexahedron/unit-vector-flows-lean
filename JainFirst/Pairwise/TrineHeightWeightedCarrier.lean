module

public import JainFirst.Pairwise.TrinePhysicalWeightedCarrier
public import JainFirst.Pairwise.TrineSpatialWeightedReadout
public import JainFirst.Pairwise.TrineHeightDecay
public import JainFirst.Pairwise.TrineSpatialNativeAmbientJets
public import JainFirst.Pairwise.TrineSpatialCompactTube
import all JainFirst.Pairwise.TrineHeightChords
import all JainFirst.Native.StripAnalysis.AmbientWeightedTopology
import all JainFirst.Floer.Strip

/-!
# A second-countable carrier for the actual first-height strip family

One weight interval is chosen before the compatible perturbation. On each
of the sixteen physical chord strata, every actual strip belongs to a
common ambient weighted carrier. Its induced topology is second countable,
and every genuine centered spatial tube continuously recovers its own
original weighted state near the center.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 125000

local notation "P" => TrineProduct
local notation "Iₛ" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Ambient" => (Fin 3 → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Jets" => TrineSpatialJetFeatures
local notation "i" => trineSpatialInclusion
local notation "μ" => (volume.restrict openStrip : Measure Point)
local notation "J₀" => triangleProductStructure
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {Λ : Type}

/-- All actual parametrized native strips with the same two physical height
chords, retaining their original equation and compactified map. -/
abbrev TrineHeightParameterStrip (data : Λ → StripData trineProductForm) (ε : ℝ)
    (hH : ∀ a t x, (data a).hamiltonian (t, x) = firstSphereHeightHamiltonian ε x)
    (input output : Bool × Bool) :=
  Σ a : Λ, Strip (data a)
    (prescribedHeightChord (data a) ε (hH a) input.1 input.2)
    (prescribedHeightChord (data a) ε (hH a) output.1 output.2)

variable [TopologicalSpace Λ] [SecondCountableTopology Λ]

/-- Every direct-height strip occurs in a second-countable parameter-and-jet
carrier, and its actual spatial coordinates are continuous in that carrier.
Both membership and coordinate continuity are proved from the original
geometric data and the uniform end estimates. -/
theorem exists_trineHeight_uniform_weightedCarrier
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ γ > (0 : ℝ), ∀ (data : Λ → StripData trineProductForm)
      (hH : ∀ a t x, (data a).hamiltonian (t, x) = firstSphereHeightHamiltonian ε x),
      (∀ a (b : Bool × Bool),
        ∃ U : Set P, IsOpen U ∧ globalArcEndPoint b.1 b.2 ∈ U ∧
          ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, ∀ w : TangentSpace Iₛ x,
            (data a).complexStructure.tangentEndomorphism (t, x) w = J₀ x w) →
      ∀ (input output : Bool × Bool) (δ : ℝ), 0 < δ → δ < γ →
      let Z := TrineHeightParameterStrip data ε hH input output
      ∃ reference : Point → Ambient, ContDiffOn ℝ 1 reference Floer.closedStrip ∧
        ∃ hMem : ∀ z : Z, MemLp (ambientStripJet i reference δ z.2.map) 4 μ,
          let weighted (z : Z) := (hMem z).toLp (ambientStripJet i reference δ z.2.map)
          letI := TopologicalSpace.induced (fun z : Z ↦ (z.1, weighted z)) inferInstance
          SecondCountableTopology Z ∧ Continuous (fun z : Z ↦ z.1) ∧
          ∀ (z₀ : Z) (T : StripProductTransport (trineSpatialIndexedMap z₀.2.map))
            (background : Point →ᵇ Jets),
            (∀ w ∈ Floer.closedStrip, background w = trineSpatialResidualJetAt z₀.2.map T w) →
            ∀ (S : SpatialStripTube Iₛ (M := P) δ
              (trineSpatialPlanes z₀.2.map T (trineSpatialStripEdges z₀.2))),
              S.compactTube = trineSpatialCompactTube z₀.2.map T →
              ∃ read : Z → StripW1p δ (trineSpatialPlanes z₀.2.map T (trineSpatialStripEdges z₀.2)) 4,
                read z₀ = 0 ∧ ContinuousAt read z₀ ∧
                  ∀ᶠ z in 𝓝 z₀, read z ∈ S.core ∧ S.map (read z) = z.2.map := by
  obtain ⟨γ, hγ, hDecay⟩ := exists_trineHeight_uniform_nativeAsymptotics_of_locallyRound ε hε hπ
  refine ⟨γ, hγ, fun data hH hRound input output δ hδ hδγ ↦ ?_⟩
  let Z := TrineHeightParameterStrip data ε hH input output
  let maps (z : Z) := z.2.map
  let rate := (δ + γ) / 2
  have hδr : δ < rate := by dsimp [rate]; linarith
  have hrg : rate < γ := by dsimp [rate]; linarith
  have hr : 0 < rate := hδ.trans hδr
  let endLabel (out : Bool) := if out then output else input
  let ends (out : Bool) (_ : Point) := i (globalArcEndPoint (endLabel out).1 (endLabel out).2)
  have hPhysical (z : Z) (out : Bool) (k : ℕ) :
      ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ w ∈ Floer.closedStrip,
        (if out then w.1 ≤ -R else R ≤ w.1) →
        ‖iteratedFDerivWithin ℝ k (i ∘ stripMap (maps z) - ends out) Floer.closedStrip w‖ ≤
          C * Real.exp (-rate * |w.1|) := by
    have hNative := hDecay (data z.1) (hH z.1) (hRound z.1) _ _ z.2 rate hr hrg
    obtain ⟨C, R, hC, hR, hJets⟩ := exists_trineSpatialAmbientChordJets_of_decay z.2 hr hNative
      (fun out ↦ globalArcEndPoint (endLabel out).1 (endLabel out).2)
      (by intro out t; cases out <;> rfl) out k
    refine ⟨C, R, hC, hR, fun w hw hTail ↦ ?_⟩
    have he : (fun q : Point ↦ i (stripMap z.2.map q) -
        i ((if out then prescribedHeightChord (data z.1) ε (hH z.1) output.1 output.2
          else prescribedHeightChord (data z.1) ε (hH z.1) input.1 input.2).val (chordParameter q.2))) =
        i ∘ stripMap (maps z) - ends out := by
      funext q
      cases out <;> rfl
    rw [← he]
    exact hJets w.1 w.2 hw hTail
  obtain ⟨reference, hReference, hMem, hCarrier⟩ := exists_trinePhysicalWeightedCarrier
    (fun z : Z ↦ z.1) maps (fun z ↦ z.2.smooth) hδr ends (fun _ ↦ contDiffOn_const) hPhysical
  refine ⟨reference, hReference, hMem, ?_⟩
  let weighted (z : Z) := (hMem z).toLp (ambientStripJet i reference δ z.2.map)
  let _ : TopologicalSpace Z := TopologicalSpace.induced (fun z : Z ↦ (z.1, weighted z)) inferInstance
  refine ⟨hCarrier.1, hCarrier.2.1, ?_⟩
  intro z₀ T background hJet S hTube
  exact exists_trineSpatial_weightedReadout maps (fun z ↦ z.2.smooth)
    (fun z ↦ trineSpatialStripEdges z.2) z₀ T hδ.le S hTube background hJet
    reference hReference hMem hCarrier.2.2.continuousAt

end JainFirst.Pairwise.TrineAmbient
