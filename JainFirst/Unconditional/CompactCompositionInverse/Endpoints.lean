module

public import JainFirst.Unconditional.CompactCompositionInverse.Finite
public import JainFirst.Unconditional.CompactCompositionFrames.Three
public import JainFirst.Validation.OriginalCompactOutgoingUpperEndpoint
public import JainFirst.Unconditional.ContinuationActualIndex.CompactIndexSelected
import all JainFirst.Unconditional.ContinuationEndJets.CompactContinuation

/-! Read all spectra and signed rates from the retained packet, including the transported outgoing endpoint. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactCompositionInverse

open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width

open JainFirst.Unconditional.CompactCompositionError
  JainFirst.Unconditional.ContinuationBreakingFrames


open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
open JainFirst.Analysis JainFirst.Pairwise.GraphTrace
  JainFirst.Unconditional.CylindricalEndData.Selection

set_option maxHeartbeats 9600000
set_option synthInstance.maxHeartbeats 260000

open JainFirst.Unconditional.CompactCompositionFrames
open JainFirst.Unconditional.ContinuationWeight JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Pairwise.NativeSelectedContinuationFredholm
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
  JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Validation.OriginalCompactOutgoingUpper
  JainFirst.Pairwise.NativeSelectedContinuationSection

set_option maxHeartbeats 16000000
set_option synthInstance.maxSize 1200
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (edge : E) {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
    {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
    {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
    (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
    (p : HilbertParameters)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters}
    (P₀ : OrdinaryStageFamily G φ axes F aL)
local notation "small" => Fact.out (p := R < 1 / 8)

local notation "X" => graphBranes G φ JainFirst.Floer.V2.Label.vertex
local notation "Y" i:max => nativeTraceEndStageBrane hR small edge i

variable {δ : ℝ}
    (hSpec : CompactMemberSpectralWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)
    (hRate : CompactMemberRateWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)
    (hOrd : OrdinaryStageAllStagesAdmissible G φ P₀ δ)

def Endpoint (A : StripData (sphereProductForm (Dart E)))
    (low high : BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (L₀ L₁ : Set (Dart E → UnitSphere)) (δ : ℝ) : Prop :=
  Weights A low high L₀ L₁ δ ∧ Finite (HamiltonianChord A L₀ L₁)

include hOrd in
theorem ordinary_endpoint (s : Finset E) :
    Endpoint (P₀.data s) X (nativeStageBrane s) G.vertexConstraint (edgeStage s) δ := by
  refine ⟨⟨fun g ↦ ?_,?_⟩,chordFiniteness G φ axes F aL P₀ s⟩
  · exact ordinaryCompactSpectra_at_retainedWeight G φ P₀ hOrd s
      (ordinaryStage_is_base_or_height_of_chord G φ P₀ s g) g
  · intro K out t hExact l h i o hl hh u g hg
    exact ordinaryStage_endJetsAt G φ P₀ s hOrd out hExact hl hh u g hg

include hQ hSpec hRate in
theorem selected_endpoint (i : Finset E × Bool) :
    Endpoint (Q.data p i) X (Y i) G.vertexConstraint (Y i).support δ := by
  obtain ⟨gap,hg⟩ := hSpec p
  refine ⟨⟨fun g ↦ ⟨_,(hg i g).1,(hg i g).2.1⟩,?_⟩,selectedCompact_chords_finite G φ edge hQ p i⟩
  intro K out t hExact l h j o hl hh u g hEnd
  exact selectedCompact_endJetsAt G φ edge hRate p i out hExact hl hh u g hEnd

include hOrd in
theorem image_endpoint (s : Finset E) :
    Endpoint (imageDatum G φ edge hR P₀ s) X (Y (insert edge s,true))
      G.vertexConstraint (Y (insert edge s,true)).support δ := by
  obtain ⟨hs,hj⟩ := outgoing_upper_spectra_and_jets G φ hR small edge s P₀ hOrd
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro g
    obtain ⟨_,_,gap,hg,_,h⟩ := hs g
    exact ⟨gap,hg,h⟩
  · intro K out t hExact l h i o hl hh u g hg
    exact hj out hExact hl hh u g hg
  · let _ : Finite (mixedStageChord G (P₀.data (insert edge s)) (insert edge s)) :=
      chordFiniteness G φ axes F aL P₀ (insert edge s)
    choose f hf _ using hs
    refine Finite.of_injective f ?_
    intro x y he
    apply Subtype.ext
    ext1 t
    rw [hf x t,hf y t,he]


end JainFirst.Unconditional.CompactCompositionInverse
