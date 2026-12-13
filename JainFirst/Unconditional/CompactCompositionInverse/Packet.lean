module

public import JainFirst.Unconditional.CompactCompositionInverse.Endpoints

/-! Read the two actual endpoint certificates on each based round trip. -/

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
    (stage : {s : Finset E // edge ∉ s})
    (RU : CompactContinuationFamily (E := E)
      (Q.data p (endIndex edge stage.val 1)) (P₀.data stage.val))
    (IU : CompactContinuationFamily (E := E)
      (P₀.data stage.val) (Q.data p (endIndex edge stage.val 1)))
    (RO : CompactContinuationFamily (E := E)
      (Q.data p (endIndex edge stage.val 0)) (imageDatum G φ edge hR P₀ stage.val))
    (IO : CompactContinuationFamily (E := E)
      (imageDatum G φ edge hR P₀ stage.val) (Q.data p (endIndex edge stage.val 0)))
    (IW : CompactContinuationFamily (E := E)
      (P₀.data (insert edge stage.val)) (Q.data p (endIndex edge stage.val 2)))
    (RW : CompactContinuationFamily (E := E)
      (Q.data p (endIndex edge stage.val 2)) (P₀.data (insert edge stage.val)))
    (bu bu' bo bo' bt bt' : HilbertParameters)
    (c : HilbertParameters × HilbertParameters × HilbertParameters)
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "Y₀" => nativeTraceEndStageBrane hR small edge (endIndex edge stage.val 0)
local notation "Y₁" => nativeTraceEndStageBrane hR small edge (endIndex edge stage.val 1)
local notation "s₁" => insert edge stage.val


local notation "X" => graphBranes G φ JainFirst.Floer.V2.Label.vertex
local notation "Y" i:max => nativeTraceEndStageBrane hR small edge i

variable {δ : ℝ}
    (hSpec : CompactMemberSpectralWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)
    (hRate : CompactMemberRateWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)
    (hOrd : OrdinaryStageAllStagesAdmissible G φ P₀ δ)
local notation "Trips" => based_trips G φ edge hQ p P₀ stage RU IU RO IO IW RW
  bu bu' bo bo' bt bt' c
local notation "Y₂" => nativeTraceEndStageBrane hR small edge (endIndex edge stage.val 2)

def Supplied (M : RoundTrip E) (δ : ℝ) : Prop :=
  IsCompact M.lower ∧ IsCompact M.upper ∧
  Endpoint M.base M.transverse.low M.transverse.high M.lower M.upper δ ∧
  Endpoint M.middle M.transverse.low M.transverse.high M.lower M.upper δ

include hSpec hRate hOrd in
theorem paper_endpoints : ∀ j, Supplied (Trips j) δ := by
  have hc : IsCompact G.vertexConstraint := by
    rw [← JainFirst.Unconditional.ContinuationChordEnds.vertexBrane_support_eq
      (G := G) (φ := φ)]
    exact (graphBranes_valid G φ JainFirst.Floer.V2.Label.vertex).2.2
  have hs := selected_endpoint G φ edge hQ p hSpec hRate
  have ho := ordinary_endpoint G φ P₀ hOrd
  have hi := nativeTraceEndStageBrane_false_eq_nativeStageBrane edge hR small
  have he := compactIncoming_support_eq edge hR
  intro j
  fin_cases j
  · have hb : Endpoint (Q.data p (endIndex edge stage.val 1)) X (nativeStageBrane stage.val)
        G.vertexConstraint (Y₁).support δ := by
      have hb := hs (stage.val,false)
      rw [hi] at hb
      change Endpoint _ _ _ _ (nativeTraceEndStageBrane hR small edge (stage.val,false)).support _
      rw [hi]
      exact hb
    refine ⟨hc,(nativeTraceEndStageBrane_valid hR small edge (endIndex edge stage.val 1)).2.2,hb,?_⟩
    change Endpoint (P₀.data stage.val) X (nativeStageBrane stage.val) G.vertexConstraint
      (nativeTraceEndStageBrane hR small edge (stage.val,false)).support δ
    rw [he]
    exact ho stage.val
  · exact ⟨hc,(nativeTraceEndStageBrane_valid hR small edge (endIndex edge stage.val 0)).2.2,
      hs (endIndex edge stage.val 0),image_endpoint G φ edge (hR := hR) P₀ hOrd stage.val⟩
  · refine ⟨hc,?_,?_,?_⟩
    · change IsCompact (edgeStage s₁)
      rw [← nativeStageBrane_support]
      exact (nativeStageBrane_valid s₁).2.2
    · change Endpoint (P₀.data s₁) X (nativeTraceEndStageBrane hR small edge (s₁,false))
        G.vertexConstraint (edgeStage s₁) δ
      rw [hi]
      exact ho s₁
    · have h := hs (s₁,false)
      rw [he] at h
      exact h


end JainFirst.Unconditional.CompactCompositionInverse
