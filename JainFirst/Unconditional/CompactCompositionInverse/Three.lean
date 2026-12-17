module

public import JainFirst.Unconditional.CompactCompositionInverse.Packet

/-! Simultaneous selection at the original six fixed members, before the relative perturbation. -/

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

/-- The diagonal selection is available even when all directions use a
single parameter. Individual parameters may also be chosen in the same set. -/
def Members (T : Fin 3 → RoundTrip E) (δ : ℝ) : Set HilbertParameters :=
  {z | ∀ j, RegularAt (T j) δ z z}

theorem members_residual [Nonempty (Dart E)] (T : Fin 3 → RoundTrip E)
    (h : ∀ j, Supplied (T j) δ) : Members T δ ∈ residual HilbertParameters := by
  change ∀ᶠ z in residual HilbertParameters, ∀ j, RegularAt (T j) δ z z
  refine eventually_all.mpr fun j ↦ ?_
  obtain ⟨h₀,h₁,⟨hb,hf⟩,hm,hg⟩ := h j
  let _ : Finite (T j).Outer := hf
  let _ : Finite (T j).Middle := hg
  exact (residual_regular (T j).transverse h₀ h₁ (T j).forward hm hb).and
    (residual_regular (T j).transverse h₀ h₁ (T j).reverse hb hm)

local notation "T₀" => based_trips G φ edge hQ p P₀ stage RU IU RO IO IW RW
  0 0 0 0 0 0 0

include hSpec hRate hOrd in
theorem six_members : Members T₀ δ ∈ residual HilbertParameters := by
  let _ : Nonempty (Dart E) := ⟨(edge,false)⟩
  exact members_residual _ (paper_endpoints G φ edge hQ p P₀ stage RU IU RO IO IW RW
    0 0 0 0 0 0 0 hSpec hRate hOrd)

include hSpec hRate hOrd in
/-- Uniform two-sided inverse in the original weighted spaces. The relative
tuple is arbitrary, so the tuple selected for parameter regularity is retained.
Finiteness is exactly that of the full rigid dependent products. -/
theorem selected_compact_composition_inverse (hδ : 0 < δ)
    (hu : bu ∈ Members T₀ δ) (hu' : bu' ∈ Members T₀ δ)
    (ho : bo ∈ Members T₀ δ) (ho' : bo' ∈ Members T₀ δ)
    (ht : bt ∈ Members T₀ δ) (ht' : bt' ∈ Members T₀ δ)
    [∀ j, Finite (Carrier (Trips j) δ)] (W : Selected Trips δ) :
    Uniform Trips δ W := by
  have he := paper_endpoints G φ edge hQ p P₀ stage RU IU RO IO IW RW
    bu bu' bo bo' bt bt' c hSpec hRate hOrd
  refine common_inverse _ hδ ?_ (fun j ↦ (he j).2.2.2.1) W
  intro j
  fin_cases j
  · exact ⟨(hu 0).1,(hu' 0).2⟩
  · exact ⟨(ho 1).1,(ho' 1).2⟩
  · exact ⟨(ht 2).1,(ht' 2).2⟩


end JainFirst.Unconditional.CompactCompositionInverse
