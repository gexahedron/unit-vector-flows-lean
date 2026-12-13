module

public import JainFirst.Validation.OriginalCompactPaperComposition
public import JainFirst.Unconditional.CompactEndFrames.Paper
public import JainFirst.Unconditional.CompactEndPhase.Pullback
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral

/-! Physical phases of the original compact based comparisons. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CompactEndPhase
open JainFirst.Unconditional.CompactEndResidual
open JainFirst.Unconditional.CompactCompositionInverse

open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual
  JainFirst.Unconditional.CompactCompositionError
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
open JainFirst.Unconditional.CompactCompositionFrames
open JainFirst.Unconditional.ContinuationWeight JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Pairwise.NativeSelectedContinuationFredholm
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
  JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 1200
set_option maxRecDepth 4608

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
variable {δ : ℝ}

local notation "Rows" => paper_based_trips G φ edge hQ p P₀ stage RU IU RO IO IW RW
  bu bu' bo bo' bt bt' c


local notation "outerAt" => paper_based_outer G φ edge hQ p P₀ stage RU IU RO IO IW RW
  bu bu' bo bo' bt bt' c


open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option quotPrecheck false
local instance paperCompactPhaseFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "familyAt" j:max e:max => JainFirst.Unconditional.CompactEndFrames.Family (outerAt j) e δ

/-- Each retained choice has a normalized test which acts on the same source
for the whole positive interval. There is no change of the autonomous representative. -/
theorem paper_compact_end_phase (W : NativeCylindricalTestWindow hR)
    (hWeight : OriginalPacketCylindricalWeight hQ W axes F aL δ)
    (j : Fin 3) (e : Breaking (Rows j)) (hu : e.orbit.Nonstationary) :
    Nonempty (familyAt j e) ∧
    ∀ A : familyAt j e, ∃ P : FixedTest A, ∃ η > (0:ℝ),
      ∀ L : ℝ, ∀ hL : P.neck ≤ L,
        P.functional hWeight.1.1.1.le L hL ≠ 0 ∧
        ∀ σ ∈ Ioo (-η) η, 0 < e.length + σ ∧ σ ∈ Ioo (-1 : ℝ) 1 ∧
          ∀ x ∈ (A.equation L (P.start_le.trans hL)).tube.region,
            P.reference.phase (shiftedPhysicalMap (e.phaseShift L)
              ((A.equation L (P.start_le.trans hL)).tube.map x)) =
              P.functional hWeight.1.1.1.le L hL x := by
  refine ⟨JainFirst.Unconditional.CompactEndFrames.paper_compact_end_frames
    G φ edge hQ p P₀ stage RU IU RO IO IW RW bu bu' bo bo' bt bt' c W hWeight j e,?_⟩
  intro A
  obtain ⟨P⟩ := fixed_test A hu
  obtain ⟨η,hη,hint⟩ := JainFirst.Unconditional.CompactEndFrames.Family.interior e
  exact ⟨P,η,hη,fun L hL ↦ ⟨P.nonzero hWeight.1.1.1.le L hL,fun σ hσ ↦
    ⟨(hint σ hσ).1,(hint σ hσ).2,fun x hx ↦ (P.pullback hWeight.1.1.1.le L hL x hx).2⟩⟩⟩

end JainFirst.Unconditional.CompactEndPhase
