module
public import JainFirst.Unconditional.CompactEndInverse.Rows

public import JainFirst.Validation.OriginalCompactPaperComposition
public import JainFirst.Unconditional.CompactEndFrames.Paper
public import JainFirst.Unconditional.CompactEndPhase.Paper
public import JainFirst.Unconditional.CompactEndInverse.Inverse
public import JainFirst.Unconditional.CompactEndInverse.Common
public import JainFirst.Validation.OriginalCompactPaperRegularParameter
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactSpheres
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactTorus
import Mathlib.Tactic.FinCases
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral

/-! A single inverse bound for the original compact end-breaking comparisons. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CompactEndInverse
open JainFirst.Unconditional.CompactEndPhase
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



open JainFirst.Unconditional.RelativeIdentityRegularity
  JainFirst.Unconditional.RelativeParameterRegularity
  JainFirst.Unconditional.RelativeHomotopyChartCover
  JainFirst.Native.StripAnalysis JainFirst.NativeInterface
  JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.StageRegularity
  JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.NativeCylindricalGraph

set_option quotPrecheck false
local instance paperCompactEndInverseFinalFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "familyAt" j:max e:max => JainFirst.Unconditional.CompactEndFrames.Family (outerAt j) e δ
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "s₁" => insert edge stage.val
local notation "X" => graphBranes G φ JainFirst.Floer.V2.Label.vertex
local notation "Y₀" => nativeTraceEndStageBrane hR small edge (endIndex edge stage.val 0)
local notation "Y₁" => nativeTraceEndStageBrane hR small edge (stage.val,false)
local notation "Y₂" => nativeTraceEndStageBrane hR small edge (s₁,false)


/-- Retain all the chosen representatives, frames and tests. The same threshold works
for both signs and all three based rows, with any multiplicities. -/
theorem paper_compact_end_inverse
    (W : NativeCylindricalTestWindow hR)
    (hWeight : OriginalPacketCylindricalWeight hQ W axes F aL δ)
    (hEnd : EndTupleRegular G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q p δ)
    {rate : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    (hw : StageWeight G φ P₀ δ) (hReg : AllStripsRegular G φ P₀ hw)
    (hU : CompactFibreRegular X Y₂ RW IW bt' bt δ G.vertexConstraint (Y₂).support c.1)
    (hO : CompactFibreRegular X Y₀ RO IO bo bo' δ G.vertexConstraint (Y₀).support c.2.1)
    (hT : CompactFibreRegular X (nativeStageBrane stage.val) IU RU bu' bu δ
      G.vertexConstraint (edgeStage stage.val) c.2.2)
    {ι : Type} [Finite ι] (e : ι → Σ j, Breaking (Rows j))
    (hn : ∀ k, (e k).2.orbit.Nonstationary)
    (hi : ∀ k, MemberIndex (e k).2 (-1)) (ho : ∀ k, OrbitIndex (e k).2 1)
    (A : ∀ k, familyAt (e k).1 (e k).2) (P : ∀ k, FixedTest (A k)) :
    ∃ B > (0:ℝ), ∀ᶠ L in atTop, ∀ k, Holds (P k) hWeight.1.1.1.le B L := by
  let _ : Nonempty (Dart E) := ⟨(edge,false)⟩
  have he := paper_supplied G φ edge hQ p P₀ stage RU IU RO IO IW RW
    bu bu' bo bo' bt bt' c W hWeight
  have hf := paper_regular_fibres G φ edge hQ p P₀ stage RU IU RO IO IW RW
    bu bu' bo bo' bt bt' c hU hO hT
  have hr := paper_regular_orbits G φ edge hQ p P₀ stage RU IU RO IO IW RW
    bu bu' bo bo' bt bt' c hWeight.2.2.2.1 hEnd hPacket hw hReg
  refine finite_common_bound (fun k ↦ Holds (P k) hWeight.1.1.1.le)
    (fun k _ _ _ h ↦ holds_mono (P k) h) fun k ↦ ?_
  have h := he (e k).1
  exact compact_end_inverse (P k) h.1 h.2.1 hWeight.1.1.1.le h.2.2.1.1
    (hf _) (hr _ (e k).2) (hn k) (hi k) (ho k)

end JainFirst.Unconditional.CompactEndInverse
