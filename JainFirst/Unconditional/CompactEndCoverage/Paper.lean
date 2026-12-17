module
public import JainFirst.Unconditional.CompactEndCoverage.Coverage
public import JainFirst.Unconditional.CompactEndInverse.Paper
public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Paper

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

/-! Coverage by the original correction tail at any retained compact end breaking. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CompactEndCoverage
open JainFirst.Unconditional.CompactEndInverse JainFirst.Unconditional.CompactHomotopyEquationPassage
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
local instance paperCompactEndCoverageFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "familyAt" j:max e:max => JainFirst.Unconditional.CompactEndFrames.Family (outerAt j) e δ
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "s₁" => insert edge stage.val
local notation "X" => graphBranes G φ JainFirst.Floer.V2.Label.vertex
local notation "Y₀" => nativeTraceEndStageBrane hR small edge (endIndex edge stage.val 0)
local notation "Y₁" => nativeTraceEndStageBrane hR small edge (stage.val,false)
local notation "Y₂" => nativeTraceEndStageBrane hR small edge (s₁,false)


/-- For either end of each based comparison, construct a correction tail
before quantifying over the original approaching sequences. -/
theorem paper_compact_end_coverage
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
    (j : Fin 3) (e : Breaking (Rows j)) (hn : e.orbit.Nonstationary)
    (hi : MemberIndex e (-1)) (ho : OrbitIndex e 1) :
    Nonempty (familyAt j e) ∧ ∀ A : familyAt j e,
      Nonempty (FixedTest A) ∧ ∀ P : FixedTest A, ∃ M > (0:ℝ),
        ∃ Q : Tail P hWeight.1.1.1.le M, Q.Covers := by
  refine ⟨JainFirst.Unconditional.CompactEndFrames.paper_compact_end_frames
    G φ edge hQ p P₀ stage RU IU RO IO IW RW bu bu' bo bo' bt bt' c W hWeight j e,?_⟩
  intro A
  refine ⟨fixed_test A hn,?_⟩
  intro P
  obtain ⟨M,hM,H⟩ := paper_compact_end_inverse G φ edge hQ p P₀ stage RU IU RO IO IW RW
    bu bu' bo bo' bt bt' c W hWeight hEnd hPacket hw hReg hU hO hT
    (fun _ : Unit ↦ ⟨j,e⟩) (fun _ ↦ hn) (fun _ ↦ hi) (fun _ ↦ ho) (fun _ ↦ A) (fun _ ↦ P)
  have he := paper_supplied G φ edge hQ p P₀ stage RU IU RO IO IW RW
    bu bu' bo bo' bt bt' c W hWeight
  obtain ⟨d,hd,h₀,h₁,h₂⟩ := paper_compact_equation_passage G φ edge (hR := hR)
    (Q := Q) p P₀ stage RU IU RO IO IW RW bu bu' bo bo' bt bt' c
  have hp : ∀ k, AllPassages (Rows k).forward (Rows k).reverse
      (Rows k).bf (Rows k).br (Rows k).c (Rows k).lower (Rows k).upper d := by
    intro k
    fin_cases k
    · exact h₀
    · exact h₁
    · exact h₂
  exact ⟨M,hM,end_coverage hWeight.1.1.1.le P hd (hp j) (he j) hM
    (H.mono fun _ hl ↦ hl ())⟩

end JainFirst.Unconditional.CompactEndCoverage
