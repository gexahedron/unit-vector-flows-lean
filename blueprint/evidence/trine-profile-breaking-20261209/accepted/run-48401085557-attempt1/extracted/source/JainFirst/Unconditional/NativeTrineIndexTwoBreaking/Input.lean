module

public import JainFirst.Pairwise.NativeBaseStageLimitingIndexLocal
public import JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov

/-!
# Fixed original inputs to local-S index-two breaking

This input contains only the original local packet, its same positive weight,
its retained actual index system, relative-chain law and full-strip regularity.
No datum, parameter, weight, strip, profile or subsequence is selected here.
The common initial ordinary selection supplies these exact fields together.

The breaking proof is recovered from source
`46f2574f762ab1a9e8383428955e9bc66b640f3f` (7 December 2026), replacing only
that historical proof's absent selection record by its actual local inputs.
The earlier selection and build history remain preserved in Git.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.NativeTrineIndexTwoBreaking

open Floer Floer.V4 NativeInterface.V2 _root_.JainFirst.Pairwise TrineAmbient
open NativeBaseStage NativeBaseStageLimiting NativeBaseStageRelativeEnergyMaslov

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance retainedInputExponentFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The fixed original local datum and complete packet used throughout the
same-profile breaking proof. This record supplies only upstream data and
operator facts, and assumes no selected-profile convergence, index sum,
breaking, energy conservation or quotient-isolation conclusion. -/
structure RetainedInput (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) where
  family : TrineKleinHilbertHeightFamily ε
  parameter : JainFirst.Analysis.HilbertParameters
  rate : ℝ
  rate_pos : 0 < rate
  weight : ℝ
  weight_pos : 0 < weight
  packet : OriginalLocalPacket ε hε hπ rate weight family parameter
  localSystem : LocalIndexSystem (family.data parameter) weight
  relative : LocalRelativeChainEnergyIndexAt (family.data parameter) weight
  gap : HamiltonianChord (family.data parameter) globalTrine globalEquators → ℝ
  acceptance : PairRegularityAcceptance (family.data parameter) ambientForm_nondegenerate
    (trineArcBrane false) (trineArcBrane true) 4 weight (chordFlow (family.data parameter) 0) gap
  offCenter : ∀ (input output : HamiltonianChord (family.data parameter) globalTrine globalEquators)
    (u : Strip (family.data parameter) input output),
    u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u weight)

end JainFirst.Unconditional.NativeTrineIndexTwoBreaking
