module

public import JainFirst.Unconditional.CrossBlock.Energy.RetainedMemberEnergyIndexCore
public import JainFirst.Pairwise.NativeCylindricalFactorContracts
public import JainFirst.Pairwise.CylindricalGraphFredholmTransversality
public import JainFirst.Unconditional.CylindricalAlignedMembers.FredholmStatements

/-!
# The chain energy–index identity on every retained cylindrical member

Blueprint action `cross-block-bubbles--relative-chain-energy-index` ("Compute the actual cylindrical chain
energy-index difference"); manuscript `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, §3, equation
`eq:fixed-index-energy`, used for the cross-block entries in §3.1.

For the retained member `retainedData hQ W p s b`, its literal lower embedding on either original test profile of
the buffered window and its literal upper embedding `upperEmbedding edge hR s`, EVERY selection of the section
families of its actual strips satisfies `RelativeChainEnergyIndex`: the original source energy minus the total
matched-chain energy is `π` times the difference of the full native indices.

An assembly of compiled theorems; no new mathematics. `retainedData_relativeChainEnergyIndex_of_profile` is applied
with

* the lower factor calibration `movedLower_existingFactorMaslovArea` on the original moved vertex brane,
* the remaining factor calibration `remaining_existingFactorMaslovArea` on the original remaining stage,
* the tangent transversality of the two literal embeddings, `retained_outgoing_tangent_isCompl` and
  `retained_incoming_tangent_isCompl` (the latter for `edge ∉ s`), from the retained end-family endpoints
  `retained_seed_endpoints hQ`.

The conclusions are exactly the hypothesis `hEI` of `retainedData_outgoing_indexOneQuotient_finite` and
`retainedData_incoming_indexOneQuotient_finite` (`NativeCylindricalRigidAligned`).
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 8500000
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 16
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

namespace JainFirst.Unconditional.CrossBlock.RetainedMember

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
  JainFirst.NativeInterface.V2 JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.CylindricalGraphFredholm JainFirst.Pairwise.NativeCylindricalFactor
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.CrossBlock

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)

local notation "RD" => RemainingDart edge
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "P" => originalHeightData hRef upper hUpper a
local notation "A" => retainedData hQ W p s b

local instance retainedMemberExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance retainedMemberTraceChart : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance retainedMemberTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- **The chain energy–index identity on every retained outgoing member.** For every `p s b`, every window
`r η` and EVERY selection of the section families of the actual strips of `retainedData hQ W p s b` with its
literal outgoing lower embedding and literal upper embedding, `RelativeChainEnergyIndex` holds. This is the
hypothesis `hEI` of `retainedData_outgoing_indexOneQuotient_finite`. -/
theorem retainedData_outgoing_relativeChainEnergyIndex {r η : ℝ}
    (selection : MixedStageCobordismRelativeUniformFamilySelection RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) A r η) :
    RelativeChainEnergyIndex RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) selection := by
  intro input output u c
  exact retainedData_relativeChainEnergyIndex_of_profile hQ W s p b
    (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1))
    (movedLower_existingFactorMaslovArea G φ edge (P (∅, false)))
    (remaining_existingFactorMaslovArea G φ edge s)
    (fun x y hxy ↦ retained_outgoing_tangent_isCompl G φ edge hR WB hRef upper hUpper a
      (retained_seed_endpoints hQ) s x y hxy)
    selection u c

/-- **The chain energy–index identity on every retained incoming member** of a stage with `edge ∉ s`
(including `s = ∅`). For every `p b`, every window `r η` and EVERY selection on the literal incoming lower
embedding and the literal upper embedding, `RelativeChainEnergyIndex` holds. This is the hypothesis `hEI` of
`retainedData_incoming_indexOneQuotient_finite`. -/
theorem retainedData_incoming_relativeChainEnergyIndex (he : edge ∉ s) {r η : ℝ}
    (selection : MixedStageCobordismRelativeUniformFamilySelection RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) A r η) :
    RelativeChainEnergyIndex RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) selection := by
  intro input output u c
  exact retainedData_relativeChainEnergyIndex_of_profile hQ W s p b
    (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2))
    (movedLower_existingFactorMaslovArea G φ edge (P (∅, false)))
    (remaining_existingFactorMaslovArea G φ edge s)
    (fun x y hxy ↦ retained_incoming_tangent_isCompl G φ edge hR WB hRef upper hUpper a
      (retained_seed_endpoints hQ) s he x y hxy)
    selection u c

end JainFirst.Unconditional.CrossBlock.RetainedMember
