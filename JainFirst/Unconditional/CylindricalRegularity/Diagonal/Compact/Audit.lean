module

public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.Companion
public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.Symbol

/-!
# Audit of packages S1, S2 and the assembly of S (agent `ds1`)

Enforced three-axiom guards on every public theorem of `Compact/Companion.lean` (S1), `Compact/SymbolFrame.lean` and
`Compact/Symbol.lean` (S2). The assembly `SameFibreSplit D` is `ds3`'s `Planes.sameFibreSplit`
(`Diagonal/Planes/SameFibreSplit.lean`), built from `exists_compactCompanion` and `centreSymbol_sameFibre_ae`.
-/

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.matrixProj_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.matrixProj_apply

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.iK_projC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.iK_projC

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.compactFeatures_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.compactFeatures_eq

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.compactFeatures_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.compactFeatures_bound

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.features_bound_of_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.features_bound_of_section

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.exists_compactSection_of_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.exists_compactSection_of_map

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.exists_compactCompanion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.exists_compactCompanion

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.tube_readout_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.tube_readout_centre

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.section_timedValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.section_timedValue

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.section_fiberDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.section_fiberDerivative

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.section_ambientZerothResidual_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.section_ambientZerothResidual_eq

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.embedW_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.embedW_apply

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.projV_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.projV_apply

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.blockMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.blockMap_apply

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.mfderiv_iK_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.mfderiv_iK_apply

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.mfderiv_iM_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.mfderiv_iM_apply

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.mfderiv_iM_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.mfderiv_iM_compact

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.mfderiv_iM_embed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.mfderiv_iM_embed

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.productNearFibre_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.productNearFibre_apply

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.coordL_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.coordL_apply

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.comparisonReadout_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.comparisonReadout_eq

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.comparisonReadout_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.comparisonReadout_hasFDerivAt

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.comparisonReadout_fderiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.comparisonReadout_fderiv_apply

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.comparisonResidual_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.comparisonResidual_eq

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.exists_compactResidual_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.exists_compactResidual_factor

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.frame_compactPrincipal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.frame_compactPrincipal

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.centreSymbol_sameFibre_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.centreSymbol_sameFibre_ae
