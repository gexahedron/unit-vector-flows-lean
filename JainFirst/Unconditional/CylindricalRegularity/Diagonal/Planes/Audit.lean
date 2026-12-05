module

public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.SameFibreSplit

/-!
# Audit of package S3 (agent `ds3`): planes of the product frame and the block reduction

Enforced three-axiom guards for every public declaration of `Planes/Conjugation.lean`, `Planes/TracePlanes.lean`,
`Planes/Reduction.lean`, `Planes/Assembly.lean` and `Planes/SameFibreSplit.lean`, an `example` showing that the
same-fibre split follows from the symbol identity S2 alone (S1 and S3 are proved), and `example`s showing that
`SameFibreSplit D` and `SplitDiagonalTransfer D` hold with no hypothesis (S2 = `ds1`'s `centreSymbol_sameFibre_ae`).
-/

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.stripJetOperator_fibreTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.stripJetOperator_fibreTransport

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.isFredholm_stripJetOperator_iff_of_fibreTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.isFredholm_stripJetOperator_iff_of_fibreTransport

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.surjective_stripJetOperator_iff_of_fibreTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.surjective_stripJetOperator_iff_of_fibreTransport

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.reassocSymbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.reassocSymbol

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.reassocSymbol_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.reassocSymbol_ae

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.reassoc_blockReduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.reassoc_blockReduction

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.prodAssocOfModels_symm_mfderivEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.prodAssocOfModels_symm_mfderivEquiv_apply

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.lowerEmbedding_frame_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.lowerEmbedding_frame_mem_iff

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.compactCentre_start_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.compactCentre_start_mem_range

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.compactCentre_finish_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.compactCentre_finish_mem_range

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.productFrame_tracePlanes_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.productFrame_tracePlanes_mem_iff

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.sameFibre_compactCentre_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.sameFibre_compactCentre_mem_range

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.sameFibre_planes_blockReduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.sameFibre_planes_blockReduction

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.sameFibreSplit_of_symbolIdentity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.sameFibreSplit_of_symbolIdentity

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.sameFibreSplit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.sameFibreSplit

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.splitDiagonalTransfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.splitDiagonalTransfer

namespace JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes

open scoped Manifold ContDiff

/-- The same-fibre split follows from the symbol identity S2 alone (no other hypothesis). -/
example (D : Type) [Fintype D]
    (hS2 : SameFibreSymbolIdentity D (I₀ := 𝓘(ℝ, ℝ)) (I₁ := 𝓘(ℝ, ℝ)) (I₂ := 𝓘(ℝ, ℝ))
      (N₀ := ℝ) (N₁ := ℝ) (N₂ := ℝ)) :
    SameFibreSplit D (I₀ := 𝓘(ℝ, ℝ)) (I₁ := 𝓘(ℝ, ℝ)) (I₂ := 𝓘(ℝ, ℝ)) (N₀ := ℝ) (N₁ := ℝ) (N₂ := ℝ) :=
  sameFibreSplit_of_symbolIdentity D hS2

/-- Package S (`SameFibreSplit D`, frozen in `Interfaces.lean`) holds with no hypothesis. -/
example (D : Type) [Fintype D] :
    SameFibreSplit D (I₀ := 𝓘(ℝ, ℝ)) (I₁ := 𝓘(ℝ, ℝ)) (I₂ := 𝓘(ℝ, ℝ)) (N₀ := ℝ) (N₁ := ℝ) (N₂ := ℝ) :=
  sameFibreSplit D

/-- The general reference-independent form of the action holds with no hypothesis. -/
example (D : Type) [Fintype D] :
    SplitDiagonalTransfer D (I₀ := 𝓘(ℝ, ℝ)) (I₁ := 𝓘(ℝ, ℝ)) (I₂ := 𝓘(ℝ, ℝ)) (N₀ := ℝ) (N₁ := ℝ) (N₂ := ℝ) :=
  splitDiagonalTransfer D

end JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes
