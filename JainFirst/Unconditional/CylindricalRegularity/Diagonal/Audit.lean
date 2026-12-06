module

public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Assembly

/-!
# Audit of the diagonal split transfer survey (`dst`)

Enforced three-axiom guards for every theorem of `Packages.lean` and `Assembly.lean`. The packages `SameFibreSplit`,
`EndFrameTransport`, the joint Fredholm windows and the correspondences remain open obligations (statements in
`Interfaces.lean`); the assemblies show that nothing else is needed.
-/

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.isFredholm_compact_of_binary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.isFredholm_compact_of_binary

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.exists_crossing_planarCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.exists_crossing_planarCap

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.norm_mfderiv_compactProductInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.norm_mfderiv_compactProductInclusion

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.compact_surjective_of_actualStripStateRegular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.compact_surjective_of_actualStripStateRegular

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.splitDiagonalTransfer_of_sameFibreSplit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.splitDiagonalTransfer_of_sameFibreSplit

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.endsDiagonalTransfer_of_packages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.endsDiagonalTransfer_of_packages

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.memberDiagonalTransfer_of_packages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.memberDiagonalTransfer_of_packages

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.diagonalTransfer_of_packages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.diagonalTransfer_of_packages

namespace JainFirst.Unconditional.CylindricalRegularity.Diagonal

open scoped Manifold ContDiff
open JainFirst.Pairwise JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.GraphTrace

/-- The general form follows from the same-fibre split alone (no other hypothesis). -/
example (D : Type) [Fintype D] (hS : SameFibreSplit D (I₀ := 𝓘(ℝ, ℝ)) (I₁ := 𝓘(ℝ, ℝ)) (I₂ := 𝓘(ℝ, ℝ))
    (N₀ := ℝ) (N₁ := ℝ) (N₂ := ℝ)) :
    SplitDiagonalTransfer D (I₀ := 𝓘(ℝ, ℝ)) (I₁ := 𝓘(ℝ, ℝ)) (I₂ := 𝓘(ℝ, ℝ)) (N₀ := ℝ) (N₁ := ℝ) (N₂ := ℝ) :=
  splitDiagonalTransfer_of_sameFibreSplit D hS

end JainFirst.Unconditional.CylindricalRegularity.Diagonal
