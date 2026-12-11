module

public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Algebra
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.TwoPatch
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Uniform
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Splice
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Finite

/-! Named axiom guards for all source-declared public heads in this contribution.
`AuditScan` additionally checks every actual-origin declaration, including private
and compiler-generated constants, with complete public types and definition bodies.
This audit certifies the conditional operator theorems; it does not close the
native continuation action. -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingSlicedInverse.exists_quantitative_finitePhaseSliceInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingSlicedInverse.exists_quantitative_finitePhaseSliceInverse

/-- info: 'JainFirst.Unconditional.ContinuationBreakingSlicedInverse.exists_quantitative_onePhaseSliceInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingSlicedInverse.exists_quantitative_onePhaseSliceInverse

/-- info: 'JainFirst.Unconditional.ContinuationBreakingSlicedInverse.kernel_cut_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingSlicedInverse.kernel_cut_injective

/-- info: 'JainFirst.Unconditional.ContinuationBreakingSlicedInverse.kernel_finite_finrank_le_local_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingSlicedInverse.kernel_finite_finrank_le_local_sum

/-- info: 'JainFirst.Unconditional.ContinuationBreakingSlicedInverse.kernel_finite_finrank_le_one_of_single_local_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingSlicedInverse.kernel_finite_finrank_le_one_of_single_local_direction

/-- info: 'JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ker_smul_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ker_smul_phase

/-- info: 'JainFirst.Unconditional.ContinuationBreakingSlicedInverse.isInvertible_prod_of_scaled_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingSlicedInverse.isInvertible_prod_of_scaled_phase

/-- info: 'JainFirst.Unconditional.ContinuationBreakingSlicedInverse.exists_onePhaseInverse_of_approximate_splice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingSlicedInverse.exists_onePhaseInverse_of_approximate_splice

/-- info: 'JainFirst.Unconditional.ContinuationBreakingSlicedInverse.exists_uniform_onePhaseInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingSlicedInverse.exists_uniform_onePhaseInverse

/-- info: 'JainFirst.Unconditional.ContinuationBreakingSlicedInverse.finiteSplice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingSlicedInverse.finiteSplice

/-- info: 'JainFirst.Unconditional.ContinuationBreakingSlicedInverse.norm_finiteSplice_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingSlicedInverse.norm_finiteSplice_le

/-- info: 'JainFirst.Unconditional.ContinuationBreakingSlicedInverse.finiteSplice_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingSlicedInverse.finiteSplice_defect

/-- info: 'JainFirst.Unconditional.ContinuationBreakingSlicedInverse.norm_finiteSplice_defect_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingSlicedInverse.norm_finiteSplice_defect_le

/-- info: 'JainFirst.Unconditional.ContinuationBreakingSlicedInverse.exists_onePhaseInverse_of_component_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingSlicedInverse.exists_onePhaseInverse_of_component_cuts

/-- info: 'JainFirst.Unconditional.ContinuationBreakingSlicedInverse.exists_common_onePhaseInverse_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingSlicedInverse.exists_common_onePhaseInverse_of_finite
