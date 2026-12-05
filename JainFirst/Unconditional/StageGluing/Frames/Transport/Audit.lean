module

public import JainFirst.Unconditional.StageGluing.Frames.Transport.Main
public import JainFirst.Unconditional.StageGluing.Frames.Assembly

/-!
# Audit of package N0b (`Frames/Transport/`)

Enforced axiom checks for every theorem of the `Transport` modules (only the three standard
axioms), and the package statement `SplicedPreglueFrames G φ` with no further hypothesis.
-/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.StageGluing.Frames.Transport

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.frameMatrix_transpose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.frameMatrix_transpose

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.cross_mulVec_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.cross_mulVec_mulVec

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.transpose_mul_self_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.transpose_mul_self_of_mem

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.mul_transpose_self_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.mul_transpose_self_of_mem

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.adjugate_eq_transpose_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.adjugate_eq_transpose_of_mem

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.cross_mulVec_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.cross_mulVec_of_mem

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.transpose_mem_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.transpose_mem_of_mem

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.mulVec_dotProduct_mulVec_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.mulVec_dotProduct_mulVec_of_mem

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.frameMatrix_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.frameMatrix_mem

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.frameMatrix_mul_transpose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.frameMatrix_mul_transpose

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.frameMatrix_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.frameMatrix_mulVec

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.frameMatrix_mulVec_mul_transpose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.frameMatrix_mulVec_mul_transpose

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.frameMatrix_transpose_mulVec_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.frameMatrix_transpose_mulVec_self

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.frameMatrix_mulVec_e₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.frameMatrix_mulVec_e₀

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.dotProduct_self_nonneg'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.dotProduct_self_nonneg'

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.unitNormalize_dotProduct_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.unitNormalize_dotProduct_self

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.unitNormalize_of_dotProduct_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.unitNormalize_of_dotProduct_self

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.dotProduct_unitNormalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.dotProduct_unitNormalize

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.exists_unit_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.exists_unit_orthogonal

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.norm_le_three_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.norm_le_three_of_mem

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.norm_le_one_of_dotProduct_self_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.norm_le_one_of_dotProduct_self_le

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.contDiff_frameMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.contDiff_frameMatrix

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.contDiff_spliceMix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.contDiff_spliceMix

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.contDiff_spliceBlend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.contDiff_spliceBlend

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.continuous_spliceBlend_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.continuous_spliceBlend_dot

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.isOpen_spliceOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.isOpen_spliceOpen

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.contDiffOn_unitNormalize_spliceBlend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.contDiffOn_unitNormalize_spliceBlend

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.contDiffOn_spliceFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.contDiffOn_spliceFrame

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.differentiableAt_spliceFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.differentiableAt_spliceFrame

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.dotProduct_spliceBlend_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.dotProduct_spliceBlend_self

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.spliceFrame_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.spliceFrame_mem

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.spliceFrame_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.spliceFrame_mulVec

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.spliceBlend_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.spliceBlend_left

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.spliceBlend_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.spliceBlend_right

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.spliceFrame_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.spliceFrame_left

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.spliceFrame_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.spliceFrame_right

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.exists_spliceFrame_fderiv_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.exists_spliceFrame_fderiv_bound

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.exists_splice_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.exists_splice_window

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.rawPt_dotProduct_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.rawPt_dotProduct_self

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.norm_rawPt_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.norm_rawPt_sub_le

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.norm_rawPt_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.norm_rawPt_le_one

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.stripParameter_strictMono'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.stripParameter_strictMono'

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.stripParameter_val_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.stripParameter_val_le

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.chordInterval_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.chordInterval_cases

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.stripParameter_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.stripParameter_zero

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.chordParameter_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.chordParameter_val

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.chordParameter_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.chordParameter_half

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.chordInterval_window_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.chordInterval_window_cases

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.stripParameter_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.stripParameter_gap

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.continuous_spliceCutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.continuous_spliceCutoff

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.spliceCutoff_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.spliceCutoff_mem

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.spliceCutoff_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.spliceCutoff_eq_zero

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.spliceCutoff_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.spliceCutoff_eq_one

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.contDiff_spliceCutoff_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.contDiff_spliceCutoff_strip

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.exists_spliceCutoff_fderiv_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.exists_spliceCutoff_fderiv_bound

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.matrix_finish_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.matrix_finish_eq

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.matrix_start_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.matrix_start_eq

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.exists_left_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.exists_left_threshold

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.exists_right_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.exists_right_threshold

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.exists_pairRotation_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.exists_pairRotation_near

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.mulVecCLM_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.mulVecCLM_apply

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.norm_mulVecCLM_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.norm_mulVecCLM_le

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.endLeft_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.endLeft_mem

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.endRight_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.endRight_mem

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.endLeft_transpose_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.endLeft_transpose_mulVec

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.endRight_transpose_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.endRight_transpose_mulVec

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.endLeft_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.endLeft_finish

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.endRight_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.endRight_start

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.input_eq_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.input_eq_left

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.input_eq_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.input_eq_right

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.leftRot_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.leftRot_mem

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.rightRot_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.rightRot_mem

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.matrixFun_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.matrixFun_left

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.matrixFun_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.matrixFun_right

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.blend_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.blend_left

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.blend_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.blend_right

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.continuous_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.continuous_input

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.input_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.input_strip

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.contDiffOn_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.contDiffOn_translate

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.contDiffOn_inputStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.contDiffOn_inputStrip

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.input_mem_spliceOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.input_mem_spliceOpen

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.continuous_matrixFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.continuous_matrixFun

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.smooth_matrixFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.smooth_matrixFun

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.tailFormula_matrixFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.tailFormula_matrixFun

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.transport_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.SpliceData.transport_matrix

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.stripMap_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.stripMap_param

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.exists_window_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.exists_window_control

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.uniqueDiffOn_closedStrip'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.uniqueDiffOn_closedStrip'

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.hasFDerivWithinAt_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.hasFDerivWithinAt_translate

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.norm_mulRightCLM_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.norm_mulRightCLM_le

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.norm_input_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.norm_input_le

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.exists_matrixFun_fderiv_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.exists_matrixFun_fderiv_bound

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.norm_le_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.norm_le_basis

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.norm_snd_fst_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.norm_snd_fst_le

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.norm_snd_snd_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.norm_snd_snd_le

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.contDiffOn_rawMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.contDiffOn_rawMap

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.fderivWithin_featureMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.fderivWithin_featureMap

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.norm_rawMap_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.norm_rawMap_le

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.norm_stripMap_matrixMap_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.norm_stripMap_matrixMap_le

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.norm_jetAt_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.norm_jetAt_le

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.norm_jet_slot₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.norm_jet_slot₁

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.norm_jet_slot₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.norm_jet_slot₂

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.norm_fderivWithin_raw_le_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.norm_fderivWithin_raw_le_jet

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.norm_fderivWithin_matrix_le_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.norm_fderivWithin_matrix_le_jet

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.orthoVec_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.orthoVec_spec

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.straightened_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.straightened_finish

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.straightened_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.straightened_start

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.spliceFixedAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.spliceFixedAt

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.preglue_column_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.preglue_column_left

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.preglue_column_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.preglue_column_right

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.spliceCoord_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.spliceCoord_left

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.spliceCoord_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.spliceCoord_right

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.spliceCoord_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.spliceCoord_smooth

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.norm_fderivWithin_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.norm_fderivWithin_apply_le

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.norm_fderivWithin_pi_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.norm_fderivWithin_pi_le

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.splicedTransport_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.splicedTransport_matrix

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.norm_fderivWithin_rawMap_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.norm_fderivWithin_rawMap_le

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.norm_fderivWithin_fixed_matrix_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.norm_fderivWithin_fixed_matrix_le

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.exists_splicedTransport_jet_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.exists_splicedTransport_jet_bound

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.eventually_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.eventually_window

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.splicedPreglueFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.Transport.splicedPreglueFrames

/-- Package N0b with no further hypothesis. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : SplicedPreglueFrames G φ :=
  splicedPreglueFrames G φ

/-- With N0b proved, N0a and the section package give the open action. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (hNeck : UniformPreglueNeckControl G φ) (hFixed : FixedStripFrames G φ)
    (hSections : Nonlinear.UniformFramedCoefficientSections G φ) :
    Nonlinear.FramedRestoredPreglueExists G φ :=
  framedRestoredPreglueExists_of_framePackages G φ hNeck hFixed (splicedPreglueFrames G φ)
    hSections

end JainFirst.Unconditional.StageGluing.Frames.Transport
