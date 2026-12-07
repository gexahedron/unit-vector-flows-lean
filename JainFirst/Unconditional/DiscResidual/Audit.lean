module

public import JainFirst.Unconditional.DiscResidual.Faces

/-!
# Audit of the disc-face residual (action `face-pregluing--disc-residual`, Agent B)

Every public theorem of `Tame.lean`, `Flow.lean`, `Pointwise.lean`, `Main.lean` and `Faces.lean`
depends only on the three standard axioms (enforced by `#guard_msgs`). The `example`s restate the
deliverables D2–D7 with exactly the hypotheses of the general setting: the setting of
`NativeDiscFacePreglueCompactification.lean`, `hω`, the holomorphicity `hd` of the attached disc
for the datum's structure frozen at the side time, `0 < ε ≤ 1` and `δ ≥ 0`.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscResidual.Audit

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.NativeDiscFacePreglue
  JainFirst.Unconditional.DiscResidual

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

section Statements

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {x : HamiltonianChord A L₀ L₁} {upper : Bool}

/-- (D1) The residual norm is the datum's own metric at the strip time of the point. -/
example (m : C(ChordInterval × ChordInterval, M)) (z : ℝ × ℝ) :
    residualNorm A m z = Real.sqrt (form.eval₂ (stripMap m z) (stripResidual A m z)
      (A.complexStructure.tangentEndomorphism (z.2, stripMap m z) (stripResidual A m z))) :=
  rfl

/-- (D2) Support. -/
example (hω : form.IsNondegenerate) (d : AttachedDisc x upper) (node : ℝ) {ε : ℝ}
    (hε : 0 < ε) {z : ℝ × ℝ} (hz : z ∈ Floer.openStrip) (hfar : 1 / 4 ≤ |z.1 - node|) :
    stripResidual A (compactifiedMap hω d node hε) z = 0 :=
  stripResidual_compactifiedMap_eq_zero_of_far hω d node hε hz hfar

/-- (D3) The pointwise bound, `C` chosen before the node and the scale. -/
example (hω : form.IsNondegenerate) (d : AttachedDisc x upper)
    (hd : d.disc.IsHolomorphic (A.complexStructure.freezeSmooth (sideTime upper))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 → ∀ z ∈ Floer.openStrip,
      residualNorm A (compactifiedMap hω d node hε) z ≤
        C * profile ε (sideCoordinate upper node z) :=
  exists_residualNorm_le_profile hω d hd

/-- (D4) The weighted fourth-power integral with rate `ε²`. -/
example (hω : form.IsNondegenerate) (d : AttachedDisc x upper)
    (hd : d.disc.IsHolomorphic (A.complexStructure.freezeSmooth (sideTime upper))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 → ∀ δ : ℝ, 0 ≤ δ →
      ∫⁻ z in Floer.openStrip,
          ENNReal.ofReal (Real.exp (δ * |z.1|) *
            residualNorm A (compactifiedMap hω d node hε) z) ^ 4 ≤
        ENNReal.ofReal ((C * Real.exp (δ * (|node| + 1 / 4))) ^ 4 * ε ^ 2) :=
  exists_weighted_lintegral_residual_le hω d hd

/-- (D4) The weighted `L⁴` norm tends to zero. -/
example (hω : form.IsNondegenerate) (d : AttachedDisc x upper)
    (hd : d.disc.IsHolomorphic (A.complexStructure.freezeSmooth (sideTime upper)))
    (node : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    Tendsto (fun ε ↦ weightedResidualL4 hω d node δ ε) (𝓝[>] 0) (𝓝 0) :=
  tendsto_weightedResidualL4 hω d hd node hδ

/-- (D5) Every representation is an element of `StripLp 4` of norm `O(√ε)`. -/
example (hω : form.IsNondegenerate) (d : AttachedDisc x upper)
    (hd : d.disc.IsHolomorphic (A.complexStructure.freezeSmooth (sideTime upper))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 → ∀ (δ B : ℝ), 0 ≤ δ → 0 ≤ B →
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ × ℝ → F),
        AEStronglyMeasurable f (volume.restrict Floer.openStrip) →
        (∀ᵐ z ∂(volume.restrict Floer.openStrip),
          ‖f z‖ ≤ B * Real.exp (δ * |z.1|) * residualNorm A (compactifiedMap hω d node hε) z) →
        ∃ g : StripLp (E := F) 4, (g : ℝ × ℝ → F) =ᵐ[volume.restrict Floer.openStrip] f ∧
          ‖g‖ ≤ B * C * Real.exp (δ * (|node| + 1 / 4)) * Real.sqrt ε :=
  exists_stripLp_of_le_residualNorm hω d hd

/-- (D6) One constant for a finite family. -/
example (hω : form.IsNondegenerate) {ι : Type} [Finite ι]
    (m : ι → HolomorphicAttachedDisc A L₀ L₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ι) (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 → ∀ z ∈ Floer.openStrip,
      residualNorm A (compactifiedMap hω (m i).disc node hε) z ≤
        C * profile ε (sideCoordinate (m i).side node z) :=
  exists_common_residualNorm_le_profile hω m

end Statements

/-! ### Axioms -/

/-- info: 'JainFirst.Unconditional.DiscResidual.tameBilin_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.tameBilin_self

/-- info: 'JainFirst.Unconditional.DiscResidual.tameNormSq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.tameNormSq_zero

/-- info: 'JainFirst.Unconditional.DiscResidual.tameNormSq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.tameNormSq_nonneg

/-- info: 'JainFirst.Unconditional.DiscResidual.tameNormSq_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.tameNormSq_pos

/-- info: 'JainFirst.Unconditional.DiscResidual.tameNormSq_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.tameNormSq_eq_zero_iff

/-- info: 'JainFirst.Unconditional.DiscResidual.tameNorm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.tameNorm_nonneg

/-- info: 'JainFirst.Unconditional.DiscResidual.tameNorm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.tameNorm_sq

/-- info: 'JainFirst.Unconditional.DiscResidual.tameNorm_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.tameNorm_zero

/-- info: 'JainFirst.Unconditional.DiscResidual.tameBilin_add_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.tameBilin_add_left

/-- info: 'JainFirst.Unconditional.DiscResidual.tameBilin_add_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.tameBilin_add_right

/-- info: 'JainFirst.Unconditional.DiscResidual.tameBilin_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.tameBilin_smul_left

/-- info: 'JainFirst.Unconditional.DiscResidual.tameBilin_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.tameBilin_smul_right

/-- info: 'JainFirst.Unconditional.DiscResidual.tameBilin_neg_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.tameBilin_neg_left

/-- info: 'JainFirst.Unconditional.DiscResidual.tameBilin_neg_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.tameBilin_neg_right

/-- info: 'JainFirst.Unconditional.DiscResidual.tameBilin_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.tameBilin_comm

/-- info: 'JainFirst.Unconditional.DiscResidual.tameNormSq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.tameNormSq_add

/-- info: 'JainFirst.Unconditional.DiscResidual.tameNormSq_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.tameNormSq_smul

/-- info: 'JainFirst.Unconditional.DiscResidual.tameNormSq_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.tameNormSq_neg

/-- info: 'JainFirst.Unconditional.DiscResidual.tameNorm_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.tameNorm_smul

/-- info: 'JainFirst.Unconditional.DiscResidual.tameNorm_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.tameNorm_neg

/-- info: 'JainFirst.Unconditional.DiscResidual.tameNormSq_J' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.tameNormSq_J

/-- info: 'JainFirst.Unconditional.DiscResidual.tameNorm_J' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.tameNorm_J

/-- info: 'JainFirst.Unconditional.DiscResidual.tameBilin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.tameBilin_le

/-- info: 'JainFirst.Unconditional.DiscResidual.tameNorm_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.tameNorm_add_le

/-- info: 'JainFirst.Unconditional.DiscResidual.tameNorm_le_of_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.tameNorm_le_of_sq_le

/-- info: 'JainFirst.Unconditional.DiscResidual.contMDiff_J_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.contMDiff_J_apply

/-- info: 'JainFirst.Unconditional.DiscResidual.contMDiff_tameBilin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.contMDiff_tameBilin

/-- info: 'JainFirst.Unconditional.DiscResidual.contMDiff_tameNormSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.contMDiff_tameNormSq

/-- info: 'JainFirst.Unconditional.DiscResidual.le_of_deriv2_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.le_of_deriv2_bound

/-- info: 'JainFirst.Unconditional.DiscResidual.flowDefect_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.flowDefect_smul

/-- info: 'JainFirst.Unconditional.DiscResidual.flowTransport_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.flowTransport_smul

/-- info: 'JainFirst.Unconditional.DiscResidual.flowDefectSq_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.flowDefectSq_smul

/-- info: 'JainFirst.Unconditional.DiscResidual.flowTransportSq_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.flowTransportSq_smul

/-- info: 'JainFirst.Unconditional.DiscResidual.flowDefectSq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.flowDefectSq_nonneg

/-- info: 'JainFirst.Unconditional.DiscResidual.flowTransportSq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.flowTransportSq_nonneg

/-- info: 'JainFirst.Unconditional.DiscResidual.flowDefect_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.flowDefect_self

/-- info: 'JainFirst.Unconditional.DiscResidual.flowDefectSq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.flowDefectSq_self

/-- info: 'JainFirst.Unconditional.DiscResidual.contMDiff_uncurry_chordFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.contMDiff_uncurry_chordFlow

/-- info: 'JainFirst.Unconditional.DiscResidual.contMDiff_flowTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.contMDiff_flowTransport

/-- info: 'JainFirst.Unconditional.DiscResidual.contMDiff_frozenJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.contMDiff_frozenJ

/-- info: 'JainFirst.Unconditional.DiscResidual.contMDiff_flowTransport_frozenJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.contMDiff_flowTransport_frozenJ

/-- info: 'JainFirst.Unconditional.DiscResidual.contMDiff_flowDefectSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.contMDiff_flowDefectSq

/-- info: 'JainFirst.Unconditional.DiscResidual.contMDiff_flowTransportSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.contMDiff_flowTransportSq

/-- info: 'JainFirst.Unconditional.DiscResidual.contDiff_flowDefectSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.contDiff_flowDefectSq

/-- info: 'JainFirst.Unconditional.DiscResidual.continuous_flowDefectSq_deriv2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.continuous_flowDefectSq_deriv2

/-- info: 'JainFirst.Unconditional.DiscResidual.exists_flowDefectSq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.exists_flowDefectSq_le

/-- info: 'JainFirst.Unconditional.DiscResidual.exists_flowTransportSq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.exists_flowTransportSq_le

/-- info: 'JainFirst.Unconditional.DiscResidual.uniqueMDiffOn_closedDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.uniqueMDiffOn_closedDisc

/-- info: 'JainFirst.Unconditional.DiscResidual.isCompact_discTangentImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.isCompact_discTangentImage

/-- info: 'JainFirst.Unconditional.DiscResidual.mem_discTangentImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.mem_discTangentImage

/-- info: 'JainFirst.Unconditional.DiscResidual.exists_disc_flowDefect_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.exists_disc_flowDefect_bound

/-- info: 'JainFirst.Unconditional.DiscResidual.exists_disc_flowTransport_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.exists_disc_flowTransport_bound

/-- info: 'JainFirst.Unconditional.DiscResidual.isOpen_openStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.isOpen_openStrip

/-- info: 'JainFirst.Unconditional.DiscResidual.openStrip_mem_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.openStrip_mem_nhds

/-- info: 'JainFirst.Unconditional.DiscResidual.closedStrip_mem_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.closedStrip_mem_nhds

/-- info: 'JainFirst.Unconditional.DiscResidual.norm_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.norm_mark

/-- info: 'JainFirst.Unconditional.DiscResidual.insertionPoint_mem_closedDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.insertionPoint_mem_closedDisc

/-- info: 'JainFirst.Unconditional.DiscResidual.insertionPoint_mem_openDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.insertionPoint_mem_openDisc

/-- info: 'JainFirst.Unconditional.DiscResidual.hasFDerivAt_insertionPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.hasFDerivAt_insertionPoint

/-- info: 'JainFirst.Unconditional.DiscResidual.insertionDeriv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.insertionDeriv_apply

/-- info: 'JainFirst.Unconditional.DiscResidual.norm_insertionDeriv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.norm_insertionDeriv_apply

/-- info: 'JainFirst.Unconditional.DiscResidual.hasMFDerivAt_markedDiscMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.hasMFDerivAt_markedDiscMap

/-- info: 'JainFirst.Unconditional.DiscResidual.mfderiv_markedDiscMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.mfderiv_markedDiscMap

/-- info: 'JainFirst.Unconditional.DiscResidual.mfderiv_chordFlow_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.mfderiv_chordFlow_time

/-- info: 'JainFirst.Unconditional.DiscResidual.mfderiv_physicalMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.mfderiv_physicalMap

/-- info: 'JainFirst.Unconditional.DiscResidual.stripResidual_compactifiedMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.stripResidual_compactifiedMap_eq

/-- info: 'JainFirst.Unconditional.DiscResidual.stripResidual_compactifiedMap_eq_insertion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.stripResidual_compactifiedMap_eq_insertion

/-- info: 'JainFirst.Unconditional.DiscResidual.stripMap_compactifiedMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.stripMap_compactifiedMap_eq

/-- info: 'JainFirst.Unconditional.DiscResidual.tameNorm_congr_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.tameNorm_congr_base

/-- info: 'JainFirst.Unconditional.DiscResidual.stripResidual_compactifiedMap_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.stripResidual_compactifiedMap_eq_zero

/-- info: 'JainFirst.Unconditional.DiscResidual.stripResidual_compactifiedMap_eq_zero_of_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.stripResidual_compactifiedMap_eq_zero_of_far

/-- info: 'JainFirst.Unconditional.DiscResidual.freezeSmooth_apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.freezeSmooth_apply_eq

/-- info: 'JainFirst.Unconditional.DiscResidual.mfderivWithin_I_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.mfderivWithin_I_mul

/-- info: 'JainFirst.Unconditional.DiscResidual.exists_residualNorm_le_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.exists_residualNorm_le_profile

/-- info: 'JainFirst.Unconditional.DiscResidual.lintegral_residual_le_of_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.lintegral_residual_le_of_profile

/-- info: 'JainFirst.Unconditional.DiscResidual.stripLp_of_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.stripLp_of_profile

/-- info: 'JainFirst.Unconditional.DiscResidual.exists_weighted_lintegral_residual_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.exists_weighted_lintegral_residual_le

/-- info: 'JainFirst.Unconditional.DiscResidual.rpow_four_inv_ofReal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.rpow_four_inv_ofReal_le

/-- info: 'JainFirst.Unconditional.DiscResidual.exists_weightedResidualL4_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.exists_weightedResidualL4_le

/-- info: 'JainFirst.Unconditional.DiscResidual.tendsto_weightedResidualL4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.tendsto_weightedResidualL4

/-- info: 'JainFirst.Unconditional.DiscResidual.exists_stripLp_of_le_residualNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.exists_stripLp_of_le_residualNorm

/-- info: 'JainFirst.Unconditional.DiscResidual.exists_stripLp_frame_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.exists_stripLp_frame_residual

/-- info: 'JainFirst.Unconditional.DiscResidual.exists_common_residualNorm_le_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.exists_common_residualNorm_le_profile

/-- info: 'JainFirst.Unconditional.DiscResidual.exists_common_weighted_lintegral_residual_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.exists_common_weighted_lintegral_residual_le

/-- info: 'JainFirst.Unconditional.DiscResidual.exists_common_stripLp_of_le_residualNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.exists_common_stripLp_of_le_residualNorm

/-- info: 'JainFirst.Unconditional.DiscResidual.ResidualControl.of_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.ResidualControl.of_pointwise

/-- info: 'JainFirst.Unconditional.DiscResidual.exists_residualControl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.exists_residualControl

/-- info: 'JainFirst.Unconditional.DiscResidual.exists_common_residualControl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.exists_common_residualControl

/-- info: 'JainFirst.Unconditional.DiscResidual.fibreDisc_frozenHolomorphic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.fibreDisc_frozenHolomorphic

/-- info: 'JainFirst.Unconditional.DiscResidual.exists_residualControl_fibrePreglue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.exists_residualControl_fibrePreglue

/-- info: 'JainFirst.Unconditional.DiscResidual.stationaryBubbleDisc_frozenHolomorphic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.stationaryBubbleDisc_frozenHolomorphic

/-- info: 'JainFirst.Unconditional.DiscResidual.exists_residualControl_stationaryBubblePreglue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.exists_residualControl_stationaryBubblePreglue

/-- info: 'JainFirst.Unconditional.DiscResidual.exists_common_residualControl_stationaryBubblePreglue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.exists_common_residualControl_stationaryBubblePreglue

/-- info: 'JainFirst.Unconditional.DiscResidual.exists_residualControl_ordinaryPreglue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.exists_residualControl_ordinaryPreglue

/-- info: 'JainFirst.Unconditional.DiscResidual.finite_ordinaryFaceFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.finite_ordinaryFaceFibre

/-- info: 'JainFirst.Unconditional.DiscResidual.finite_ordinaryFaceCarrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.finite_ordinaryFaceCarrier

/-- info: 'JainFirst.Unconditional.DiscResidual.exists_common_residualControl_ordinaryPreglue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.exists_common_residualControl_ordinaryPreglue

/-- info: 'JainFirst.Unconditional.DiscResidual.exists_residualControl_trineFibrePreglue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.exists_residualControl_trineFibrePreglue

/-- info: 'JainFirst.Unconditional.DiscResidual.finite_trineFaceFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.finite_trineFaceFibre

/-- info: 'JainFirst.Unconditional.DiscResidual.finite_trineChords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.finite_trineChords

/-- info: 'JainFirst.Unconditional.DiscResidual.finite_trineFaceCarrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.finite_trineFaceCarrier

/-- info: 'JainFirst.Unconditional.DiscResidual.exists_common_residualControl_trineFibrePreglue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.exists_common_residualControl_trineFibrePreglue

/-- info: 'JainFirst.Unconditional.DiscResidual.exists_common_residualControl_trineFibrePreglue_of_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.exists_common_residualControl_trineFibrePreglue_of_scale

/-- info: 'JainFirst.Unconditional.DiscResidual.exists_residualControl_trineAttachedDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.exists_residualControl_trineAttachedDisc

/-- info: 'JainFirst.Unconditional.DiscResidual.exists_trinePreglue_residual_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.exists_trinePreglue_residual_le

end JainFirst.Unconditional.DiscResidual.Audit
