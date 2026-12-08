module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceConformalMeasuredJets
public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.CompactJets

/-! A norm bound on the literal smooth compactly supported core with
actual curved traces extends to the actual measured completion after
transport by the same chosen fixed-scale source equivalence. No
scale-uniform equivalence with the flat source is used. -/

@[expose] public noncomputable section

open Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer NativeInterface.V2 TrineFace NativeDiscFacePreglue
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000

local notation "Point" => ℝ × ℝ
local notation "ν" => ((volume : Measure Point).restrict Floer.openStrip)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Raw" => Lp (E × E × E) 4 ν

private theorem original_stripJet_add {ξ η : Point → E}
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip) (hη : ContDiffOn ℝ ∞ η Floer.closedStrip)
    (δ : ℝ) {p : Point} (hp : p ∈ Floer.closedStrip) :
    stripJet δ (ξ + η) p = stripJet δ ξ p + stripJet δ η p := by
  have hdξ := hξ.differentiableOn (by simp) p hp
  have hdη := hη.differentiableOn (by simp) p hp
  simp only [stripJet, fderivWithin_add (uniqueDiffOn_closedStrip p hp) hdξ hdη, Pi.add_apply,
    add_apply, Prod.smul_mk, smul_add, Prod.mk_add_mk]

private theorem original_stripJet_smul {ξ : Point → E}
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip) (δ a : ℝ)
    {p : Point} (hp : p ∈ Floer.closedStrip) :
    stripJet δ (a • ξ) p = a • stripJet δ ξ p := by
  have hdξ := hξ.differentiableOn (by simp) p hp
  rw [stripJet, stripJet, fderivWithin_const_smul (uniqueDiffOn_closedStrip p hp) hdξ]
  simp only [Pi.smul_apply, smul_apply, Prod.smul_mk, smul_smul, mul_comm]

/-- The original smooth compactly supported core is itself a linear space;
taking its span does not introduce additional functions or traces. -/
def original_completedTraceCore (δ : ℝ) (P : Bool → ℝ → Submodule ℝ E) :
    Submodule ℝ Raw where
  carrier := stripCore δ P 4
  zero_mem' := by
    refine ⟨0,contDiffOn_const,HasCompactSupport.zero,fun _ ↦ ⟨Submodule.zero_mem _,Submodule.zero_mem _⟩,?_⟩
    exact (Lp.coeFn_zero _ 4 ν).trans (ae_of_all _ fun p ↦ by
      simp [stripJet,Pi.zero_def]
      rfl)
  add_mem' := by
    rintro a b ⟨ξ,hξ,hξc,hξP,hξa⟩ ⟨η,hη,hηc,hηP,hηb⟩
    refine ⟨ξ+η,hξ.add hη,hξc.add hηc,fun s ↦
      ⟨Submodule.add_mem _ (hξP s).1 (hηP s).1,Submodule.add_mem _ (hξP s).2 (hηP s).2⟩,?_⟩
    filter_upwards [Lp.coeFn_add a b,hξa,hηb,openStrip_ae] with p hp hpξ hpη hpS
    change ((a + b : Raw) : Point → E × E × E) p = stripJet δ (ξ + η) p
    rw [hp,Pi.add_apply,hpξ,hpη,original_stripJet_add hξ hη δ (Ioo_subset_Icc_self hpS)]
  smul_mem' := by
    rintro a b ⟨ξ,hξ,hξc,hξP,hξb⟩
    refine ⟨a • ξ,hξ.const_smul a,hξc.smul_left,fun s ↦
      ⟨Submodule.smul_mem _ a (hξP s).1,Submodule.smul_mem _ a (hξP s).2⟩,?_⟩
    filter_upwards [Lp.coeFn_smul a b,hξb,openStrip_ae] with p hp hpξ hpS
    change ((a • b : Raw) : Point → E × E × E) p = stripJet δ (a • ξ) p
    rw [hp,Pi.smul_apply,hpξ,original_stripJet_smul hξ δ a (Ioo_subset_Icc_self hpS)]

theorem dense_original_completedTraceCore (δ : ℝ) (P : Bool → ℝ → Submodule ℝ E) :
    Dense {u : StripW1p δ P 4 | u.val ∈ stripCore δ P 4} := by
  let W := StripW1p δ P 4
  let S := {u : W | u.val ∈ stripCore δ P 4}
  have hImage : Subtype.val '' S = stripCore δ P 4 := by
    ext r
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact hw
    · intro hr
      exact ⟨⟨r,Submodule.le_topologicalClosure _ (Submodule.subset_span hr)⟩,hr,rfl⟩
  intro u
  change u ∈ closure S
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,hImage]
  change u.val ∈ closure (stripCore δ P 4)
  have hSpan : Submodule.span ℝ (stripCore δ P 4) = original_completedTraceCore δ P :=
    Submodule.span_eq (original_completedTraceCore δ P)
  have hu := u.property
  change u.val ∈ closure (↑(Submodule.span ℝ (stripCore δ P 4)) : Set Raw) at hu
  rw [hSpan] at hu
  exact hu

/-- The three physical measured slots of a representative, with the
unsubtracted value specified by the actual native W norm. -/
def originalDiscNeckCoreJets
    (side : Bool) (node ε δ : ℝ) (ξ : Point → E) (z : Point) :
    E × E × E :=
  let a := faceSourceFactor side node ε z
  let w := Real.exp (δ * |z.1|)
  let D := fderivWithin ℝ ξ Floer.closedStrip z
  (w • ξ z,(a * w) • D (1,0),(a * w) • D (0,1))

theorem continuousOn_originalDiscNeckCoreJets
    (side : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε) (δ : ℝ)
    (ξ : Point → E) (hξ : ContDiffOn ℝ 1 ξ Floer.closedStrip) :
    ContinuousOn (originalDiscNeckCoreJets side node ε δ ξ) Floer.closedStrip := by
  let a := faceSourceFactor side node ε
  let w := fun z : Point ↦ Real.exp (δ * |z.1|)
  have ha : Continuous a := (faceSourceFactor_smooth side node hε).continuous
  have hw : Continuous w := Real.continuous_exp.comp (continuous_const.mul continuous_fst.abs)
  have hD (x : Point) : ContinuousOn
      (fun z ↦ fderivWithin ℝ ξ Floer.closedStrip z x) Floer.closedStrip :=
    (hξ.continuousOn_fderivWithin uniqueDiffOn_closedStrip le_rfl).clm_apply continuousOn_const
  change ContinuousOn (fun z ↦ (w z • ξ z,(a z*w z) •
    fderivWithin ℝ ξ Floer.closedStrip z (1,0),(a z*w z) •
    fderivWithin ℝ ξ Floer.closedStrip z (0,1))) _
  exact (hw.continuousOn.smul hξ.continuousOn).prodMk
    (((ha.mul hw).continuousOn.smul (hD (1,0))).prodMk
      ((ha.mul hw).continuousOn.smul (hD (0,1))))

theorem originalDiscNeckCoreJets_readback_ae
    (side : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε) (δ : ℝ)
    (planes : Bool → ℝ → Submodule ℝ E) (v : StripW1p δ planes 4)
    (ξ : Point → E) (hξa : (v.val : Point → E × E × E) =ᵐ[ν] stripJet δ ξ) :
    (faceConformalMeasuredJetReadback side node hε δ planes
      (faceConformalSourceEquiv side node hε δ planes v) : Point → E × E × E)
      =ᵐ[faceConformalMeasure side node ε] originalDiscNeckCoreJets side node ε δ ξ := by
  have hAC : faceConformalMeasure side node ε ≪ ν := by
    rw [faceConformalMeasure_exact side node hε]
    exact withDensity_absolutelyContinuous _ _
  filter_upwards [faceConformalMeasuredJetReadback_ae side node hε δ planes v,
    hξa.filter_mono hAC.ae_le] with z hz hξz
  rw [hz,hξz]
  simp only [stripJet,originalDiscNeckCoreJets,Prod.smul_mk,smul_smul]

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Extends the physical estimate without multiplying by either norm of
the change of coordinates: the measured norm is used on both the core
and the entire completed space. -/
theorem operator_norm_le_of_original_completedTraceCore
    (δ : ℝ) (P : Bool → ℝ → Submodule ℝ E) (e : StripW1p δ P 4 ≃L[ℝ] X)
    (T : X →L[ℝ] Y) {C : ℝ} (hC : 0 ≤ C)
    (hCore : ∀ u : StripW1p δ P 4, u.val ∈ stripCore δ P 4 →
      ‖T (e u)‖ ≤ C * ‖e u‖) : ‖T‖ ≤ C := by
  let D := {u : StripW1p δ P 4 | u.val ∈ stripCore δ P 4}
  let S := {u : StripW1p δ P 4 | ‖T (e u)‖ ≤ C * ‖e u‖}
  have hS : IsClosed S := isClosed_le (T.continuous.comp e.continuous).norm
    (continuous_const.mul e.continuous.norm)
  have hD : Dense D := dense_original_completedTraceCore δ P
  have hAll : closure D ⊆ S := hS.closure_subset_iff.mpr (fun u hu ↦ hCore u hu)
  refine T.opNorm_le_bound hC fun x ↦ ?_
  have hu := hAll (hD (e.symm x))
  simpa only [S,Set.mem_ofPred_eq,e.apply_symm_apply] using hu

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.operator_norm_le_of_original_completedTraceCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.operator_norm_le_of_original_completedTraceCore


/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.originalDiscNeckCoreJets_readback_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.originalDiscNeckCoreJets_readback_ae
