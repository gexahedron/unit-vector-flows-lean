module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceCore
public import JainFirst.Analysis.StripExponentialLp
public import JainFirst.Pairwise.TrineSpatialResidualDomain
import all JainFirst.Native.BlockF2ClosedCore

/-! At each fixed actual local-S gluing face the reference's genuine
ambient longitudinal velocity belongs to L². Its support is contained
in the original insertion window, not a replacement reference system. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscNonlinear.TrineFace

open Floer Floer.V4 NativeDiscFacePreglue Pairwise.TrineAmbient JainFirst.Analysis
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Pt" => (ℝ × ℝ)
local notation "ν" => ((volume : Measure Pt).restrict Floer.openStrip)

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {a : HilbertParameters}
  {x : HamiltonianChord (F.data a) globalTrine globalEquators} {side : Bool}
  {maslov : DiscClass (sideBrane globalTrine globalEquators side) → ℤ}

theorem trine_face_preglue_ambient_longitudinal_memLp_two
    (hεL : 0 < εL) (hπ : εL < Real.pi) (b : Fibre F a x side maslov)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    MemLp (fun z ↦ fderiv ℝ
      (trineSpatialInclusion ∘ stripMap (preglue b node hε)) z (1,0)) 2 ν := by
  let u : Pt → (Fin 3 → Vec3) := trineSpatialInclusion ∘ stripMap (preglue b node hε)
  have hu : ContDiffOn ℝ ∞ u Floer.closedStrip :=
    (contMDiff_trineSpatialInclusion.comp_contMDiffOn (preglue_smooth b node hε)).contDiffOn
  let g : Pt → (Fin 3 → Vec3) := fun z ↦ fderivWithin ℝ u Floer.closedStrip z (1,0)
  have hU : UniqueDiffOn ℝ Floer.closedStrip := by
    have he : Floer.closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := Set.ext fun z ↦ by simp
    rw [he]
    exact uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one)
  have hD : ContDiffOn ℝ ∞ (fderivWithin ℝ u Floer.closedStrip) Floer.closedStrip :=
    ((contDiffOn_infty_iff_fderivWithin hU).1 hu).2
  have hg : ContinuousOn g Floer.closedStrip :=
    (hD.clm_apply (contDiffOn_const (c := ((1,0) : Pt)))).continuousOn
  have hLg : MemLp g 2 ν := by
    apply memLp_strip_of_exp_decay hg (a := 1) (C := 0) (R := |node|+1) one_pos ?_ 2
    intro z hz hR
    have htri := abs_sub_abs_le_abs_sub z.1 node
    have hFar : (1:ℝ)/4 < |z.1-node| := by linarith
    have hC : Continuous (fun q : Pt ↦ |q.1-node|) :=
      (continuous_fst.sub continuous_const).abs
    have hG : u =ᶠ[𝓝[Floer.closedStrip] z] fun _ ↦ trineSpatialInclusion (x.val chordStart) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (continuousAt_const.eventually_lt hC.continuousAt hFar)] with w hw hW
      exact congrArg trineSpatialInclusion (preglue_constant_far hεL hπ b node hε hw hW.le)
    have h0 : fderivWithin ℝ u Floer.closedStrip z = 0 :=
      (hG.fderivWithin_eq_of_mem (𝕜 := ℝ) hz).trans (fderivWithin_const_apply _)
    simp [g,h0]
  apply MemLp.ae_eq ?_ hLg
  filter_upwards [Floer.openStrip_ae] with z hz
  exact DFunLike.congr_fun (fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)) (1,0)

end JainFirst.Unconditional.DiscNonlinear.TrineFace

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.trine_face_preglue_ambient_longitudinal_memLp_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.trine_face_preglue_ambient_longitudinal_memLp_two
