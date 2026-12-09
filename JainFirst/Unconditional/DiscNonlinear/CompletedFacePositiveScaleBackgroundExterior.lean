module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFacePositiveScaleSpatialJets

/-! The exact held-positive-scale spatial jets of a background that is
fixed on the longitudinal exterior. Equality is taken on a relative
neighbourhood in the original closed strip before differentiating. -/

@[expose] public noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace JainFirst.Unconditional.DiscNonlinear

open Floer NativeDiscFacePreglue
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Point" => (ℝ × ℝ)

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Both true spatial slots are fixed on the strict exterior.
In particular the transverse derivative is retained, including on
the top and bottom edges; it is not replaced by zero. -/
theorem positiveScaleHeldSpatialJet_eq_fixed_exterior
    (node : ℝ) (f : ℝ × Point → Z) (ψ : ℝ → Z)
    (hf : ContDiffOn ℝ ∞ f positiveScaleClosedStrip) (hψ : ContDiff ℝ ∞ ψ)
    (hExt : ∀ (ε : ℝ), 0 < ε → ∀ z ∈ Floer.closedStrip,
      (1:ℝ)/4 ≤ |z.1-node| → f (ε,z) = ψ z.2)
    {ε : ℝ} (hε : 0 < ε) {z : Point} (hz : z ∈ Floer.closedStrip)
    (hzExt : (1:ℝ)/4 < |z.1-node|) :
    positiveScaleHeldSpatialJet f (ε,z) =
      (ψ z.2,(0,fderiv ℝ ψ z.2 1)) := by
  have hOpen : IsOpen {w : Point | (1:ℝ)/4 < |w.1-node|} :=
    isOpen_lt continuous_const (continuous_fst.sub continuous_const).abs
  have hNear : ∀ᶠ w in 𝓝[Floer.closedStrip] z, (1:ℝ)/4 < |w.1-node| :=
    nhdsWithin_le_nhds (hOpen.mem_nhds hzExt)
  have hE : (fun w : Point ↦ f (ε,w)) =ᶠ[𝓝[Floer.closedStrip] z] (fun w ↦ ψ w.2) := by
    filter_upwards [hNear,self_mem_nhdsWithin] with w hw hws
    exact hExt ε hε w hws hw.le
  have hψD : HasFDerivAt ψ (fderiv ℝ ψ z.2) z.2 :=
    (hψ.differentiable (by simp) z.2).hasFDerivAt
  have hD : HasFDerivAt (fun w : Point ↦ ψ w.2)
      ((fderiv ℝ ψ z.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
    hψD.comp z hasFDerivAt_snd
  have hWithin := hD.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_closedStrip z hz)
  rw [positiveScaleHeldSpatialJet_eq_slice f hf hε hz,
    hE.fderivWithin_eq_of_mem (𝕜 := ℝ) hz,hWithin,hExt ε hε z hz hzExt.le]
  change (ψ z.2,(fderiv ℝ ψ z.2 0,fderiv ℝ ψ z.2 1)) = _
  rw [map_zero]

/-- info: 'JainFirst.Unconditional.DiscNonlinear.positiveScaleHeldSpatialJet_eq_fixed_exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positiveScaleHeldSpatialJet_eq_fixed_exterior

end JainFirst.Unconditional.DiscNonlinear
