module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckWeightedCayley
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckActualCore
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Local jet formulas for the proposed matched puncture norm. These are the
original signed source, the original measured jet slots, and the exact
derivative of an explicitly supplied moving fibre readback. There is no
assertion here that this fibre readback has been constructed, nor a new
completed section or a uniform inverse. -/

@[expose] public noncomputable section

open Complex Function Set
open scoped ContDiff

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open NativeDiscFacePreglue JainFirst.Unconditional.DiscResidual TrineFace
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

local notation "Point" => (ℝ × ℝ)

variable {V : Type*} {E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The common nodal value is subtracted in the reference fibre, *before*
the actual, possibly nonconstant, original frame comparison. -/
def markedPunctureFramedTail (A : Point → V →L[ℝ] E) (f : ℂ → V)
    (ψ : Point → ℂ) (n : V) (p : Point) : E :=
  A p (f (ψ p) - n)

private theorem markedPuncture_framedTail_coreJets
    (upper : Bool) (node ε δ : ℝ) {p : Point} (hp : p ∈ Floer.closedStrip)
    {ψ : Point → ℂ} {Dψ : Point →L[ℝ] ℂ} (hψ : HasFDerivAt ψ Dψ p)
    {A : Point → V →L[ℝ] E} {DA : Point →L[ℝ] (V →L[ℝ] E)}
    (hA : HasFDerivWithinAt A DA Floer.closedStrip p)
    {f : ℂ → V} {Df : ℂ →L[ℝ] V} (hf : HasFDerivAt f Df (ψ p)) (n : V) :
    let j := markedPunctureFramedTail A f ψ n
    let v := f (ψ p) - n
    let k := markedPunctureNeckWeight ε (sideCoordinate upper node p)
    let a := faceSourceFactor upper node ε p
    let e := Real.exp (δ * |p.1|)
    k • originalDiscNeckCoreJets upper node ε δ j p =
      ((k * e) • A p v,
        (k * (a * e)) • (A p (Df (Dψ (1,0))) + DA (1,0) v),
        (k * (a * e)) • (A p (Df (Dψ (0,1))) + DA (0,1) v)) := by
  have hv : HasFDerivWithinAt (fun q ↦ f (ψ q) - n) (Df.comp Dψ)
      Floer.closedStrip p := ((hf.comp p hψ).sub_const n).hasFDerivWithinAt
  have hD : fderivWithin ℝ (markedPunctureFramedTail A f ψ n) Floer.closedStrip p =
      (A p).comp (Df.comp Dψ) + DA.flip (f (ψ p) - n) :=
    (hA.clm_apply hv).fderivWithin (uniqueDiffOn_closedStrip p hp)
  let k := markedPunctureNeckWeight ε (sideCoordinate upper node p)
  let a := faceSourceFactor upper node ε p
  let e := Real.exp (δ * |p.1|)
  let j := markedPunctureFramedTail A f ψ n
  change k • (e • j p,
    (a * e) • fderivWithin ℝ j Floer.closedStrip p (1,0),
    (a * e) • fderivWithin ℝ j Floer.closedStrip p (0,1)) = _
  have hDj : fderivWithin ℝ j Floer.closedStrip p =
      (A p).comp (Df.comp Dψ) + DA.flip (f (ψ p) - n) := hD
  rw [hDj]
  simp only [j,markedPunctureFramedTail,Prod.smul_mk,smul_smul,
    add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]; rfl

/-- On the strip arm the original signed straight coordinate supplies the
two tangent directions (\sigma) and (i\sigma) in the exact measured slots.
The old external end weight is unchanged and no derivative of the new
norm multiplier is introduced. -/
theorem markedPuncture_stripArm_framedTail_coreJets
    (upper : Bool) (node ε δ : ℝ) {p : Point} (hp : p ∈ Floer.closedStrip)
    {A : Point → V →L[ℝ] E} {DA : Point →L[ℝ] (V →L[ℝ] E)}
    (hA : HasFDerivWithinAt A DA Floer.closedStrip p)
    {f : ℂ → V} {Df : ℂ →L[ℝ] V}
    (hf : HasFDerivAt f Df (sideCoordinate upper node p)) (n : V) :
    let ψ := sideCoordinate upper node
    let j := markedPunctureFramedTail A f ψ n
    let v := f (ψ p) - n
    let k := markedPunctureNeckWeight ε (sideCoordinate upper node p)
    let a := faceSourceFactor upper node ε p
    let e := Real.exp (δ * |p.1|)
    let b : ℂ := (sideSign upper : ℝ)
    k • originalDiscNeckCoreJets upper node ε δ j p =
      ((k * e) • A p v,
        (k * (a * e)) • (A p (Df b) + DA (1,0) v),
        (k * (a * e)) • (A p (Df (I * b)) + DA (0,1) v)) := by
  simpa only [sideLinear_zero_one,sideLinear_one_zero] using
    markedPuncture_framedTail_coreJets upper node ε δ hp
      (hasFDerivAt_sideCoordinate upper node p) hA hf n

/-- On the genuine disc arm the exact same old measured slots read the
literal signed Cayley differential, including the derivative of the
genuinely supplied moving frame. This formula is within the original
closed strip, so it includes the two rays of the attaching boundary. -/
theorem markedPuncture_discArm_framedTail_coreJets
    (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε) (δ : ℝ)
    {p : Point} (hp : p ∈ Floer.closedStrip)
    (hCore : ‖sideCoordinate upper node p‖ < 1 / 8)
    {A : Point → V →L[ℝ] E} {DA : Point →L[ℝ] (V →L[ℝ] E)}
    (hA : HasFDerivWithinAt A DA Floer.closedStrip p)
    {f : ℂ → V} {Df : ℂ →L[ℝ] V}
    (hf : HasFDerivAt f Df (discCoordinate upper node ε p)) (n : V) :
    let ψ := discCoordinate upper node ε
    let j := markedPunctureFramedTail A f ψ n
    let v := f (ψ p) - n
    let k := markedPunctureNeckWeight ε (sideCoordinate upper node p)
    let a := faceSourceFactor upper node ε p
    let e := Real.exp (δ * |p.1|)
    let b := fderiv ℝ ψ p (1,0)
    k • originalDiscNeckCoreJets upper node ε δ j p =
      ((k * e) • A p v,
        (k * (a * e)) • (A p (Df b) + DA (1,0) v),
        (k * (a * e)) • (A p (Df (I * b)) + DA (0,1) v)) := by
  simpa only [fderiv_discCoordinate_core_cauchyRiemann upper node hε hp hCore] using
    markedPuncture_framedTail_coreJets upper node ε δ hp
      ((differentiableAt_discCoordinate upper node hε hp).hasFDerivAt) hA hf n

/-- The common attaching value on the disc is at its normalized mark
`1`, not at the image of the physical blow-up centre, which is `-1`.
The actual moving readback is not asserted to annihilate their difference. -/
theorem markedPuncture_framedDiscTail_at_coreCenter (upper : Bool) (node : ℝ)
    {ε : ℝ} (hε : 0 < ε) (A : Point → V →L[ℝ] E) (fD : ℂ → V) :
    markedPunctureFramedTail A fD (discCoordinate upper node ε) (fD 1)
        (node,sideTime upper) = A (node,sideTime upper) (fD (-1) - fD 1) := by
  have h0 : sideCoordinate upper node (node,sideTime upper) = 0 := by
    cases upper <;> simp [sideCoordinate,sideTime]
  have hn : I * (ε : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hε.ne')
  have h : discCoordinate upper node ε (node,sideTime upper) = -1 := by
    rw [discCoordinate,h0,cutoffCayley,insertionCutoff_zero,mul_one]
    simp only [zero_sub,zero_add,neg_div,div_self hn]
  simp only [markedPunctureFramedTail,h]

/-- If the two local readbacks carry the reference plane to the literal
curved attaching trace, subtracting the matched element `fS 0 = fD 1`
preserves it on both arms. The side-coordinate image of this edge is
real on the strip arm; its unmodified Cayley image lies on the unit circle.
The opposite physical edge is outside the insertion core; no assertion
about extending either readback away from this attaching side is made. -/
theorem markedPuncture_matchedFramedTail_mem_attachingTrace
    (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    (planes : Bool → ℝ → Submodule ℝ E) (Λ : Submodule ℝ V)
    (fS fD : ℂ → V) (hMatch : fS 0 = fD 1)
    (hfS : ∀ z : ℂ, z.im = 0 → fS z ∈ Λ)
    (hfD : ∀ z : ℂ, ‖z‖ = 1 → fD z ∈ Λ)
    (AStrip ADisc : Point → V →L[ℝ] E) (UStrip UDisc : Set Point)
    (hAStrip : ∀ s : ℝ, (s,sideTime upper) ∈ UStrip →
      MapsTo (AStrip (s,sideTime upper)) (Λ : Set V) (planes upper s : Set E))
    (hADisc : ∀ s : ℝ, (s,sideTime upper) ∈ UDisc →
      MapsTo (ADisc (s,sideTime upper)) (Λ : Set V) (planes upper s : Set E)) :
    (∀ s : ℝ, (s,sideTime upper) ∈ UStrip →
      markedPunctureFramedTail AStrip fS (sideCoordinate upper node) (fD 1) (s,sideTime upper)
        ∈ planes upper s) ∧
    (∀ s : ℝ, (s,sideTime upper) ∈ UDisc →
      markedPunctureFramedTail ADisc fD (discCoordinate upper node ε) (fD 1) (s,sideTime upper)
        ∈ planes upper s) := by
  have hNₛ : fD 1 ∈ Λ := hMatch ▸ hfS 0 (by simp)
  have hND : fD 1 ∈ Λ := hfD 1 (by simp)
  constructor
  · intro s hs
    exact hAStrip s hs (Λ.sub_mem (hfS _
      (by simpa only [sideTime] using sideCoordinate_attach_im upper node s)) hNₛ)
  · intro s hs
    exact hADisc s hs (Λ.sub_mem (hfD _
      (by simpa only [sideTime] using discCoordinate_attach_norm upper node s hε)) hND)

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_stripArm_framedTail_coreJets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_stripArm_framedTail_coreJets

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_discArm_framedTail_coreJets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_discArm_framedTail_coreJets

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_framedDiscTail_at_coreCenter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_framedDiscTail_at_coreCenter

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_matchedFramedTail_mem_attachingTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_matchedFramedTail_mem_attachingTrace
