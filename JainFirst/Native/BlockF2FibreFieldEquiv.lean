module

public import JainFirst.Native.BlockF2FibreFieldTransport
import all JainFirst.Native.BlockF2ClosedCore
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Inverse moving frames on the raw strip completion

Pointwise inverse smooth fibre fields yield inverse completed jet maps.
Differentiation of the pointwise inverse identities cancels the derivative slots.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Native.Slice.Block

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private abbrev Point := ℝ × ℝ
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem stripFibreJetField_leftInverse {A : Point → V →L[ℝ] W}
    {B : Point → W →L[ℝ] V}
    (hA : ContDiffOn ℝ ∞ A Floer.closedStrip) (hB : ContDiffOn ℝ ∞ B Floer.closedStrip)
    (hBA : ∀ z ∈ Floer.closedStrip, LeftInverse (B z) (A z))
    {z : Point} (hz : z ∈ Floer.openStrip) :
    LeftInverse (stripFibreJetField B z) (stripFibreJetField A z) := by
  intro v
  have hn := stripClosed_mem_nhds hz
  have hz' := mem_of_mem_nhds hn
  have hAd := ((hA z hz').contDiffAt hn).differentiableAt (by simp)
  have hBd := ((hB z hz').contDiffAt hn).differentiableAt (by simp)
  have hfirst : HasFDerivAt (fun w ↦ A w v.1) ((fderiv ℝ A z).flip v.1) z := by
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      hAd.hasFDerivAt.clm_apply (hasFDerivAt_const v.1 z)
  have hnear : ∀ᶠ w in 𝓝 z, w ∈ Floer.closedStrip := hn
  have hconst : HasFDerivAt (fun w ↦ B w (A w v.1)) (0 : Point →L[ℝ] V) z :=
    (hasFDerivAt_const v.1 z).congr_of_eventuallyEq (hnear.mono fun w hw ↦ hBA w hw v.1)
  have heq := (hBd.hasFDerivAt.clm_apply hfirst).unique hconst
  have hcancel (e : Point) :
      B z (fderiv ℝ A z e v.1) + fderiv ℝ B z e (A z v.1) = 0 := by
    simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      zero_apply] using congrArg (fun L : Point →L[ℝ] V ↦ L e) heq
  simp only [stripFibreJetField_apply, map_add, add_assoc, hcancel, add_zero,
    hBA z hz' v.1, hBA z hz' v.2.1, hBA z hz' v.2.2]

private theorem stripFibreFieldTransport_leftInverse
    (A : Point → V →L[ℝ] W) (B : Point → W →L[ℝ] V)
    (hA : ContDiffOn ℝ ∞ A Floer.closedStrip) (hB : ContDiffOn ℝ ∞ B Floer.closedStrip)
    (hAb : MemLp (stripFibreJetField A) ∞ μStrip) (hBb : MemLp (stripFibreJetField B) ∞ μStrip)
    (hBA : ∀ z ∈ Floer.closedStrip, LeftInverse (B z) (A z))
    (δ : ℝ) (P : Bool → ℝ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ W)
    (hP : ∀ s, MapsTo (A (s, 0)) (P false s) (Q false s) ∧
      MapsTo (A (s, 1)) (P true s) (Q true s))
    (hQ : ∀ s, MapsTo (B (s, 0)) (Q false s) (P false s) ∧
      MapsTo (B (s, 1)) (Q true s) (P true s))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    LeftInverse (stripFibreFieldTransport B hB hBb δ Q P hQ p)
      (stripFibreFieldTransport A hA hAb δ P Q hP p) := by
  intro x
  apply Subtype.ext
  apply Lp.ext
  let y := stripFibreFieldTransport A hA hAb δ P Q hP p x
  change (stripFibreFieldTransport B hB hBb δ Q P hQ p y).val =ᵐ[μStrip] x.val
  filter_upwards [stripFibreFieldTransport_ae B hB hBb δ Q P hQ p y,
    stripFibreFieldTransport_ae A hA hAb δ P Q hP p x, stripOpen_ae] with z h₁ h₂ hz
  change y.val z = _ at h₂
  rw [h₁, h₂]
  exact stripFibreJetField_leftInverse hA hB hBA hz (x.val z)

/-- Smooth bounded mutually inverse fibre fields give inverse continuous linear
maps between the actual moving-plane weighted Sobolev completions. -/
def stripFibreFieldEquiv (A : (ℝ × ℝ) → V →L[ℝ] W) (B : (ℝ × ℝ) → W →L[ℝ] V)
    (hA : ContDiffOn ℝ ∞ A Floer.closedStrip) (hB : ContDiffOn ℝ ∞ B Floer.closedStrip)
    (hAb : MemLp (stripFibreJetField A) ∞ μStrip) (hBb : MemLp (stripFibreJetField B) ∞ μStrip)
    (hBA : ∀ z ∈ Floer.closedStrip, LeftInverse (B z) (A z))
    (hAB : ∀ z ∈ Floer.closedStrip, LeftInverse (A z) (B z))
    (δ : ℝ) (P : Bool → ℝ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ W)
    (hP : ∀ s, MapsTo (A (s, 0)) (P false s) (Q false s) ∧
      MapsTo (A (s, 1)) (P true s) (Q true s))
    (hQ : ∀ s, MapsTo (B (s, 0)) (Q false s) (P false s) ∧
      MapsTo (B (s, 1)) (Q true s) (P true s))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : StripW1p δ P p ≃L[ℝ] StripW1p δ Q p :=
  ContinuousLinearEquiv.equivOfInverse
    (stripFibreFieldTransport A hA hAb δ P Q hP p)
    (stripFibreFieldTransport B hB hBb δ Q P hQ p)
    (stripFibreFieldTransport_leftInverse A B hA hB hAb hBb hBA δ P Q hP hQ p)
    (stripFibreFieldTransport_leftInverse B A hB hA hBb hAb hAB δ Q P hQ hP p)

private theorem stripFibreTargetField_leftInverse
    {A : Point → V →L[ℝ] W} {B : Point → W →L[ℝ] V}
    (hAb : MemLp A ∞ μStrip) (hBb : MemLp B ∞ μStrip)
    (hBA : ∀ᵐ z ∂μStrip, LeftInverse (B z) (A z))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    LeftInverse (Lp.operatorMultiplication p (hBb.toLp B))
      (Lp.operatorMultiplication p (hAb.toLp A)) := by
  intro x
  apply Lp.ext
  let y := Lp.operatorMultiplication p (hAb.toLp A) x
  filter_upwards [Lp.operatorMultiplication_ae (hBb.toLp B) y,
    Lp.operatorMultiplication_ae (hAb.toLp A) x, hAb.coeFn_toLp, hBb.coeFn_toLp, hBA]
    with z hy hx hA hB hz
  change y z = _ at hx
  rw [hy, hx, hA, hB]
  exact hz (x z)

/-- Pointwise inverse bounded fibre fields give inverse equation-target maps. -/
def stripFibreTargetFieldEquiv
    {A : (ℝ × ℝ) → V →L[ℝ] W} {B : (ℝ × ℝ) → W →L[ℝ] V}
    (hAb : MemLp A ∞ μStrip) (hBb : MemLp B ∞ μStrip)
    (hBA : ∀ᵐ z ∂μStrip, LeftInverse (B z) (A z))
    (hAB : ∀ᵐ z ∂μStrip, LeftInverse (A z) (B z))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : StripLp (E := V) p ≃L[ℝ] StripLp (E := W) p :=
  ContinuousLinearEquiv.equivOfInverse
    (Lp.operatorMultiplication p (hAb.toLp A)) (Lp.operatorMultiplication p (hBb.toLp B))
    (stripFibreTargetField_leftInverse hAb hBb hBA p)
    (stripFibreTargetField_leftInverse hBb hAb hAB p)

end JainFirst.Native.Slice.Block
