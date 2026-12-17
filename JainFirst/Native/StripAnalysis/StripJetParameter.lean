module

public import JainFirst.NativeInterface.V2.Strips
public import TauCeti.Analysis.Calculus.ParametricFDeriv
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip

/-!
# Parameter derivatives of the native unweighted strip jet

The maintained mixed-partial theorem identifies the parameter derivative
of each ordinary strip derivative on the open strip. The underlying jet
uses exactly the three original slots.
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Point" => (ℝ × ℝ)

/-- On the open strip the unweighted jet uses ordinary spatial derivatives. -/
theorem stripJet_zero_eq_open (ξ : Point → E) {z : Point} (hz : z ∈ Floer.openStrip) :
    stripJet 0 ξ z = (ξ z, fderiv ℝ ξ z (1, 0), fderiv ℝ ξ z (0, 1)) := by
  simp only [stripJet, zero_mul, Real.exp_zero, one_smul,
    fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)]

/-- Multiplication by the literal growing weight acts once on the
unweighted jet, without a spatial derivative of the weight. -/
theorem stripJet_eq_smul_zero (δ : ℝ) (ξ : Point → E) (z : Point) :
    stripJet δ ξ z = Real.exp (δ * |z.1|) • stripJet 0 ξ z := by
  simp only [stripJet, zero_mul, Real.exp_zero, one_smul]

/-- Joint differentiability at the actual interior point commutes the
parameter derivative with both spatial slots of the original jet. -/
theorem hasDerivAt_stripJet_zero_parameter {Φ : ℝ × Point → E} {r : ℝ} {z : Point}
    (hΦ : ContDiffAt ℝ 2 Φ (r, z)) (hz : z ∈ Floer.openStrip) (velocity : Point → E)
    (hVel : ∀ y ∈ Floer.openStrip, HasDerivAt (fun a ↦ Φ (a, y)) (velocity y) r) :
    HasDerivAt (fun a ↦ stripJet 0 (fun y ↦ Φ (a, y)) z) (stripJet 0 velocity z) r := by
  have hOpen : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  have hv : ∀ᶠ y in 𝓝 z, HasDerivAt (fun a ↦ Φ (a, y)) (velocity y) r := by
    have hN : ∀ᶠ y in 𝓝 z, y ∈ Floer.openStrip := hOpen.mem_nhds hz
    exact hN.mono hVel
  have hJ := ContDiffAt.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt
    (show ContDiffAt ℝ (minSmoothness ℝ 2) Φ (r, z) by simpa only [minSmoothness_of_isRCLikeNormedField] using hΦ) hv
  have hAxis (v : Point) : HasDerivAt (fun a ↦ fderiv ℝ (fun y ↦ Φ (a, y)) z v)
      (fderiv ℝ velocity z v) r :=
    (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp_hasDerivAt r hJ
  simp only [stripJet_zero_eq_open _ hz]
  exact (hVel z hz).prodMk ((hAxis (1, 0)).prodMk (hAxis (0, 1)))

/-- Smoothness of the parameter velocity on the open strip gives a
continuous unweighted first jet on the same set. -/
theorem continuousOn_stripJet_zero_of_contDiffOn_open {ξ : Point → E}
    (hξ : ContDiffOn ℝ 1 ξ Floer.openStrip) : ContinuousOn (stripJet 0 ξ) Floer.openStrip := by
  have hOpen : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  have hd := (hξ.fderiv_of_isOpen (m := 0) hOpen (by norm_num)).continuousOn
  exact (hξ.continuousOn.prodMk ((hd.clm_apply continuousOn_const).prodMk (hd.clm_apply continuousOn_const))).congr
    (fun z hz ↦ stripJet_zero_eq_open ξ hz)

end JainFirst.Native.StripAnalysis

