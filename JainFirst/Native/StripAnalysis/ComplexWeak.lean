module

public import JainFirst.Native.StripAnalysis.Sobolev
public import JainFirst.Floer.V4.PairExistence.StationaryStripJets
public import TauCeti.Analysis.Complex.CauchyRiemann.Weak
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import all JainFirst.Native.StripAnalysis.Sobolev
import all JainFirst.Floer.Strip

/-!
# The native real-coordinate weak equation in complex strip coordinates

The maintained measure-preserving weak chain rule transports the actual weak
derivative. Global integrability up to both sides supplies the local bounds on
the closed strip required by the maintained boundary bootstrap theorem.
-/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

local notation "Point" => (ℝ × ℝ)

/-- The closed complex strip, including both genuine boundary lines. -/
def complexClosedStrip : Set ℂ := {z | (z.re, z.im) ∈ Floer.closedStrip}

theorem interior_closedStrip : interior Floer.closedStrip = Floer.openStrip := by
  have hc : Floer.closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by
    ext z
    simp [Floer.closedStrip]
  have ho : Floer.openStrip = (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 := by
    ext z
    simp [Floer.openStrip]
  rw [hc, ho, interior_prod_eq, interior_univ, interior_Icc]

theorem interior_complexClosedStrip :
    interior complexClosedStrip = {z : ℂ | (z.re, z.im) ∈ Floer.openStrip} := by
  change interior (Complex.equivRealProdCLM.toHomeomorph ⁻¹' Floer.closedStrip) = _
  rw [← Homeomorph.preimage_interior, interior_closedStrip]
  rfl

theorem closedStripRealProd_measurePreserving :
    MeasurePreserving Complex.measurableEquivRealProd
      ((volume : Measure ℂ).restrict complexClosedStrip)
      (volume.restrict Floer.closedStrip) :=
  Complex.volume_preserving_equiv_real_prod.restrict_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding Floer.closedStrip

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exact real-coordinate weak equation gives the maintained complex weak
equation on the closed strip, including the required local boundary estimates. -/
theorem isWeakCauchyRiemannOn_complexClosedStrip {p : ℝ≥0∞}
    (f : Point → E) (D : Point → Point →L[ℝ] E)
    (J : Point → E → E →L[ℝ] E) (η : Point → E → E)
    (hf : ContinuousOn f Floer.closedStrip)
    (hfp : MemLp f p (volume.restrict Floer.closedStrip))
    (hDp : MemLp D p (volume.restrict Floer.closedStrip))
    (hweak : HasWeakFDerivOn volume stripInterior f D)
    (heq : ∀ᵐ z ∂volume.restrict Floer.openStrip,
      D z (1, 0) + J z (f z) (D z (0, 1)) = η z (f z)) :
    IsWeakCauchyRiemannOn p complexClosedStrip
      (fun z v ↦ J (z.re, z.im) v) (fun z v ↦ η (z.re, z.im) v)
      (fun z ↦ f (z.re, z.im)) := by
  let e : ℂ ≃L[ℝ] Point := Complex.equivRealProdCLM
  let post : (Point →L[ℝ] E) →L[ℝ] (ℂ →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ ℂ Point E).flip (e : ℂ →L[ℝ] Point)
  have hUV : MapsTo e (Opens.interior complexClosedStrip) stripInterior := by
    intro z hz
    change z ∈ interior complexClosedStrip at hz
    rw [interior_complexClosedStrip] at hz
    exact hz
  have hdc : HasWeakFDerivOn volume (Opens.interior complexClosedStrip)
      (fun z ↦ f (z.re, z.im)) (fun z ↦ (D (z.re, z.im)).comp (e : ℂ →L[ℝ] Point)) :=
    hweak.comp_continuousLinearEquiv e Complex.volume_preserving_equiv_real_prod hUV
  have hDpc : MemLp (fun z : ℂ ↦ (D (z.re, z.im)).comp (e : ℂ →L[ℝ] Point)) p
      (volume.restrict complexClosedStrip) :=
    post.comp_memLp' (hDp.comp_measurePreserving closedStripRealProd_measurePreserving)
  rw [isWeakCauchyRiemannOn_iff]
  refine ⟨hf.comp e.continuous.continuousOn (fun _ hz ↦ hz),
    (hfp.comp_measurePreserving closedStripRealProd_measurePreserving).memLpLoc,
    _, hdc, hDpc.memLpLoc, ?_⟩
  rw [interior_complexClosedStrip]
  have h := stripRealProd_measurePreserving.quasiMeasurePreserving.ae_eq_comp heq
  exact h

end JainFirst.Native.StripAnalysis
