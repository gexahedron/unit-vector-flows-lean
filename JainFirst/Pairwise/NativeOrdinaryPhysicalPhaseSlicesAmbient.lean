module

public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSlicesIndependence
public import JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSourceAssembly
import all JainFirst.Native.BlockF2FibreTransport

/-! Physical phase covectors in the unchanged ordinary-stage source. The
published constant twist is cancelled before the selected moving-plane
gauge is applied. The translated object is the compact dual test, not the
unit ball of primal states. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

open Floer NativeInterface.V2 Native.StripAnalysis
open TrineAmbient.PhysicalPhaseSlices TrineAmbient.GluingProjectionGauge
open JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

/-- The covector is on the literal original source. Its normalization
is performed once in the fixed twisted component coordinate. -/
def literalPhaseFunctional (K : InteriorPhaseTest E) (hδ : 0 ≤ δ)
    (shift : ℝ) (Θ : E ≃ₗᵢ[ℝ] E) : StripW1p δ planes 4 →L[ℝ] ℝ :=
  K.sourceFunctional hδ shift Θ.symm.toContinuousLinearEquiv

/-- Constant twists act on the three weighted raw slots, hence a physical
covector pulled to the twisted source is exactly its fixed-model test. -/
theorem literalPhaseFunctional_comp_twist
    (K : InteriorPhaseTest E) (hδ : 0 ≤ δ) (shift : ℝ) (Θ : E ≃ₗᵢ[ℝ] E)
    {twisted : Bool → ℝ → Submodule ℝ E}
    (hforward : ∀ b t, MapsTo Θ (twisted b t) (planes b t))
    (hbackward : ∀ b t, MapsTo Θ.symm (planes b t) (twisted b t)) :
    (literalPhaseFunctional (planes := planes) K hδ shift Θ).comp
      (stripFibreTransport Θ.toContinuousLinearEquiv δ twisted planes
        hforward hbackward 4).toContinuousLinearMap =
      K.sourceFunctional (planes := twisted) hδ shift (ContinuousLinearEquiv.refl ℝ E) := by
  apply ContinuousLinearMap.ext
  intro x
  change K.ambientFunctional δ hδ shift Θ.symm.toContinuousLinearEquiv
      (stripFibreTransport Θ.toContinuousLinearEquiv δ twisted planes hforward hbackward 4 x).val =
    K.ambientFunctional δ hδ shift (ContinuousLinearEquiv.refl ℝ E) x.val
  rw [K.ambientFunctional_apply, K.ambientFunctional_apply]
  apply integral_congr_ae
  filter_upwards [stripFibreTransport_ae Θ.toContinuousLinearEquiv δ twisted planes
    hforward hbackward 4 x] with z hz
  rw [hz]
  have hcancel : Θ.symm.toContinuousLinearEquiv
      (Θ.toContinuousLinearEquiv ((x.val z).1)) = (x.val z).1 :=
    Θ.toContinuousLinearEquiv.symm_apply_apply _
  rw [hcancel]
  rfl

/-- The published gauge and the dual translated test give continuity
in the operator norm of the fixed twisted source. No operator-norm
continuity of translation on the primal Sobolev space is asserted. -/
theorem continuous_pulled_literalPhaseFunctional
    {A : Type} [TopologicalSpace A]
    {p : A → Bool → ℝ → Submodule ℝ E} {a₀ : A}
    (G : ContinuousWeightedSourceGaugeFamily p a₀) (K : InteriorPhaseTest E)
    (hδ : 0 ≤ δ) (shift : G.neighborhood → ℝ) (hshift : Continuous shift) :
    Continuous (fun a : G.neighborhood ↦
      (K.sourceFunctional (planes := p a.val) hδ (shift a)
        (ContinuousLinearEquiv.refl ℝ E)).comp
        ((G.gauge a).sourceEquiv δ hδ 4).toContinuousLinearMap) :=
  K.continuous_restricted_comp_sourceEquiv G δ hδ shift hshift
    (ContinuousLinearEquiv.refl ℝ E)

/-- The two tests separate compact interior displacements in the actual
original trace space. The constant twist does not change codimension. -/
theorem literalPhaseFunctional_independent
    (K J : InteriorPhaseTest E) (hδ : 0 ≤ δ) (a b : ℝ) (Θ : E ≃ₗᵢ[ℝ] E)
    {l r : Point → E}
    (hl : (∫ z, K.cutoff z * K.covector (l z)) = 1)
    (hr : (∫ z, J.cutoff z * J.covector (r z)) = 1)
    (hsep : ∀ z, K.cutoff (z + (a, 0)) * J.cutoff (z + (b, 0)) = 0) :
    let L := literalPhaseFunctional (planes := planes) K hδ a Θ
    let R := literalPhaseFunctional (planes := planes) J hδ b Θ
    LinearIndependent ℝ ![L,R] ∧
      IsClosed (L.ker ⊓ R.ker : Set (StripW1p δ planes 4)) ∧
      Module.finrank ℝ (StripW1p δ planes 4 ⧸ (L.ker ⊓ R.ker)) = 2 :=
  K.sourceFunctional_independent J hδ a b Θ.symm.toContinuousLinearEquiv
    Θ.symm.toContinuousLinearEquiv hl hr hsep

end JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

/-- info: 'JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.literalPhaseFunctional_comp_twist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.literalPhaseFunctional_comp_twist

/-- info: 'JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.literalPhaseFunctional_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.literalPhaseFunctional_independent
