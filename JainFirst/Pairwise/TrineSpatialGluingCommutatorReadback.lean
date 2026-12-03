module

public import JainFirst.Pairwise.TrineSpatialGluingCommutatorModels
public import JainFirst.Floer.V4.PairExistence.SpatialSpliceLinearSymbol
public import JainFirst.Floer.V4.PairExistence.SpatialSpliceCentreFeatures
import all JainFirst.Floer.V4.PairExistence.SpatialChordSpliceCompatibility
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Actual physical symbol readbacks for the three patches

The physical tube is literally a translated original tube on each
exterior. Its middle finite model retains the actual inverse-frame first
jet. These facts identify the symbols used in the three comparison
estimates with the derivative of the original physical equation.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineGluing

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [I.Boundaryless] [CompactSpace M]
  {σ : SmoothTwoForm I M} {δ : ℝ} {P Q Q' : Bool → ℝ → Submodule ℝ E}

local notation "Point" => ℝ × ℝ
local notation "Endo" => E →L[ℝ] E
local notation "Jet" => E × E × E
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Symbol" => Lp (Jet →L[ℝ] E) ∞ ν

omit [I.Boundaryless] in
/-- The literal whole tube has the original left translated tube germ
at every point of the left exterior. -/
theorem spatialSplice_left_tube_germ
    (A : StripData (I := I) σ) (hσ : σ.IsNondegenerate)
    (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (ℓ : ℝ) (C : SpatialStripTube I (M := M) δ Q')
    (hTube : EqOn C.tube (chordFlowSplicedTube A hσ ψ S T eL eR ℓ)
      (Floer.closedStrip ×ˢ univ)) {z : Point} (hz : z ∈ Floer.openStrip) (hs : z.1 < -1) :
    C.tube =ᶠ[𝓝 (z,(0 : E))] fun p ↦ S.tube (p.1+(ℓ,0),eL p.2) := by
  have hClosed : ∀ᶠ p : Point × E in 𝓝 (z,0), p.1 ∈ Floer.closedStrip :=
    continuous_fst.continuousAt.eventually (stripClosed_mem_nhds hz)
  have hc : ContinuousAt (fun p : Point × E ↦ p.1.1) (z,0) :=
    (continuous_fst.comp continuous_fst).continuousAt
  have hLeft : ∀ᶠ p : Point × E in 𝓝 (z,0), p.1.1 < -1 :=
    hc.eventually (isOpen_Iio.mem_nhds hs)
  filter_upwards [hClosed,hLeft] with p hp hps
  rw [hTube ⟨hp,mem_univ _⟩]
  exact chordFlowSplicedTube_left A hσ ψ S T eL eR ℓ p.2 hps.le

omit [I.Boundaryless] in
/-- The literal whole tube has the original right translated tube germ
at every point of the right exterior. -/
theorem spatialSplice_right_tube_germ
    (A : StripData (I := I) σ) (hσ : σ.IsNondegenerate)
    (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (ℓ : ℝ) (C : SpatialStripTube I (M := M) δ Q')
    (hTube : EqOn C.tube (chordFlowSplicedTube A hσ ψ S T eL eR ℓ)
      (Floer.closedStrip ×ˢ univ)) {z : Point} (hz : z ∈ Floer.openStrip) (hs : 1 < z.1) :
    C.tube =ᶠ[𝓝 (z,(0 : E))] fun p ↦ T.tube (p.1+(-ℓ,0),eR p.2) := by
  have hClosed : ∀ᶠ p : Point × E in 𝓝 (z,0), p.1 ∈ Floer.closedStrip :=
    continuous_fst.continuousAt.eventually (stripClosed_mem_nhds hz)
  have hc : ContinuousAt (fun p : Point × E ↦ p.1.1) (z,0) :=
    (continuous_fst.comp continuous_fst).continuousAt
  have hRight : ∀ᶠ p : Point × E in 𝓝 (z,0), 1 < p.1.1 :=
    hc.eventually (isOpen_Ioi.mem_nhds hs)
  filter_upwards [hClosed,hRight] with p hp hps
  rw [hTube ⟨hp,mem_univ _⟩]
  simpa only [sub_eq_add_neg,Prod.neg_mk,neg_zero] using
    chordFlowSplicedTube_right A hσ ψ S T eL eR ℓ p.2 hps.le

omit [I.Boundaryless] in
/-- Literal physical raw-symbol readback on the three tubes determines
both exterior comparisons, including the derivative of the actual
nonlinear zeroth residual. -/
theorem spatialSplice_rawSymbols_conjugate_on_exteriors
    (A : StripData (I := I) σ) (hσ : σ.IsNondegenerate)
    (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) {ℓ : ℝ} (hℓ : 16 ≤ ℓ) (C : SpatialStripTube I (M := M) δ Q')
    (hTube : EqOn C.tube (chordFlowSplicedTube A hσ ψ S T eL eR ℓ)
      (Floer.closedStrip ×ˢ univ))
    (a l r : Symbol)
    (ha : ∀ᵐ z ∂ν, ∀ j : Jet, a z j = j.2.1 + C.pairPrincipalInFrame A z 0 j.2.2 +
      fderiv ℝ (C.pairZerothResidualInFrame A z) 0 j.1)
    (hl : ∀ᵐ z ∂ν, ∀ j : Jet, l z j = j.2.1 + S.pairPrincipalInFrame A z 0 j.2.2 +
      fderiv ℝ (S.pairZerothResidualInFrame A z) 0 j.1)
    (hr : ∀ᵐ z ∂ν, ∀ j : Jet, r z j = j.2.1 + T.pairPrincipalInFrame A z 0 j.2.2 +
      fderiv ℝ (T.pairZerothResidualInFrame A z) 0 j.1)
    (hld : ∀ z ∈ Floer.openStrip, DifferentiableAt ℝ (S.pairZerothResidualInFrame A z) 0)
    (hrd : ∀ z ∈ Floer.openStrip, DifferentiableAt ℝ (T.pairZerothResidualInFrame A z) 0) :
    (∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch ℓ 0 → ∀ j : Jet,
      a z (eL.symm j.1,eL.symm j.2.1,eL.symm j.2.2) = eL.symm (l (z+(ℓ,0)) j)) ∧
    (∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch ℓ 2 → ∀ j : Jet,
      a z (eR.symm j.1,eR.symm j.2.1,eR.symm j.2.2) = eR.symm (r (z+(-ℓ,0)) j)) := by
  have hOpen : ∀ᵐ z ∂ν, z ∈ Floer.openStrip :=
    ae_restrict_mem ((isOpen_Ioo.preimage continuous_snd).measurableSet : MeasurableSet Floer.openStrip)
  constructor
  · have hl' := (measurePreserving_nativeStripShift ℓ).quasiMeasurePreserving.tendsto_ae.eventually hl
    filter_upwards [ha,hl',hOpen] with z haz hlz hz hp j
    have hs : z.1 < -ℓ/16 := hp
    have hs' : z.1 < -1 := by linarith
    have hz' : z+(ℓ,0) ∈ Floer.openStrip := by
      change (z+(ℓ,0)).2 ∈ Ioo (0 : ℝ) 1
      change z.2 ∈ Ioo (0 : ℝ) 1 at hz
      simpa only [Prod.snd_add,add_zero] using hz
    rw [haz,hlz]
    exact S.spatialCentreJet_conjugates_on_exterior C A eL ℓ hz (hld _ hz')
      (spatialSplice_left_tube_germ A hσ ψ S T eL eR ℓ C hTube hz hs') j
  · have hr' := (measurePreserving_nativeStripShift (-ℓ)).quasiMeasurePreserving.tendsto_ae.eventually hr
    filter_upwards [ha,hr',hOpen] with z haz hrz hz hp j
    have hs : ℓ/16 < z.1 := hp
    have hs' : 1 < z.1 := by linarith
    have hz' : z+(-ℓ,0) ∈ Floer.openStrip := by
      change (z+(-ℓ,0)).2 ∈ Ioo (0 : ℝ) 1
      change z.2 ∈ Ioo (0 : ℝ) 1 at hz
      simpa only [Prod.snd_add,add_zero] using hz
    rw [haz,hrz]
    exact T.spatialCentreJet_conjugates_on_exterior C A eR (-ℓ) hz (hrd _ hz')
      (spatialSplice_right_tube_germ A hσ ψ S T eL eR ℓ C hTube hz hs') j

/-- The actual closed-strip finite readback identifies the full centre
tuple on the growing middle patch, using its original within-strip jet. -/
theorem spatialSplice_middleCentreModel_eq_physical
    (C : SpatialStripTube I (M := M) δ Q') (A : StripData (I := I) σ)
    (hσ : σ.IsNondegenerate) (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (J : SmoothAlmostComplexStructure I M)
    (F : Z × E → E) (q : Point → Z) (B : Point → Endo)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {W : Set Z} (hW : IsOpen W)
    (hq : ContDiffOn ℝ ∞ q Floer.closedStrip)
    (hF : ContDiffOn ℝ ∞ F (W ×ˢ ball 0 C.radius))
    (hRead : ∀ z ∈ Floer.closedStrip, |z.1| ≤ ℓ/2 → q z ∈ W ∧
      (∀ x ∈ ball (0 : E) C.radius, F (q z,x) ∈ ψ.target ∧
        C.tube (z,x) = chordFlowChartTube A ψ (z.2,F (q z,x)) ∧
        ∀ w : E, chordFlowPulledStructure A hσ (ψ.symm (F (q z,x))) z.2 w =
          J.toEndomorphism (ψ.symm (F (q z,x))) w) ∧
      B z = fiberDerivative F (q z,0) ∧ (B z).IsInvertible) :
    ∀ z ∈ spatialSpliceFramePatch ℓ 1 ∩ Floer.openStrip,
      compactSpliceCentreModel F (J.chartPushforward ψ.toOpenPartialHomeomorph)
        (q z,fderivWithin ℝ q Floer.closedStrip z) =
        (C.pairPrincipalInFrame A z 0,fderiv ℝ (C.pairZerothResidualInFrame A z) 0,
          (B z).inverse,fderiv ℝ (fun w ↦ (B w).inverse) z) := by
  let U := spatialSpliceFramePatch ℓ 1 ∩ Floer.openStrip
  have hU : IsOpen U := (isOpen_spatialSpliceFramePatch ℓ 1).inter
    (isOpen_Ioo.preimage continuous_snd)
  have hUS : U ⊆ Floer.closedStrip := fun _ hz ↦ Ioo_subset_Icc_self hz.2
  have hBand {z : Point} (hz : z ∈ U) : |z.1| ≤ ℓ/2 := by
    have hs : |z.1| < 7*ℓ/16 := hz.1
    linarith
  have h := spatialSpliceCentreModel_eq_physical C A hσ ψ J F q B hU inter_subset_right hW
    (hq.mono hUS) hF (fun z hz ↦ (hRead z (hUS hz) (hBand hz)).1)
    (fun z hz ↦ (hRead z (hUS hz) (hBand hz)).2.1)
    (fun z hz ↦ (hRead z (hUS hz) (hBand hz)).2.2.1)
    (fun z hz ↦ (hRead z (hUS hz) (hBand hz)).2.2.2)
  intro z hz
  rw [fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz.2)]
  exact h z hz

end JainFirst.Pairwise.TrineGluing
