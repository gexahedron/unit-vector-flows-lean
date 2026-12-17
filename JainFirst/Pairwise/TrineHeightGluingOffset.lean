module

public import JainFirst.Pairwise.TrineSpatialGluingOffsetReadout
public import JainFirst.Pairwise.TrineSpatialGluingNonlinearWhole
import all JainFirst.Pairwise.TrineSpatialGluingNonlinearWhole
import all JainFirst.Floer.V4.PairExistence.SpatialSpliceCoefficientAssembly
import all JainFirst.Floer.V4.PairExistence.SpatialSpliceFeatureBackground
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-!
# The restored offset of the physical whole-strip equation

The middle residual is transferred through the same actual inverse
frame used by the patch construction. The exterior residual is zero
because the physical centre is the literal pregluing. Thus the original
weighted chart error supplies the offset of the whole nonlinear section.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 512

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "P" => TrineProduct
local notation "hω" => isSymplectic_trineProductForm
local notation "Point" => (ℝ × ℝ)
local notation "Features" => TrineSpatialFeatures
local notation "PairFeatures" => (Features × Features × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D middle output) (v : Strip D input middle)
  (T : StripProductTransport (trineSpatialIndexedMap u.map))
  (S : StripProductTransport (trineSpatialIndexedMap v.map))
  {δ : ℝ} (L : TrineSpatialGluingComponent u T δ) (R : TrineSpatialGluingComponent v S δ)
  (ψ : Chart) (eL eR : Fibre ≃L[ℝ] Fibre)

local notation "Φ" => compactChordSplice (trineGluingChordReadout u.map D ψ)
  (trineGluingChordReadout v.map D ψ) eL eR
local notation "J" => triangleProductStructure.chartPushforward ψ.toOpenPartialHomeomorph
local notation "q" => spatialSpliceMiddleFeature
  (trineSpatialResidualFeatureMap u.map T) (trineSpatialResidualFeatureMap v.map S)
local notation "F" => trineSpatialGluingWholeResidual u.map v.map D ψ eL eR
local notation "b" => trineSpatialGluingWholeBackground u v T S L.background R.background
local notation "N" => chordSplicedCoordinate D (hω).isNondegenerate ψ L.tube R.tube eL eR
local notation "A" => chordSplicedFibreJacobian D (hω).isNondegenerate ψ L.tube R.tube eL eR
local notation "η" => chordFlowChartPreglueCoordinate D hω u v ψ

/-- On the fixed neck the whole nonlinear residual is exactly its
finite middle coefficient, using the actual complete first feature jet. -/
theorem trineSpatialGluingWholeResidual_eq_middle_on_neck (ℓ : ℝ)
    {z : Point} (hz : z ∈ chordPreglueWindow) (x : Fibre) :
    F (b ℓ z,x) = compactSpliceLowerOrder Φ J ((q ℓ z,fderiv ℝ (q ℓ) z),x) := by
  have hL : spatialSpliceExteriorWeight false z.1 = 0 := by
    change TauCeti.Floer.pregluingCutoff (2*z.1+3) = 0
    exact TauCeti.Floer.pregluingCutoff_of_one_le (by linarith [hz.1.1])
  have hR : spatialSpliceExteriorWeight true z.1 = 0 := by
    change TauCeti.Floer.pregluingCutoff (2*(-z.1)+3) = 0
    exact TauCeti.Floer.pregluingCutoff_of_one_le (by linarith [hz.1.2])
  rw [trineSpatialGluingWholeResidual,trineSpatialGluingWholeBackground_apply]
  simp only [assembleSpatialSpliceCoefficient,hL,hR,zero_smul,zero_add,sub_zero,one_smul]
  rw [spatialSpliceMiddleBackground_apply _ _ _ _ _ (Ioo_subset_Icc_self hz.2)
    (by exact (abs_le.mpr hz.1).trans (by norm_num : (1 : ℝ) ≤ 2)),
    fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz.2)]

/-- The literal whole coefficient has an offset in the original
weighted target, bounded by the actual inverse-frame norm times the
original chart residual. Every centre and derivative is identified. -/
theorem exists_trineSpatialGluingWholeOffset (ℓ : ℝ)
    {planes : Bool → ℝ → Submodule ℝ Fibre}
    (C : SpatialStripTube I₃ (M := P) δ planes)
    (hMap : EqOn (stripMap (C.map 0)) (chordFlowChartPreglue D hω u v ψ ℓ) Floer.closedStrip)
    (W : Set PairFeatures) (hW : IsOpen W)
    (hΦ : ContDiffOn ℝ ∞ Φ (W ×ˢ ball 0 C.radius))
    (hNeck : ∀ z ∈ Floer.openStrip, |z.1| < 2 →
      q ℓ z ∈ W ∧ ∀ x ∈ ball (0 : Fibre) C.radius, Φ (q ℓ z,x) = N ℓ z x)
    (hJac : ∀ z ∈ chordPreglueWindow, A ℓ z = fiberDerivative Φ (q ℓ z,0))
    (hPhysical : ∀ z ∈ Floer.openStrip, F (b ℓ z,0) = C.pairZerothResidualInFrame D z 0)
    (hCont : ContinuousOn (fun z ↦ F (b ℓ z,0)) Floer.openStrip)
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ z ∈ chordPreglueWindow, ‖(A ℓ z).inverse‖ ≤ M)
    (e : StripLp (E := Fibre) 4)
    (he : (e : Point → Fibre) =ᵐ[μ] weightedChartPreglueResidual J (η ℓ) δ) :
    ∃ e' : StripLp (E := Fibre) 4,
      (e' : Point → Fibre) =ᵐ[μ] (fun z ↦ Real.exp (δ*|z.1|) • F (b ℓ z,0)) ∧
      ‖e'‖ ≤ M*‖e‖ := by
  have hq : ContDiffOn ℝ ∞ (q ℓ) Floer.closedStrip :=
    contDiffOn_spatialSpliceMiddleFeature _ _ ℓ
      (contDiffOn_trineSpatialResidualFeatureMap u.map T u.smooth)
      (contDiffOn_trineSpatialResidualFeatureMap v.map S v.smooth)
  apply exists_spatialSplice_restored_offset J (η ℓ) δ e he
    (fun z ↦ F (b ℓ z,0)) hCont (fun z ↦ (A ℓ z).inverse) hM hBound
  · intro z hz
    have hs : |z.1| < 2 := (abs_le.mpr hz.1).trans_lt (by norm_num)
    have hMem := (hNeck z hz.2 hs).1
    have hΦ0 : DifferentiableAt ℝ Φ (q ℓ z,0) :=
      ((hΦ _ ⟨hMem,mem_ball_self C.radius_pos⟩).contDiffAt
        ((hW.prod isOpen_ball).mem_nhds ⟨hMem,mem_ball_self C.radius_pos⟩)).differentiableAt (by simp)
    have hqd : DifferentiableAt ℝ (q ℓ) z :=
      ((hq z (Ioo_subset_Icc_self hz.2)).contDiffAt (stripClosed_mem_nhds hz.2)).differentiableAt (by simp)
    have hCentre : (fun w ↦ Φ (q ℓ w,0)) =ᶠ[𝓝 z] η ℓ := by
      have hU : IsOpen {w : Point | w ∈ Floer.openStrip ∧ |w.1| < 2} :=
        (isOpen_Ioo.preimage continuous_snd).inter
          (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const)
      filter_upwards [hU.mem_nhds (show z ∈ {w : Point | w ∈ Floer.openStrip ∧ |w.1| < 2} from ⟨hz.2,hs⟩)]
        with w hw
      exact ((hNeck w hw.1 hw.2).2 0 (mem_ball_self C.radius_pos)).trans
        (trineHeight_chordSplicedCoordinate_zero_eq_preglue D u v ψ L.tube R.tube
          L.map_zero R.map_zero eL eR ℓ (Ioo_subset_Icc_self hw.1))
    rw [trineSpatialGluingWholeResidual_eq_middle_on_neck u v T S L R ψ eL eR ℓ hz,
      compactSpliceLowerOrder_zero_eq_chosenCentreJet Φ J (q ℓ) (η ℓ) z hΦ0 hqd hCentre,hJac z hz]
  · intro z hz hOuter
    rw [hPhysical z hz]
    exact trineSpatial_pairZeroth_zero_off_neck C D u v ψ ℓ hMap hz hOuter

end JainFirst.Pairwise.TrineAmbient
