module

public import JainFirst.Pairwise.TrineHeightGluingOffsetResidual
public import JainFirst.Floer.V4.PairExistence.SpatialSpliceRestoredOffset
public import JainFirst.Floer.V4.PairExistence.SpatialStripGeometricSection
public import JainFirst.Floer.V4.PairExistence.SpatialChordSpliceCompatibility
public import JainFirst.Floer.V4.PairExistence.CompactSpatialSpliceCoefficients
import all JainFirst.Floer.V4.PairExistence.SpatialChordSpliceCompatibility
import all JainFirst.Floer.V4.PairExistence.CompactSpatialSpliceCoefficients
import all JainFirst.Analysis.SpatialChartMixedDifferential
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Native.BlockC2Geometry
import all JainFirst.Floer.V4.PairExistence.ChordFlowPreglueL4
import all JainFirst.Floer.Strip

/-!
# The physical centre residual in the actual splice frame

The zeroth-order coefficient at zero displacement is the original
geometric residual. In the middle chart it is the coordinate residual
multiplied by the actual inverse fibre derivative. Outside the neck it
vanishes because the physical centre agrees with an original solution.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

namespace JainFirst.Floer.V4

open JainFirst.Analysis

variable {Z E : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The finite zeroth-order coefficient reads the full ordinary first
jet of its actual centre, in the actual inverse fibre frame. -/
theorem compactSpliceLowerOrder_zero_eq_centreJet
    (Φ : Z × E → E) (J : E → E →L[ℝ] E) (q : (ℝ × ℝ) → Z) (z : ℝ × ℝ)
    (hΦ : DifferentiableAt ℝ Φ (q z,0)) (hq : DifferentiableAt ℝ q z) :
    compactSpliceLowerOrder Φ J ((q z,fderiv ℝ q z),0) =
      (fiberDerivative Φ (q z,0)).inverse
        (chartPreglueJetMap J (Φ (q z,0),
          fderiv ℝ (fun w ↦ Φ (q w,0)) z (1,0),
          fderiv ℝ (fun w ↦ Φ (q w,0)) z (0,1))) := by
  have h := (compactSpliceCoefficients_eq_actual Φ J q hΦ hq).2
  rw [chartFibre_comp_baseJet Φ q hΦ hq] at h
  simpa only [spatialChartCRResidual,chartBaseFDeriv,chartPreglueJetMap] using h

/-- A local equality of the finite centre with the chosen preglue
coordinate identifies both derivative directions in the residual. -/
theorem compactSpliceLowerOrder_zero_eq_chosenCentreJet
    (Φ : Z × E → E) (J : E → E →L[ℝ] E) (q : (ℝ × ℝ) → Z)
    (η : (ℝ × ℝ) → E) (z : ℝ × ℝ)
    (hΦ : DifferentiableAt ℝ Φ (q z,0)) (hq : DifferentiableAt ℝ q z)
    (hCentre : (fun w ↦ Φ (q w,0)) =ᶠ[𝓝 z] η) :
    compactSpliceLowerOrder Φ J ((q z,fderiv ℝ q z),0) =
      (fiberDerivative Φ (q z,0)).inverse
        (chartPreglueJetMap J (η z,fderiv ℝ η z (1,0),fderiv ℝ η z (0,1))) := by
  rw [compactSpliceLowerOrder_zero_eq_centreJet Φ J q z hΦ hq,hCentre.fderiv_eq]
  have hz : Φ (q z,0) = η z := hCentre.self_of_nhds
  rw [hz]

end JainFirst.Floer.V4

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "P" => TrineProduct
local notation "hω" => isSymplectic_trineProductForm
local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Zero displacement reads the original geometric residual in the
physical frame of the supplied spatial tube. -/
theorem trineSpatial_pairZeroth_zero_eq_frameResidual
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (C : SpatialStripTube I₃ (M := P) δ planes) (D : StripData trineProductForm)
    {z : Point} (hz : z ∈ Floer.openStrip) :
    C.pairZerothResidualInFrame D z 0 = C.frame 0 z (stripResidual D (C.map 0) z) := by
  have hjet : (((0 : StripW1p δ planes 4).val) : Point → Fibre × Fibre × Fibre) =ᵐ[μ]
      stripJet δ (fun _ : Point ↦ (0 : Fibre)) := by
    exact (Lp.coeFn_zero (Fibre × Fibre × Fibre) 4 μ).trans
      (Eventually.of_forall fun z ↦ by simp [stripJet]; rfl)
  have h := C.frame_stripResidual_eq_pairCoefficients D C.zero_mem_core (fun _ ↦ 0)
    contDiffOn_const hjet hz
  simpa only [fderivWithin_const_apply,zero_apply,map_zero,zero_add] using h.symm

/-- The genuine displaced residual vanishes off the neck when the
centre is the literal pregluing of the two original strips. -/
theorem trineSpatial_pairZeroth_zero_off_neck
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (C : SpatialStripTube I₃ (M := P) δ planes) (D : StripData trineProductForm)
    {input middle output : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D middle output) (v : Strip D input middle) (ψ : Chart) (ℓ : ℝ)
    (hMap : EqOn (stripMap (C.map 0)) (chordFlowChartPreglue D hω u v ψ ℓ) Floer.closedStrip)
    {z : Point} (hz : z ∈ Floer.openStrip) (hNeck : z ∉ chordPreglueWindow) :
    C.pairZerothResidualInFrame D z 0 = 0 := by
  have hs : 1 < |z.1| := by
    apply lt_of_not_ge
    intro hs
    exact hNeck ⟨abs_le.mp hs,hz⟩
  rw [trineSpatial_pairZeroth_zero_eq_frameResidual C D hz,
    chordFlowChartPreglue_residual_zero_off_neck D hω u v ψ ℓ (C.map 0) hMap hz hs,map_zero]

/-- The zero-displacement coordinate of the fixed-alignment spatial
tube is the same chosen preglue coordinate on the original closed strip. -/
theorem trineHeight_chordSplicedCoordinate_zero_eq_preglue
    (D : StripData trineProductForm)
    {input middle output : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D middle output) (v : Strip D input middle) (ψ : Chart)
    {δ : ℝ} {P₀ P₁ : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube I₃ (M := P) δ P₀) (T : SpatialStripTube I₃ (M := P) δ P₁)
    (hS : S.map 0 = u.map) (hT : T.map 0 = v.map)
    (eL eR : Fibre ≃L[ℝ] Fibre) (ℓ : ℝ) {z : Point} (hz : z ∈ Floer.closedStrip) :
    chordSplicedCoordinate D (hω).isNondegenerate ψ S T eL eR ℓ z 0 =
      chordFlowChartPreglueCoordinate D hω u v ψ ℓ z := by
  have hLeft (w : Point) (hw : w ∈ Floer.closedStrip) :
      SpatialStripTube.coordinateTube (S.undoHamiltonian D (hω).isNondegenerate) ψ (w,0) =
        ψ (stripMap (chordFlowStraightenedMap (hω).isNondegenerate u) w) := by
    change ψ ((S.undoHamiltonian D (hω).isNondegenerate).tube (w,0)) = _
    rw [S.undoHamiltonian_tube D (hω).isNondegenerate hw,spatialTube_zero_eq,hS]
    change _ = ψ (chordFlow D (chordParameter w.2 : ℝ) 0 (stripMap u.map w))
    rw [congrArg Subtype.val (projIcc_of_mem zero_le_one hw)]
  have hRight (w : Point) (hw : w ∈ Floer.closedStrip) :
      SpatialStripTube.coordinateTube (T.undoHamiltonian D (hω).isNondegenerate) ψ (w,0) =
        ψ (stripMap (chordFlowStraightenedMap (hω).isNondegenerate v) w) := by
    change ψ ((T.undoHamiltonian D (hω).isNondegenerate).tube (w,0)) = _
    rw [T.undoHamiltonian_tube D (hω).isNondegenerate hw,spatialTube_zero_eq,hT]
    change _ = ψ (chordFlow D (chordParameter w.2 : ℝ) 0 (stripMap v.map w))
    rw [congrArg Subtype.val (projIcc_of_mem zero_le_one hw)]
  change z.2 ∈ Icc (0 : ℝ) 1 at hz
  have hL : z+(ℓ,0) ∈ Floer.closedStrip := by
    change (z+(ℓ,0)).2 ∈ Icc (0 : ℝ) 1
    simpa only [Prod.snd_add,add_zero] using hz
  have hR : z-(ℓ,0) ∈ Floer.closedStrip := by
    change (z-(ℓ,0)).2 ∈ Icc (0 : ℝ) 1
    simpa only [Prod.snd_sub,sub_zero] using hz
  simp only [chordSplicedCoordinate_zero,chordFlowChartPreglueCoordinate,TauCeti.Floer.preglue,
    hLeft _ hL,hRight _ hR,Function.comp_apply]

end JainFirst.Pairwise.TrineAmbient
