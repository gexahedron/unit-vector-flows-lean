module

public import JainFirst.Pairwise.NativeSelectedContinuationReadoutCompletedEquiv
public import JainFirst.Floer.V4.PairExistence.SpatialTubeHamiltonianIntertwining
public import JainFirst.Floer.V4.PairExistence.SpatialTubeCoefficientFirstJet
public import JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Pairwise.HamiltonianImageContinuationVariation
import all JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all JainFirst.Native.BlockF2ClosedCore
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Genuine first-jet covariance at the same native continuation zero

UNCOMPILED SOURCE CANDIDATE. Outside production, contribution manifests,
and compiler acceptance.

At one fixed source point z, the actual state/fibre linearization depends
on H(z,·), J(z,·), and their target derivatives. A private ordinary datum
packages exactly these functions, constant in its auxiliary time. The
entire fibre coefficient germs at z are proved equal before reusing the
existing geometric Hamiltonian first-jet theorem. The original charts,
coordinate fields, source derivatives, family parameter and weight are
unchanged. No claim is made that the native continuation solves this
auxiliary ordinary equation at other source points.

The conclusion is the full four-term symbol identity with the actual
product-rule jet of the readout frame. Identification with the original
relative section derivative is a separate argument in
NativeSelectedContinuationRelativeStateDerivative. This module does not
compare a preglue with a component only on a collar.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Pairwise.NativeSelectedContinuationFredholm
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField)
open JainFirst.NativeInterface.V2.SpatialStripTube (coordinateWeakDerivative)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)

variable {E A X Y H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

local instance geometricReadoutJetFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance geometricReadoutJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))

local instance geometricReadoutJetYProper : ProperSpace (Y × (Point →L[ℝ] Y)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Y) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (Y × (Point →L[ℝ] Y))

/-- Package H(z,·) and J(z,·) solely for a pointwise fibre calculation.
This private datum never replaces the original continuation family. -/
private def pointFrozenStripData (D : ContinuationData form) (z : Point) : StripData form where
  hamiltonian := ⟨fun q ↦ D.hamiltonian (z, q.2),
    D.hamiltonian.property.comp (contMDiff_const.prodMk contMDiff_snd)⟩
  complexStructure := D.complexStructure.comp ⟨fun _ : ℝ ↦ z, contMDiff_const⟩
  tame _t m v := by
    simpa only [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.comp,
      ContMDiffAlmostComplexStructureFamily.ofContMDiff,
      ContMDiffSection.coeFn_mk, ContMDiffMap.coeFn_mk] using D.tame z m v
  invariant _t m v w := by
    simpa only [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.comp,
      ContMDiffAlmostComplexStructureFamily.ofContMDiff,
      ContMDiffSection.coeFn_mk, ContMDiffMap.coeFn_mk] using D.invariant z m v w

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem pointFrozenStripData_hamiltonian
    (D : ContinuationData form) (z : Point) (t : ℝ) (m : M) :
    (pointFrozenStripData D z).hamiltonian (t, m) = D.hamiltonian (z, m) := rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem pointFrozenStripData_structure
    (D : ContinuationData form) (z : Point) (t : ℝ) (m : M) :
    (pointFrozenStripData D z).complexStructure.tangentEndomorphism (t, m) =
      D.complexStructure.tangentEndomorphism (z, m) := by
  simp only [pointFrozenStripData, ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
    ContMDiffAlmostComplexStructureFamily.comp,
    ContMDiffAlmostComplexStructureFamily.ofContMDiff,
    ContMDiffSection.coeFn_mk, ContMDiffMap.coeFn_mk]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem pointFrozenStripData_residual
    (D : ContinuationData form) (z : Point)
    (u : C(ChordInterval × ChordInterval, M)) :
    stripResidual (pointFrozenStripData D z) u z = continuationNativeResidual D u z := by
  simp only [stripResidual, continuationNativeResidual, stripTimeDerivative,
    continuationTimeDerivative, pointFrozenStripData_structure, pointFrozenStripData_hamiltonian]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem pointFrozenStripData_principal
    {δ : ℝ} {P : Bool → ℝ → Submodule ℝ E}
    (S : SpatialStripTube I (M := M) δ P) (D : ContinuationData form)
    (z : Point) (v : E) :
    S.pairPrincipalInFrame (pointFrozenStripData D z) z v =
      S.continuationPrincipalInFrame D z v := by
  classical
  by_cases hv : v ∈ ball 0 S.radius
  · simp only [SpatialStripTube.pairPrincipalInFrame,
      SpatialStripTube.continuationPrincipalInFrame, dite_eq_left hv,
      pointFrozenStripData_structure]
  · simp only [SpatialStripTube.pairPrincipalInFrame,
      SpatialStripTube.continuationPrincipalInFrame, dite_eq_right hv]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem pointFrozenStripData_zeroth
    {δ : ℝ} {P : Bool → ℝ → Submodule ℝ E}
    (S : SpatialStripTube I (M := M) δ P) (D : ContinuationData form)
    (z : Point) (v : E) :
    S.pairZerothResidualInFrame (pointFrozenStripData D z) z v =
      S.continuationZerothResidualInFrame D z v := by
  classical
  by_cases hv : v ∈ ball 0 S.radius
  · simp only [SpatialStripTube.pairZerothResidualInFrame,
      SpatialStripTube.continuationZerothResidualInFrame, dite_eq_left hv,
      pointFrozenStripData_structure, pointFrozenStripData_hamiltonian]
  · simp only [SpatialStripTube.pairZerothResidualInFrame,
      SpatialStripTube.continuationZerothResidualInFrame, dite_eq_right hv]

variable {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set M}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K} {δ : ℝ}

omit [I.Boundaryless] in
/-- The literal retained continuation coefficients have exactly the same
fibre germ at this source point as the auxiliary Hamiltonian coefficients.
The fourth term differentiating the principal coefficient is retained. -/
private theorem continuationCoefficientFirstJet_eq_pointFrozen
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
    {P : Bool → ℝ → Submodule ℝ E}
    {S : SpatialStripTube I (M := M) δ P} {a₀ : HilbertParameters}
    {Ψ : StripW1p δ P 4 × HilbertParameters → StripLp (E := E) 4}
    {L : StripW1p δ P 4 →L[ℝ] StripLp (E := E) 4}
    (Cav : ContinuationSectionCoefficients (Z := Z) S family a₀ Ψ L)
    (a : HilbertParameters) (ξ : Point → E)
    {z : Point} (hz : z ∈ openStrip) (hx : ξ z ∈ ball 0 S.radius)
    (j : E × E × E) :
    spatialCoefficientFirstJet (fun p ↦ Cav.principal (a, p))
        (fun p ↦ Cav.zeroth (a, p)) (Cav.background z) (ξ z)
        (fderivWithin ℝ ξ Floer.closedStrip z (0, 1)) j =
      S.shiftedPairFirstJet (pointFrozenStripData (family.data a) z) ξ z j := by
  let U := Cav.domain ×ˢ ball (0 : E) S.radius
  let q := Cav.background z
  have hU : IsOpen U := Cav.domain_open.prod isOpen_ball
  have hq : (q, ξ z) ∈ U :=
    ⟨Cav.background_mem (subset_closure (mem_range_self z)), hx⟩
  have hG := (((contDiffOn_coeff_freeze a Cav.principal_smooth) _ hq).contDiffAt
    (hU.mem_nhds hq)).differentiableAt (by simp)
  have hF₀ := (((contDiffOn_coeff_freeze a Cav.zeroth_smooth) _ hq).contDiffAt
    (hU.mem_nhds hq)).differentiableAt (by simp)
  have hag : DifferentiableAt ℝ (fun v : E ↦ (q, v)) (ξ z) :=
    ((hasFDerivAt_const q (ξ z)).prodMk (hasFDerivAt_id (ξ z))).differentiableAt
  have hF : DifferentiableAt ℝ (fun v : E ↦ Cav.zeroth (a, q, v)) (ξ z) :=
    hF₀.comp (ξ z) hag
  have hPG : (fun v : E ↦ Cav.principal (a, q, v)) =ᶠ[𝓝 (ξ z)]
      S.pairPrincipalInFrame (pointFrozenStripData (family.data a) z) z := by
    filter_upwards [isOpen_ball.mem_nhds hx] with v hv
    exact (Cav.principal_native a z hz v hv).trans
      (pointFrozenStripData_principal S (family.data a) z v).symm
  have hPF : (fun v : E ↦ Cav.zeroth (a, q, v)) =ᶠ[𝓝 (ξ z)]
      S.pairZerothResidualInFrame (pointFrozenStripData (family.data a) z) z := by
    filter_upwards [isOpen_ball.mem_nhds hx] with v hv
    exact (Cav.zeroth_native a z hz v hv).trans
      (pointFrozenStripData_zeroth S (family.data a) z v).symm
  exact S.spatialCoefficientFirstJet_eq_shiftedPairFirstJet
    (pointFrozenStripData (family.data a) z) ξ z
    (fun p ↦ Cav.principal (a, p)) (fun p ↦ Cav.zeroth (a, p)) q hG hF hPG hPF j

variable {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A}
  {C : RetainedNativeChart (Z := X × (Point →L[ℝ] X)) family δ
    lower upper lowerBrane upperBrane input output}
  {C' : RetainedNativeChart (Z := Y × (Point →L[ℝ] Y)) family δ
    lower upper lowerBrane upperBrane input output}
  {x : StripW1p δ C.planes 4} {y : StripW1p δ C'.planes 4}

/-- The complete geometric symbol covariance at the same original native
zero and same actual family parameter. The raw product-rule jet and all
four coefficient terms are retained. -/
theorem continuationReadout_geometricFirstJet
    (hω : form.IsNondegenerate)
    (g : ChartReadoutGeometry incl C) (g' : ChartReadoutGeometry incl C')
    (hx : x ∈ C.tube.core) (hy : y ∈ C'.tube.core)
    {a : HilbertParameters}
    (v : ContinuationStrip (family.data a) lower upper input output)
    (hMap : C.tube.map x = v.map) (hMap' : C'.tube.map y = v.map)
    (hEnd : ContinuationStripFullEndJets v δ)
    {z : Point} (hz : z ∈ openStrip) (j : E × E × E) :
    spatialCoefficientFirstJet (fun p ↦ C'.coefficients.principal (a, p))
        (fun p ↦ C'.coefficients.zeroth (a, p)) (C'.coefficients.background z)
        (C'.tube.fullBoundedValue y z)
        (fderivWithin ℝ (C'.tube.fullBoundedValue y) Floer.closedStrip z (0, 1))
        (stripFibreJetField (chartReadoutFrameChange g g' x y) z j) =
      chartReadoutFrameChange g g' x y z
        (spatialCoefficientFirstJet (fun p ↦ C.coefficients.principal (a, p))
          (fun p ↦ C.coefficients.zeroth (a, p)) (C.coefficients.background z)
          (C.tube.fullBoundedValue x z)
          (fderivWithin ℝ (C.tube.fullBoundedValue x) Floer.closedStrip z (0, 1)) j) := by
  let gx := g.atNativeSolution hx v hMap hEnd
  let gy := g'.atNativeSolution hy v hMap' hEnd
  let ξ := C.tube.fullBoundedValue x
  let η := C'.tube.fullBoundedValue y
  let F := chartReadoutFrameChange g g' x y
  let Az := pointFrozenStripData (family.data a) z
  have hzC : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
  have hξ : ContDiffOn ℝ ∞ (fun w ↦ ξ w) Floer.closedStrip := gx.coordinate_smooth
  have hη : ContDiffOn ℝ ∞ (fun w ↦ η w) Floer.closedStrip := gy.coordinate_smooth
  have hSmooth : ContDiffOn ℝ ∞ F Floer.closedStrip := (retainedReadoutFrameChange_memLp gx gy).1
  have hR := C.tube.core_subset_region hx
  have hR' := C'.tube.core_subset_region hy
  have hSame : C.tube.map x = C'.tube.map y := hMap.trans hMap'.symm
  have hBall (w : Point) (_hw : w ∈ Floer.closedStrip) : ξ w ∈ ball 0 C.tube.radius := by
    change C.tube.fullBoundedValue x w ∈ ball 0 C.tube.radius
    rw [C.tube.fullBoundedValue_apply]
    exact C.tube.value_ball hR _
  have hBall' (w : Point) (_hw : w ∈ Floer.closedStrip) : η w ∈ ball 0 C'.tube.radius := by
    change C'.tube.fullBoundedValue y w ∈ ball 0 C'.tube.radius
    rw [C'.tube.fullBoundedValue_apply]
    exact C'.tube.value_ball hR' _
  have hPhysical (w : Point) (hw : w ∈ Floer.closedStrip) :
      C.tube.tube (w, ξ w) = C'.tube.tube (w, η w) := by
    change C.tube.tube (w, C.tube.fullBoundedValue x w) =
      C'.tube.tube (w, C'.tube.fullBoundedValue y w)
    rw [← C.tube.stripMap_eq_tube_fullBoundedValue hR hw,
      ← C'.tube.stripMap_eq_tube_fullBoundedValue hR' hw, hSame]
  have hFrames (w : Point) (hw : w ∈ Floer.closedStrip) :
      F w = (C'.tube.tube_frame w (η w) (hBall' w hw) : E ≃L[ℝ] E).toContinuousLinearMap.comp
        (C.tube.tube_frame w (ξ w) (hBall w hw) : E ≃L[ℝ] E).symm.toContinuousLinearMap := by
    have h := chartReadoutFrameChange_eq_frames g g' x y hR hR' hSame hw
    rw [C.tube.frame_eq_tubeFrame_fullBoundedValue hR hw (hBall w hw),
      C'.tube.frame_eq_tubeFrame_fullBoundedValue hR' hw (hBall' w hw)] at h
    exact h
  have hResidual : continuationNativeResidual (family.data a) v.map z = 0 := v.equation z hz
  have hZero : C.tube.shiftedPairResidual ξ Az z 0 = 0 := by
    change C.tube.shiftedPairResidual (C.tube.fullBoundedValue x) Az z 0 = 0
    rw [C.tube.shiftedPairResidual_fullBoundedValue_zero Az hx hz]
    change C.tube.frame x z
      (stripResidual (pointFrozenStripData (family.data a) z) (C.tube.map x) z) = 0
    rw [pointFrozenStripData_residual, hMap, hResidual, map_zero]
  have hZero' : C'.tube.shiftedPairResidual η Az z 0 = 0 := by
    change C'.tube.shiftedPairResidual (C'.tube.fullBoundedValue y) Az z 0 = 0
    rw [C'.tube.shiftedPairResidual_fullBoundedValue_zero Az hy hz]
    change C'.tube.frame y z
      (stripResidual (pointFrozenStripData (family.data a) z) (C'.tube.map y) z) = 0
    rw [pointFrozenStripData_residual, hMap', hResidual, map_zero]
  have hFD := ((hSmooth z hzC).contDiffAt (stripClosed_mem_nhds hz)).differentiableAt (by simp)
  have hInter := C.tube.shiftedPairFirstJet_intertwines C'.tube Az ξ η
    hω hξ hη hBall hBall' hPhysical F hz hFD hFrames hZero hZero' j
  have hOld := continuationCoefficientFirstJet_eq_pointFrozen C.coefficients a ξ hz (hBall z hzC) j
  have hNew := continuationCoefficientFirstJet_eq_pointFrozen C'.coefficients a η hz
    (hBall' z hzC) (stripFibreJetField F z j)
  exact hNew.trans (hInter.trans (congrArg (F z) hOld.symm))

/-- The same full symbol identity in the original completed weak slots.
Weak-derivative uniqueness, rather than a replacement representative,
identifies both states' actual transverse derivatives almost everywhere. -/
theorem continuationReadout_geometricFirstJet_ae
    (hω : form.IsNondegenerate)
    (g : ChartReadoutGeometry incl C) (g' : ChartReadoutGeometry incl C')
    (hx : x ∈ C.tube.core) (hy : y ∈ C'.tube.core)
    {a : HilbertParameters}
    (v : ContinuationStrip (family.data a) lower upper input output)
    (hMap : C.tube.map x = v.map) (hMap' : C'.tube.map y = v.map)
    (hEnd : ContinuationStripFullEndJets v δ) (hδ : 0 ≤ δ) :
    ∀ᵐ z ∂(volume.restrict openStrip : Measure Point), ∀ j : E × E × E,
      spatialCoefficientFirstJet (fun p ↦ C'.coefficients.principal (a, p))
          (fun p ↦ C'.coefficients.zeroth (a, p)) (C'.coefficients.background z)
          (C'.tube.fullBoundedValue y z) (coordinateWeakDerivative y z (0, 1))
          (stripFibreJetField (chartReadoutFrameChange g g' x y) z j) =
        chartReadoutFrameChange g g' x y z
          (spatialCoefficientFirstJet (fun p ↦ C.coefficients.principal (a, p))
            (fun p ↦ C.coefficients.zeroth (a, p)) (C.coefficients.background z)
            (C.tube.fullBoundedValue x z) (coordinateWeakDerivative x z (0, 1)) j) := by
  let gx := g.atNativeSolution hx v hMap hEnd
  let gy := g'.atNativeSolution hy v hMap' hEnd
  have hξ : ContDiffOn ℝ 1 (C.tube.fullBoundedValue x : Point → E) openStrip :=
    (gx.coordinate_smooth.of_le (by simp)).mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hη : ContDiffOn ℝ 1 (C'.tube.fullBoundedValue y : Point → E) openStrip :=
    (gy.coordinate_smooth.of_le (by simp)).mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  filter_upwards [C.tube.coordinateWeakDerivative_ae_fderiv hδ x hξ,
    C'.tube.coordinateWeakDerivative_ae_fderiv hδ y hη,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hxD hyD hz
  intro j
  rw [hxD, hyD]
  have h := continuationReadout_geometricFirstJet hω g g' hx hy v hMap hMap' hEnd hz j
  simpa only [fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)] using h

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
