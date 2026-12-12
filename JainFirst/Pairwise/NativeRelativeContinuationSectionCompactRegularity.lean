module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsInterior
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsFixedBoundary
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
import all JainFirst.Native.BlockF2TraceBound

/-!
# Closed-strip regularity of the same compact relative completed zero

The completed zero, full parameter, weight and retained G/F are those of
the original compact construction. The exact native weak equation supplies
weak CR and interior smoothness. The existing fixed-boundary theorem then
uses the actual Lagrangian embeddings; arbitrary smooth embeddings do not
supply that elliptic boundary hypothesis.


It constructs neither an energy estimate nor a Fredholm certificate.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 NativeRelativeContinuation
  Unconditional.ContinuationData Unconditional.ContinuationEndJets
  NativeSelectedContinuationSection NativeSelectedContinuationZeroCharts
  JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 6000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Parameter" => ℝ × HilbertParameters
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {Edge : Type} [Fintype Edge]
local notation "Target" => Dart Edge → UnitSphere
local notation "Model" => sphereProductModel (Dart Edge)
local notation "Fibre" => Dart Edge → R²
local notation "Jet" => CompactReadoutJet (Dart Edge)

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {A B : StripData (sphereProductForm (Dart Edge))}
  {Qf : CompactContinuationFamily (E := Edge) A B}
  {Qr : CompactContinuationFamily (E := Edge) B A}
  {bf br : HilbertParameters} {p₀ : Parameter}
  {j₀ : SmoothEmbedding I₀ (sphereProductModel (Dart Edge)) ∞ N₀ (Dart Edge → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel (Dart Edge)) ∞ N₁ (Dart Edge → UnitSphere)}
  {input output : C(ChordInterval, Dart Edge → UnitSphere)}
  {u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
    (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output}
  {δ : ℝ}

namespace RetainedCompactSectionConstruction

variable (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u δ)

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The whole retained first-jet background is smooth by its defining
identity; no new coefficient regularity premise is introduced. -/
theorem background_smooth :
    ContDiffOn ℝ ∞ (P.reference.background : Point → Jet) Floer.closedStrip :=
  (P.reference.feature_smooth.prodMk
    (P.reference.feature_smooth.fderivWithin (m := ∞)
      uniqueDiffOn_closedStrip (by simp))).congr P.reference.background_jet

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- A zero in the original completed region satisfies the exact weak CR
predicate for the same G/F and physical coordinate. -/
theorem completed_zero_isWeakCauchyRiemannOn
    (hδ : 0 ≤ δ) {b : StripW1p δ P.reference.planes 4}
    (hb : b ∈ P.reference.tube.region) (q : Parameter)
    (hq : q ∈ compactNeckNeighborhood p₀.1) (hZero : P.sectionMap (b, q) = 0) :
    IsWeakCauchyRiemannOn 4 complexClosedStrip
      (fun z v ↦ P.principal (q, P.reference.background (z.re, z.im), v))
      (fun z v ↦ -P.zeroth (q, P.reference.background (z.re, z.im), v))
      (fun z ↦ P.reference.tube.fullBoundedValue b (z.re, z.im)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hWeak⟩ := P.nativeSection
  have hWeakNative := hWeak b hb q hq hZero
  apply isWeakCauchyRiemannOn_complexClosedStrip (P.reference.tube.fullBoundedValue b)
    (SpatialStripTube.coordinateWeakDerivative b)
    (fun z v ↦ P.principal (q, P.reference.background z, v))
    (fun z v ↦ -P.zeroth (q, P.reference.background z, v))
    (P.reference.tube.fullBoundedValue b).continuous.continuousOn
    (P.reference.tube.fullBoundedValue_memLp hδ b)
    (SpatialStripTube.coordinateWeakDerivative_memLp hδ b)
    (P.reference.tube.fullBoundedValue_hasWeakFDeriv hδ b)
  filter_upwards [hWeakNative,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hw hz
  have hx : P.reference.tube.fullBoundedValue b z ∈ ball 0 P.reference.tube.radius :=
    P.reference.tube.value_ball hb (closedStripValuePoint z)
  rw [P.principal_native q hq z hz _ hx, P.zeroth_native q hq z hz _ hx]
  exact eq_neg_of_add_eq_zero_left hw

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- Existing interior elliptic regularity applies to the actual compact
datum at q. Its complex structure is not frozen at the reference datum. -/
theorem completed_zero_smooth_interior
    (hδ : 0 ≤ δ) {b : StripW1p δ P.reference.planes 4}
    (hb : b ∈ P.reference.tube.region) (q : Parameter)
    (hq : q ∈ compactNeckNeighborhood p₀.1) (hZero : P.sectionMap (b, q) = 0) :
    ContDiffOn ℝ ∞ (P.reference.tube.fullBoundedValue b : Point → Fibre) Floer.openStrip ∧
      ContMDiffOn 𝓘(ℝ, Point) Model ∞
        (stripMap (P.reference.tube.map b)) Floer.openStrip := by
  let S := P.reference.tube
  let Dq := selectedCompactRelativeData Qf Qr bf br q.1 q.2
  let e : ℂ ≃L[ℝ] Point := Complex.equivRealProdCLM
  let Ω : Opens ℂ := ⟨{z | (z.re, z.im) ∈ Floer.openStrip},
    isOpen_Ioo.preimage Complex.continuous_im⟩
  let V : Set (ℂ × Fibre) := (Ω : Set ℂ) ×ˢ ball 0 S.radius
  let feature (r : ℂ × Fibre) : Parameter × (Jet × Fibre) :=
    (q, P.reference.background (r.1.re, r.1.im), r.2)
  have hBgSmooth : ContDiffOn ℝ ∞ (P.reference.background : Point → Jet)
      Floer.openStrip :=
    P.background_smooth.mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hbg : ContDiffOn ℝ ∞
      (fun z : ℂ ↦ P.reference.background (z.re, z.im)) (Ω : Set ℂ) :=
    hBgSmooth.comp e.toContinuousLinearMap.contDiff.contDiffOn (fun _ hz ↦ hz)
  have hfeature : ContDiffOn ℝ ∞ feature V :=
    contDiffOn_const.prodMk
      ((hbg.comp contDiff_fst.contDiffOn (fun (r : ℂ × Fibre) (hr : r ∈ V) ↦ hr.1)).prodMk
        contDiff_snd.contDiffOn)
  have hmaps : MapsTo feature V
      (univ ×ˢ (P.reference.backgroundDomain ×ˢ ball 0 S.radius)) := fun r hr ↦
    ⟨mem_univ _, P.reference.background_mem
      (subset_closure (mem_range_self (r.1.re, r.1.im))), hr.2⟩
  have hgraph : ∀ z ∈ (Ω : Set ℂ), (z, S.fullBoundedValue b (z.re, z.im)) ∈ V :=
    fun z hz ↦ ⟨hz, S.value_ball hb (closedStripValuePoint (z.re, z.im))⟩
  have hJ2 : ∀ᵐ z ∂volume.restrict (Ω : Set ℂ),
      P.principal (q, P.reference.background (z.re, z.im), S.fullBoundedValue b (z.re, z.im)) *
        P.principal (q, P.reference.background (z.re, z.im), S.fullBoundedValue b (z.re, z.im)) =
          -1 := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    have hx : S.fullBoundedValue b (z.re, z.im) ∈ ball 0 S.radius := (hgraph z hz).2
    rw [P.principal_native q hq _ hz _ hx]
    exact S.continuationPrincipalInFrame_mul_self Dq (z.re, z.im) hx
  have hweak := (P.completed_zero_isWeakCauchyRiemannOn hδ hb q hq hZero).mono
    (show (Ω : Set ℂ) ⊆ complexClosedStrip from fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hc : ContDiffOn ℝ ∞
      (fun z : ℂ ↦ S.fullBoundedValue b (z.re, z.im)) (Ω : Set ℂ) :=
    TauCeti.contDiffOn_of_isWeakCauchyRiemannOn (p := 4) (Ω := Ω) (W := V)
      (J := fun z v ↦ P.principal (q, P.reference.background (z.re, z.im), v))
      (η := fun z v ↦ -P.zeroth (q, P.reference.background (z.re, z.im), v))
      (by norm_num) (Ω.isOpen.prod isOpen_ball) (P.principal_smooth.comp hfeature hmaps)
      (P.zeroth_smooth.comp hfeature hmaps).neg hgraph hJ2 hweak
  have hback : MapsTo e.symm Floer.openStrip (Ω : Set ℂ) := by
    intro w hw
    change e (e.symm w) ∈ Floer.openStrip
    simpa only [e.apply_symm_apply] using hw
  have hp := hc.comp e.symm.toContinuousLinearMap.contDiff.contDiffOn hback
  change ContDiffOn ℝ ∞
    (fun w ↦ S.fullBoundedValue b (e (e.symm w))) Floer.openStrip at hp
  have hval : ContDiffOn ℝ ∞ (S.fullBoundedValue b : Point → Fibre) Floer.openStrip := by
    simpa only [e.apply_symm_apply] using hp
  refine ⟨hval, ?_⟩
  have htube := S.tube_smooth.comp ((contDiff_id.contDiffOn.prodMk hval).contMDiffOn)
    (show MapsTo (fun w : Point ↦ (w, S.fullBoundedValue b w)) Floer.openStrip
      (Floer.closedStrip ×ˢ ball (0 : Fibre) S.radius) from fun w hw ↦
        ⟨Ioo_subset_Icc_self hw, S.value_ball hb (closedStripValuePoint w)⟩)
  apply htube.congr
  intro w hw
  change stripMap (S.map b) w = S.tube (w, S.fullBoundedValue b w)
  rw [S.stripMap_eq_tube hb (Ioo_subset_Icc_self hw), S.fullBoundedValue_apply]
  exact congrArg (fun x ↦ S.tube (w, S.value b x))
    (Subtype.ext (closedStripValuePoint_coe (Ioo_subset_Icc_self hw))).symm

/-- The actual original Lagrangian embeddings supply the two elliptic
boundary conditions. Every completed zero in the same region is physically
smooth on the whole closed strip, without a new core or smoothness premise. -/
theorem completed_zero_smooth_closedStrip
    (hj₀ : ((sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate).IsLagrangianEmbedding
      I₀ j₀)
    (hj₁ : ((sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate).IsLagrangianEmbedding
      I₁ j₁)
    (hδ : 0 ≤ δ) {b : StripW1p δ P.reference.planes 4}
    (hb : b ∈ P.reference.tube.region) (q : Parameter)
    (hq : q ∈ compactNeckNeighborhood p₀.1) (hZero : P.sectionMap (b, q) = 0) :
    ContMDiffOn 𝓘(ℝ, Point) Model ∞
      (stripMap (P.reference.tube.map b)) Floer.closedStrip := by
  let S := P.reference.tube
  let Dq := selectedCompactRelativeData Qf Qr bf br q.1 q.2
  let hω : (sphereProductForm (Dart Edge)).IsNondegenerate :=
    (sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate
  let principal : Point → Fibre → Fibre →L[ℝ] Fibre :=
    fun z v ↦ P.principal (q, P.reference.background z, v)
  let zeroth : Point → Fibre → Fibre :=
    fun z v ↦ P.zeroth (q, P.reference.background z, v)
  have hCoefficients : ∀ z ∈ Floer.openStrip, ∀ v ∈ ball (0 : Fibre) S.radius,
      principal z v = S.continuationPrincipalInFrame Dq z v ∧
        zeroth z v = S.continuationZerothResidualInFrame Dq z v :=
    fun z hz v hv ↦ ⟨P.principal_native q hq z hz v hv, P.zeroth_native q hq z hz v hv⟩
  have hWeak := P.completed_zero_isWeakCauchyRiemannOn hδ hb q hq hZero
  have hInterior := (P.completed_zero_smooth_interior hδ hb q hq hZero).2
  exact fixedContinuation_physicalSmooth_closedStrip S b hb Dq hω principal zeroth
    hCoefficients hWeak j₀ j₁ hj₀ hj₁ (P.reference.sides b hb) hInterior

end RetainedCompactSectionConstruction
end JainFirst.Pairwise.NativeRelativeContinuationSection
