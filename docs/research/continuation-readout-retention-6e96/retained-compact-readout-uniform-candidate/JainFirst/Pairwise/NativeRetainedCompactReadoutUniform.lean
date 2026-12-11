module

public import JainFirst.Pairwise.NativeRetainedCompactOffCentreCovariance
public import JainFirst.Analysis.RegionalReadoutJets
public import JainFirst.Unconditional.ContinuationBreakingFrames.Restored
public import JainFirst.Native.StripAnalysis.StripSourceTranslation
import all JainFirst.Analysis.RegionalReadoutJets
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Uniform first jets in the original retained compact readout

The compact feature set of the preglue and the projection of the closure
of the original readout background give one compact domain. One positive
estimation radius and one constant are chosen before every framed preglue,
source shift, local displacement and source point.

Both actual Gram changes and their full source derivatives are bounded.
The two derivatives of the actual Gram readers in the fibre variable are
bounded at the same states. The original tube, its radius, its weight and
its physical readout are retained; the smaller radius is only a region
on which to estimate the original maps.

Only local smallness of the displacement and its first derivative is
used. No second derivative of the bounded background, global smallness
outside the region, physical-map equality, zero equation, frame bound,
inverse bound or coefficient comparison is assumed.

Uncompiled research source. This is a uniform finite-dimensional estimate,
not a completed cut map or the final phase-sliced right inverse.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 180000

local instance retainedUniformExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "R²" => EuclideanSpace ℝ (Fin 2)

/-- A compact finite domain bounds the full derivative at the actual point.
The parameter map is only required to be smooth at that point. -/
private theorem retained_uniform_compact_map_firstJet
    {Z Y : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Φ : Z → Y) {K U : Set Z} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hΦ : ContDiffOn ℝ ∞ Φ U) (D : ℝ) :
    ∃ B ≥ (0 : ℝ), ∀ (q : Point → Z) (z : Point),
      ContDiffAt ℝ ∞ q z → q z ∈ K → ‖fderiv ℝ q z‖ ≤ D →
      ContDiffAt ℝ ∞ (Φ ∘ q) z ∧
        ‖Φ (q z)‖ ≤ B ∧ ‖fderiv ℝ (Φ ∘ q) z‖ ≤ B := by
  obtain ⟨BV, hBV⟩ := hK.exists_bound_of_continuousOn (hΦ.continuousOn.mono hKU)
  obtain ⟨BD, hBD⟩ := hK.exists_bound_of_continuousOn
    ((hΦ.continuousOn_fderiv_of_isOpen hU (by simp)).mono hKU)
  let B := max (max 0 BV) (max 0 BD * max 0 D)
  refine ⟨B, (le_max_left 0 BV).trans (le_max_left _ _), fun q z hq hqK hD ↦ ?_⟩
  have hΦAt := hΦ.contDiffAt (hU.mem_nhds (hKU hqK))
  refine ⟨hΦAt.comp z hq,
    ((hBV _ hqK).trans (le_max_right _ _)).trans (le_max_left _ _), ?_⟩
  rw [((hΦAt.differentiableAt (by simp)).hasFDerivAt.comp z
    (hq.differentiableAt (by simp)).hasFDerivAt).fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul ((hBD _ hqK).trans (le_max_right _ _))
      (hD.trans (le_max_right _ _)) (norm_nonneg _) (le_max_left _ _)).trans
        (le_max_right _ _))

/-- The derivative of a Gram reader in its fibre variable is controlled
by the full finite derivative on the same compact injectivity domain. -/
private theorem retained_uniform_reader_fibre_deriv
    {Z E W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (R : Z × E → W) (hR : ContDiff ℝ ∞ R) {K : Set (Z × E)}
    (hK : IsCompact K) (hInj : K ⊆ {p | Injective (fiberDerivative R p)}) :
    ∃ B ≥ (0 : ℝ), ∀ p ∈ K,
      ‖fderiv ℝ (fun x : E ↦
        cobordismFixedBoundary_smoothLeftInverse (fiberDerivative R (p.1, x))) p.2‖ ≤ B := by
  let U : Set (Z × E) := {p | Injective (fiberDerivative R p)}
  let L (p : Z × E) := cobordismFixedBoundary_smoothLeftInverse (fiberDerivative R p)
  have hU : IsOpen U :=
    (ContinuousLinearMap.isOpen_injective (𝕜 := ℝ) (E := E) (F := W)).preimage
      (RegionalReadoutJets.contDiff_readout_fiberDerivative hR).continuous
  have hL : ContDiffOn ℝ ∞ L U :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp
      (RegionalReadoutJets.contDiff_readout_fiberDerivative hR).contDiffOn (fun _ hp ↦ hp)
  obtain ⟨BD, hBD⟩ := hK.exists_bound_of_continuousOn
    ((hL.continuousOn_fderiv_of_isOpen hU (by simp)).mono hInj)
  refine ⟨max 0 BD, le_max_left _ _, fun p hp ↦ ?_⟩
  have hLp : DifferentiableAt ℝ L p :=
    (hL.contDiffAt (hU.mem_nhds (hInj hp))).differentiableAt (by simp)
  rw [(hasFDerivAt_fiberDerivative L hLp).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (le_max_left 0 BD)
  intro v
  change ‖fderiv ℝ L p (0, v)‖ ≤ max 0 BD * ‖v‖
  calc
    _ ≤ ‖fderiv ℝ L p‖ * ‖((0 : Z), v)‖ := (fderiv ℝ L p).le_opNorm _
    _ ≤ max 0 BD * ‖v‖ := by
      simpa only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg v)] using
        mul_le_mul_of_nonneg_right ((hBD p hp).trans (le_max_right _ _)) (norm_nonneg v)

variable {D : Type} [Fintype D]
local notation "Target" => (D → UnitSphere)
local notation "Fibre" => (D → R²)
local notation "Ambient" => (D → Vec3)
local notation "I" => sphereProductModel D
local notation "ι" => sphereProductInclusion D
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "Feature" => CompactReadoutFeature D

private theorem retained_uniform_inclusion_eq :
    (incl : Target → Ambient) = ι := by
  rw [cobordismFixedBoundary_sphereProductInclusion, SmoothEmbedding.coe_ofIsSmoothEmbedding]

/-- Differentiating the original readout in its fibre uses only its
equality on the original radius ball, including the closed strip. -/
private theorem retained_uniform_shifted_vertical_eq
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (S : SpatialStripTube I (M := Target) δ planes)
    (R : Z × Fibre → Ambient) (hR : ContDiff ℝ ∞ R) (χ : Point → Z)
    (hRead : ∀ z ∈ Floer.closedStrip, ∀ x ∈ ball (0 : Fibre) S.radius,
      R (χ z, x) = ι (S.tube (z, x)))
    (shift : ℝ) {z : Point} (hz : z ∈ Floer.closedStrip) {x : Fibre}
    (hx : x ∈ ball (0 : Fibre) S.radius) :
    vertical (S.ambientShift ι shift) z x = fiberDerivative R (χ (z + (shift, 0)), x) := by
  have hzShift : z + (shift, 0) ∈ Floer.closedStrip := by
    change (z + (shift, 0)).2 ∈ Icc (0 : ℝ) 1
    change z.2 ∈ Icc (0 : ℝ) 1 at hz
    simpa only [Prod.snd_add, add_zero] using hz
  have he : (fun y : Fibre ↦ S.ambientShift ι shift (z, y)) =ᶠ[𝓝 x]
      fun y ↦ R (χ (z + (shift, 0)), y) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact (hRead _ hzShift y hy).symm
  change fderiv ℝ (fun y : Fibre ↦ S.ambientShift ι shift (z, y)) x = _
  exact he.fderiv_eq.trans
    (hasFDerivAt_fiberDerivative R (hR.differentiable (by simp) _)).fderiv

/-- Equality on the original fibre ball also retains the derivative of
the actual Gram reader, not only its value. -/
private theorem retained_uniform_shifted_reader_deriv_eq
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (S : SpatialStripTube I (M := Target) δ planes)
    (R : Z × Fibre → Ambient) (hR : ContDiff ℝ ∞ R) (χ : Point → Z)
    (hRead : ∀ z ∈ Floer.closedStrip, ∀ x ∈ ball (0 : Fibre) S.radius,
      R (χ z, x) = ι (S.tube (z, x)))
    (shift : ℝ) {z : Point} (hz : z ∈ Floer.closedStrip) {x : Fibre}
    (hx : x ∈ ball (0 : Fibre) S.radius) :
    fderiv ℝ (fun y : Fibre ↦ cobordismFixedBoundary_smoothLeftInverse
        (vertical (S.ambientShift ι shift) z y)) x =
      fderiv ℝ (fun y : Fibre ↦ cobordismFixedBoundary_smoothLeftInverse
        (fiberDerivative R (χ (z + (shift, 0)), y))) x := by
  have he : (fun y : Fibre ↦ cobordismFixedBoundary_smoothLeftInverse
      (vertical (S.ambientShift ι shift) z y)) =ᶠ[𝓝 x]
      fun y ↦ cobordismFixedBoundary_smoothLeftInverse
        (fiberDerivative R (χ (z + (shift, 0)), y)) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    rw [retained_uniform_shifted_vertical_eq S R hR χ hRead shift hz hy]
  exact he.fderiv_eq

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

local instance retainedUniformFeatureJetProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ Target}
  {j₁ : SmoothEmbedding I₁ I ∞ N₁ Target}
  {form : SmoothTwoForm I Target} {K₀ : ContinuationData form}
  {input₀ output₀ : C(ChordInterval, Target)}
  {v : ContinuationStrip K₀ (fun _ ↦ range j₀) (fun _ ↦ range j₁) input₀ output₀}
  {δ Rcut : ℝ} (C : FixedSphereProductReadout j₀ j₁ v δ Rcut)
  {K : ContinuationData form}
  {lower upper : ChordInterval → Set Target}
  {lowerBrane upperBrane : ChordInterval → BraneData I Target}
  {input output : C(ChordInterval, Target)}

/-- One radius and one constant precede every preglue member and every
source shift. The bounds concern the literal actual Gram changes of the
supplied tubes and both actual reader derivatives at the displayed
noncentral/central states. No second choice of component chart is made. -/
theorem exists_retainedCompact_readout_uniform_bounds
    (A : FixedCoefficients incl F) :
    ∃ r > (0 : ℝ), r < C.tube.radius ∧ ∃ B > (0 : ℝ),
      ∀ (centre : C(Square, Target))
        (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
        (shift : ℝ) (ξ : Point → Fibre) (z : Point),
        z ∈ Floer.openStrip → ContDiffAt ℝ ∞ ξ z →
        ‖ξ z‖ ≤ r → ‖fderiv ℝ ξ z‖ ≤ 1 →
        let M := retainedCompactGramChange W.tube C.tube 0 shift (fun _ ↦ 0) ξ
        let N := retainedCompactGramChange C.tube W.tube shift 0 ξ (fun _ ↦ 0)
        ContDiffAt ℝ ∞ M z ∧ ContDiffAt ℝ ∞ N z ∧
          ‖M z‖ + ‖fderiv ℝ M z‖ ≤ B ∧
          ‖N z‖ + ‖fderiv ℝ N z‖ ≤ B ∧
          ‖fderiv ℝ (fun x : Fibre ↦ cobordismFixedBoundary_smoothLeftInverse
            (vertical (W.tube.ambientShift ι 0) z x)) 0‖ ≤ B ∧
          ‖fderiv ℝ (fun x : Fibre ↦ cobordismFixedBoundary_smoothLeftInverse
            (vertical (C.tube.ambientShift ι shift) z x)) (ξ z)‖ ≤ B := by
  let r := C.tube.radius / 2
  have hr : 0 < r := half_pos C.tube.radius_pos
  have hrC : r < C.tube.radius := half_lt_self C.tube.radius_pos
  let L := Prod.fst '' closure (range C.background)
  have hL : IsCompact L :=
    C.background.isBounded_range.isCompact_closure.image continuous_fst
  let Kpre : Set (F × Fibre) := A.featureSet ×ˢ {0}
  let Kcomp : Set (Feature × Fibre) := L ×ˢ closedBall 0 r
  have hKpre : IsCompact Kpre := A.featureSet_compact.prod isCompact_singleton
  have hKcomp : IsCompact Kcomp := hL.prod (isCompact_closedBall _ _)
  let Upre : Set (F × Fibre) := {p | Injective (fiberDerivative A.readout p)}
  let Ucomp : Set (Feature × Fibre) := {p | Injective (fiberDerivative C.readout p)}
  have hVpre := RegionalReadoutJets.contDiff_readout_fiberDerivative A.readout_smooth
  have hVcomp := RegionalReadoutJets.contDiff_readout_fiberDerivative C.readout_smooth
  have hUpre : IsOpen Upre :=
    (ContinuousLinearMap.isOpen_injective (𝕜 := ℝ) (E := Fibre) (F := Ambient)).preimage
      hVpre.continuous
  have hUcomp : IsOpen Ucomp :=
    (ContinuousLinearMap.isOpen_injective (𝕜 := ℝ) (E := Fibre) (F := Ambient)).preimage
      hVcomp.continuous
  have hKpreU : Kpre ⊆ Upre := by
    rintro ⟨f, x⟩ ⟨hf, hx⟩
    have hx0 : x = 0 := mem_singleton_iff.mp hx
    subst x
    exact A.readout_injective f hf
  have hKcompU : Kcomp ⊆ Ucomp := by
    rintro ⟨f, x⟩ ⟨⟨b, hb, rfl⟩, hx⟩
    have hDomain := C.coefficientDomain
      (show (b, x) ∈ C.backgroundDomain ×ˢ ball (0 : Fibre) C.tube.radius from
        ⟨C.background_mem hb, closedBall_subset_ball hrC hx⟩)
    exact hDomain.1
  let Rpre (p : F × Fibre) :=
    cobordismFixedBoundary_smoothLeftInverse (fiberDerivative A.readout p)
  let Rcomp (p : Feature × Fibre) :=
    cobordismFixedBoundary_smoothLeftInverse (fiberDerivative C.readout p)
  have hRpre : ContDiffOn ℝ ∞ Rpre Upre :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp
      hVpre.contDiffOn (fun _ hp ↦ hp)
  have hRcomp : ContDiffOn ℝ ∞ Rcomp Ucomp :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp
      hVcomp.contDiffOn (fun _ hp ↦ hp)
  let Ω := Upre ×ˢ Ucomp
  let ΦM (p : (F × Fibre) × (Feature × Fibre)) : Fibre →L[ℝ] Fibre :=
    (Rpre p.1).comp (fiberDerivative C.readout p.2)
  let ΦN (p : (F × Fibre) × (Feature × Fibre)) : Fibre →L[ℝ] Fibre :=
    (Rcomp p.2).comp (fiberDerivative A.readout p.1)
  have hΦM : ContDiffOn ℝ ∞ ΦM Ω :=
    (hRpre.comp contDiff_fst.contDiffOn (fun _ hp ↦ hp.1)).clm_comp
      ((hVcomp.comp contDiff_snd).contDiffOn)
  have hΦN : ContDiffOn ℝ ∞ ΦN Ω :=
    (hRcomp.comp contDiff_snd.contDiffOn (fun _ hp ↦ hp.2)).clm_comp
      ((hVpre.comp contDiff_fst).contDiffOn)
  have hKU : Kpre ×ˢ Kcomp ⊆ Ω := fun _ hp ↦ ⟨hKpreU hp.1, hKcompU hp.2⟩
  let Dbound := max (max A.jetBound (0 : ℝ)) (max ‖C.background‖ 1)
  obtain ⟨BM, hBM, hMbound⟩ := retained_uniform_compact_map_firstJet ΦM
    (hKpre.prod hKcomp) (hUpre.prod hUcomp) hKU hΦM Dbound
  obtain ⟨BN, hBN, hNbound⟩ := retained_uniform_compact_map_firstJet ΦN
    (hKpre.prod hKcomp) (hUpre.prod hUcomp) hKU hΦN Dbound
  obtain ⟨BP, hBP, hPbound⟩ := retained_uniform_reader_fibre_deriv A.readout
    A.readout_smooth hKpre hKpreU
  obtain ⟨BC, hBC, hCbound⟩ := retained_uniform_reader_fibre_deriv C.readout
    C.readout_smooth hKcomp hKcompU
  let B := max (2 * BM) (max (2 * BN) (max BP BC)) + 1
  have hB : 0 < B := by
    have hnonneg : 0 ≤ max (2 * BM) (max (2 * BN) (max BP BC)) :=
      (mul_nonneg (by norm_num) hBM).trans (le_max_left _ _)
    dsimp only [B]
    linarith
  have hMB : 2 * BM ≤ B :=
    (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hNB : 2 * BN ≤ B :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_add_of_nonneg_right zero_le_one)
  have hPB : BP ≤ B :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_add_of_nonneg_right zero_le_one)
  have hCB : BC ≤ B :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_add_of_nonneg_right zero_le_one)
  refine ⟨r, hr, hrC, B, hB, fun centre W shift ξ z hz hξ hsmall hDξ ↦ ?_⟩
  have hzC : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
  have hShift (w : Point) (hw : w ∈ Floer.closedStrip) :
      w + (shift, 0) ∈ Floer.closedStrip := by
    change (w + (shift, 0)).2 ∈ Icc (0 : ℝ) 1
    change w.2 ∈ Icc (0 : ℝ) 1 at hw
    simpa only [Prod.snd_add, add_zero] using hw
  have hzShift : z + (shift, 0) ∈ Floer.openStrip := by
    change (z + (shift, 0)).2 ∈ Ioo (0 : ℝ) 1
    change z.2 ∈ Ioo (0 : ℝ) 1 at hz
    simpa only [Prod.snd_add, add_zero] using hz
  have hCshift : ContDiffOn ℝ ∞ (fun w ↦ C.feature (w + (shift, 0))) Floer.closedStrip :=
    C.feature_smooth.comp (contDiff_id.add contDiff_const).contDiffOn hShift
  have hPreAt := W.features_smooth.contDiffAt (stripClosed_mem_nhds hz)
  have hCompAt := hCshift.contDiffAt (stripClosed_mem_nhds hz)
  let q (w : Point) : (F × Fibre) × (Feature × Fibre) :=
    ((stripMap W.features w, 0), (C.feature (w + (shift, 0)), ξ w))
  have hq : ContDiffAt ℝ ∞ q z :=
    (hPreAt.prodMk contDiffAt_const).prodMk (hCompAt.prodMk hξ)
  have hqK : q z ∈ Kpre ×ˢ Kcomp := by
    refine ⟨⟨W.features_mem (stripParameter z.1, chordParameter z.2), mem_singleton 0⟩,
      ⟨?_, ?_⟩⟩
    · refine ⟨C.background (z + (shift, 0)), subset_closure (mem_range_self _), ?_⟩
      rw [C.background_jet _ (hShift z hzC)]
    · simpa only [mem_closedBall, dist_zero_right] using hsmall
  have hPreD : ‖fderiv ℝ (stripMap W.features) z‖ ≤ A.jetBound := by
    rw [← fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)]
    exact W.features_deriv_le hzC
  have hCompD : ‖fderiv ℝ (fun w ↦ C.feature (w + (shift, 0))) z‖ ≤ ‖C.background‖ := by
    rw [fderiv_comp_add_right, ← fderivWithin_of_mem_nhds (stripClosed_mem_nhds hzShift)]
    have hb := BoundedContinuousFunction.norm_coe_le_norm C.background (z + (shift, 0))
    rw [C.background_jet _ (hShift z hzC), Prod.norm_def] at hb
    exact (le_max_right _ _).trans hb
  have hqD : ‖fderiv ℝ q z‖ ≤ Dbound := by
    have hd := ((hPreAt.differentiableAt (by simp)).hasFDerivAt.prodMk
      (hasFDerivAt_const (0 : Fibre) z)).prodMk
      ((hCompAt.differentiableAt (by simp)).hasFDerivAt.prodMk
        (hξ.differentiableAt (by simp)).hasFDerivAt)
    rw [hd.fderiv, ContinuousLinearMap.opNorm_prod,
      ContinuousLinearMap.opNorm_prod, ContinuousLinearMap.opNorm_prod, norm_zero]
    exact max_le_max (max_le_max hPreD le_rfl) (max_le_max hCompD hDξ)
  obtain ⟨hMfinite, hMV, hMD⟩ := hMbound q z hq hqK hqD
  obtain ⟨hNfinite, hNV, hND⟩ := hNbound q z hq hqK hqD
  have hWRead : ∀ w ∈ Floer.closedStrip, ∀ x ∈ ball (0 : Fibre) W.tube.radius,
      A.readout (stripMap W.features w, x) = ι (W.tube.tube (w, x)) := by
    intro w hw x hx
    rw [← retained_uniform_inclusion_eq]
    exact W.readout_tube w hw x (by rwa [← W.tube_radius])
  have hCRead : ∀ w ∈ Floer.closedStrip, ∀ x ∈ ball (0 : Fibre) C.tube.radius,
      C.readout (C.feature w, x) = ι (C.tube.tube (w, x)) := by
    intro w hw x hx
    rw [← retained_uniform_inclusion_eq]
    exact C.readout_eq w hw x hx
  have hx : ξ z ∈ ball (0 : Fibre) C.tube.radius :=
    mem_ball_zero_iff.mpr (hsmall.trans_lt hrC)
  have hξBall : ∀ᶠ w in 𝓝 z, ξ w ∈ ball (0 : Fibre) C.tube.radius :=
    hξ.continuousAt.eventually (isOpen_ball.mem_nhds hx)
  let M := retainedCompactGramChange W.tube C.tube 0 shift (fun _ ↦ 0) ξ
  let N := retainedCompactGramChange C.tube W.tube shift 0 ξ (fun _ ↦ 0)
  have hBoth : ∀ᶠ w in 𝓝 z, M w = ΦM (q w) ∧ N w = ΦN (q w) := by
    filter_upwards [stripClosed_mem_nhds hz, hξBall] with w hw hξw
    have hVP : vertical (W.tube.ambientShift ι 0) w (0 : Fibre) =
        fiberDerivative A.readout (stripMap W.features w, 0) := by
      simpa using retained_uniform_shifted_vertical_eq W.tube A.readout A.readout_smooth
        (stripMap W.features) hWRead 0 hw (mem_ball_self W.tube.radius_pos)
    have hVC := retained_uniform_shifted_vertical_eq C.tube C.readout C.readout_smooth
      C.feature hCRead shift hw hξw
    constructor
    · change (cobordismFixedBoundary_smoothLeftInverse
        (vertical (W.tube.ambientShift ι 0) w 0)).comp
          (vertical (C.tube.ambientShift ι shift) w (ξ w)) = _
      rw [hVP, hVC]
      rfl
    · change (cobordismFixedBoundary_smoothLeftInverse
        (vertical (C.tube.ambientShift ι shift) w (ξ w))).comp
          (vertical (W.tube.ambientShift ι 0) w 0) = _
      rw [hVP, hVC]
      rfl
  have hMEq : M =ᶠ[𝓝 z] ΦM ∘ q := hBoth.mono fun _ h ↦ h.1
  have hNEq : N =ᶠ[𝓝 z] ΦN ∘ q := hBoth.mono fun _ h ↦ h.2
  have hM : ContDiffAt ℝ ∞ M z := hMfinite.congr_of_eventuallyEq hMEq
  have hN : ContDiffAt ℝ ∞ N z := hNfinite.congr_of_eventuallyEq hNEq
  refine ⟨hM, hN, ?_, ?_, ?_, ?_⟩
  · rw [hMEq.self_of_nhds, hMEq.fderiv_eq]
    exact (add_le_add hMV hMD).trans (by nlinarith only [hMB])
  · rw [hNEq.self_of_nhds, hNEq.fderiv_eq]
    exact (add_le_add hNV hND).trans (by nlinarith only [hNB])
  · have he := retained_uniform_shifted_reader_deriv_eq W.tube A.readout A.readout_smooth
      (stripMap W.features) hWRead 0 hzC (mem_ball_self W.tube.radius_pos)
    rw [he]
    simpa using (hPbound (stripMap W.features z, 0) hqK.1).trans hPB
  · rw [retained_uniform_shifted_reader_deriv_eq C.tube C.readout C.readout_smooth
      C.feature hCRead shift hzC hx]
    exact (hCbound (q z).2 hqK.2).trans hCB

end JainFirst.Pairwise.NativeRelativeContinuationSection
