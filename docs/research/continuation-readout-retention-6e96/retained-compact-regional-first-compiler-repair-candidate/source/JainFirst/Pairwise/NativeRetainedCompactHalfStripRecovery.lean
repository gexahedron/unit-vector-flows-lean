module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactGeometryAttachment
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeTubeRecovery
public import JainFirst.Analysis.RegionalFiberDifferenceFirstJet
public import JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryHalfStrip
public import JainFirst.Unconditional.ContinuationBreakingFrames.Assembly
import all JainFirst.Pairwise.CobordismFixedBoundarySpatialBackground
import all JainFirst.Floer.StripDomain
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Whole-half-strip recovery in the same retained compact endpoint tube

The compact physical tube retained in the original geometry supplies its
native displacement inverse.  Its original feature derivative bound and
the finite regional difference estimate give one recovery bound before
every translation and neck.  The arbitrary-Hamiltonian ambient estimates
then recover both actual preglues throughout the complete endpoint
half-strips, at the literal source shifts +R and -R.

The supplied readout C and geometry g are unchanged.  In particular the
proof never chooses another retained packet, tube, frame, weight or
radius, and never identifies independent witnesses.  The equality
hPhysical is the exact map equality already retained by the endpoint
caller.  The Hamiltonian is unrestricted.

This source candidate establishes local physical readback and a full
interior first-jet estimate.  Off-centre coefficient covariance, the two
reader-residual corrections, trace-plane transport and the completed
current-neck parametrix remain separate attachments.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationPreglueResidual
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 180000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "R²" => (EuclideanSpace ℝ (Fin 2))

variable {D : Type} [Fintype D]
local notation "Target" => (D → UnitSphere)
local notation "Fibre" => (D → R²)
local notation "Ambient" => (D → Vec3)
local notation "Features" => (CobordismFixedBoundaryFeatures (D → R²) (D → Vec3))
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {j₀ : SmoothEmbedding I₀ (sphereProductModel D) ∞ N₀ (D → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere)}
  {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K₀ : ContinuationData form}
  {input₀ output₀ : C(ChordInterval, D → UnitSphere)}
  {v : ContinuationStrip K₀ (fun _ ↦ range j₀) (fun _ ↦ range j₁) input₀ output₀}
  {δ Rcut : ℝ} {C : FixedSphereProductReadout j₀ j₁ v δ Rcut}

/-- Evaluate one native recovery in the original retained physical features,
at the actual translated endpoint source and ambient displacement. -/
def retainedCompactRecoveryCoordinates
    (g : FixedSphereProductReadoutGeometry C)
    (Q : Features × Ambient → Fibre)
    (shift : ℝ) (e : Point → Ambient) (z : Point) : Fibre :=
  Q (cobordismFixedBoundary_physicalFeatures incl v.map g.ambientFrame.matrix
    (z + (shift, 0)), e z)

/-- The same retained compact tube gives one recovery map and one regional
bound before every translation and perturbation.  Physical readback uses
the entire original C.tube.radius; no new tube or radius is substituted. -/
theorem exists_retainedCompact_regionalRecovery
    (g : FixedSphereProductReadoutGeometry C) :
    ∃ ρ > (0 : ℝ), ∃ Q : Features × Ambient → Fibre, ∃ B > (0 : ℝ),
      ∀ (shift : ℝ) (e : Point → Ambient) (z : Point),
        z ∈ Floer.openStrip → ContDiffAt ℝ ∞ e z → ‖e z‖ ≤ ρ / 2 →
        let ξ := retainedCompactRecoveryCoordinates g Q shift e
        ContDiffAt ℝ ∞ ξ z ∧
          (‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ B * (‖e z‖ + ‖fderiv ℝ e z‖)) ∧
          ∀ y : Target, e z = incl y - incl (stripMap v.map (z + (shift, 0))) →
            ξ z ∈ ball (0 : Fibre) C.tube.radius ∧
              C.tube.tube (z + (shift, 0), ξ z) = y := by
  obtain ⟨U, Q, ρ, hU, hKU, hρ, hQ, hZero, hRecover⟩ :=
    g.physicalCompactTube.exists_nativeDisplacementRecovery C.tube.radius_pos
  let κ := cobordismFixedBoundaryFeature incl v.map g.ambientFrame.matrix
  let χ := cobordismFixedBoundary_physicalFeatures incl v.map g.ambientFrame.matrix
  have hK : IsCompact (range κ) := isCompact_range κ.continuous
  obtain ⟨A, hA, hFeatureBound⟩ := g.physicalFeature_firstJetBound
  obtain ⟨B, hB, hBound⟩ := exists_regional_fiberDifference_firstJet_bound
    Q U hU hρ hQ (range κ) hK hKU (r := ρ / 2) (A := A)
    (half_pos hρ).le (half_lt_self hρ) hA
  refine ⟨ρ, hρ, Q, B, hB, fun shift e z hz he hsmall ↦ ?_⟩
  let a : Point → Features := fun q ↦ χ (q + (shift, 0))
  have hShift (q : Point) (hq : q ∈ Floer.closedStrip) :
      q + (shift, 0) ∈ Floer.closedStrip := by
    change q.2 ∈ Icc (0 : ℝ) 1 at hq
    change (q + (shift, 0)).2 ∈ Icc (0 : ℝ) 1
    simpa only [Prod.snd_add, add_zero] using hq
  have hzShift : z + (shift, 0) ∈ Floer.openStrip := by
    change z.2 ∈ Ioo (0 : ℝ) 1 at hz
    change (z + (shift, 0)).2 ∈ Ioo (0 : ℝ) 1
    simpa only [Prod.snd_add, add_zero] using hz
  have haOn : ContDiffOn ℝ ∞ a Floer.closedStrip :=
    (contDiffOn_cobordismFixedBoundary_physicalFeatures incl v.map
      g.ambientFrame v.smooth).comp
        (contDiff_id.add contDiff_const).contDiffOn hShift
  have ha : ContDiffAt ℝ ∞ a z := haOn.contDiffAt (stripClosed_mem_nhds hz)
  have haK : a z ∈ range κ :=
    mem_range_self (stripParameter (z + (shift, 0)).1,
      chordParameter (z + (shift, 0)).2)
  have hDa : ‖fderiv ℝ a z‖ ≤ A := by
    have hD : fderiv ℝ a z = fderiv ℝ χ (z + (shift, 0)) :=
      fderiv_comp_add_right (shift, 0)
    rw [hD, ← fderivWithin_of_mem_nhds (stripClosed_mem_nhds hzShift)]
    exact hFeatureBound (z + (shift, 0)) (Ioo_subset_Icc_self hzShift)
  have hp : (a z, e z) ∈ U ×ˢ ball (0 : Ambient) ρ :=
    ⟨hKU haK, mem_ball_zero_iff.mpr (hsmall.trans_lt (half_lt_self hρ))⟩
  have hξ : ContDiffAt ℝ ∞ (retainedCompactRecoveryCoordinates g Q shift e) z :=
    (hQ.contDiffAt ((hU.prod isOpen_ball).mem_nhds hp)).comp z (ha.prodMk he)
  have hJet := hBound a e z (ha.differentiableAt (by simp))
    (he.differentiableAt (by simp)) haK hsmall hDa
  have hEq : (fun q : Point ↦ Q (a q, e q) - Q (a q, 0)) =
      retainedCompactRecoveryCoordinates g Q shift e := by
    funext q
    have h0 : Q (a q, 0) = 0 := by
      dsimp only [a, χ, cobordismFixedBoundary_physicalFeatures]
      exact hZero _
    rw [h0, sub_zero]
    rfl
  change ‖(fun q : Point ↦ Q (a q, e q) - Q (a q, 0)) z‖ +
    ‖fderiv ℝ (fun q : Point ↦ Q (a q, e q) - Q (a q, 0)) z‖ ≤ _ at hJet
  rw [hEq] at hJet
  refine ⟨hξ, hJet, fun y hPhysical ↦ ?_⟩
  let q : Square :=
    (stripParameter (z + (shift, 0)).1, chordParameter (z + (shift, 0)).2)
  have hy : incl y - incl (v.map q) ∈ ball (0 : Ambient) ρ := by
    apply mem_ball_zero_iff.mpr
    change ‖incl y - incl (stripMap v.map (z + (shift, 0)))‖ < ρ
    rw [← hPhysical]
    exact hsmall.trans_lt (half_lt_self hρ)
  have hRec := hRecover q y hy
  change Q (κ q, e z) ∈ ball (0 : Fibre) C.tube.radius ∧
    C.tube.tube (z + (shift, 0), Q (κ q, e z)) = y
  rw [hPhysical]
  refine ⟨ball_subset_ball (min_le_right _ _) hRec.1, ?_⟩
  have hPull := C.tube.compactTube_pullback (z + (shift, 0))
    (Q (κ q, incl y - incl (v.map q)))
  rw [g.tube_compact_eq] at hPull
  exact hPull.symm.trans hRec.2

private theorem retained_ambientDifference_contDiffAt
    (m n : C(Square, Target))
    (hm : ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel D) ∞
      (stripMap m) Floer.closedStrip)
    (hn : ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel D) ∞
      (stripMap n) Floer.closedStrip)
    (shift : ℝ) {z : Point} (hz : z ∈ Floer.openStrip) :
    ContDiffAt ℝ ∞
      (fun q : Point ↦ incl (stripMap m q) - incl (stripMap n (q + (shift, 0)))) z := by
  have hmA : ContDiffOn ℝ ∞ (incl ∘ stripMap m) Floer.closedStrip :=
    ((cobordismFixedBoundary_sphereProductInclusion D).contMDiff.comp_contMDiffOn hm).contDiffOn
  have hnA : ContDiffOn ℝ ∞ (incl ∘ stripMap n) Floer.closedStrip :=
    ((cobordismFixedBoundary_sphereProductInclusion D).contMDiff.comp_contMDiffOn hn).contDiffOn
  have hShift (q : Point) (hq : q ∈ Floer.closedStrip) :
      q + (shift, 0) ∈ Floer.closedStrip := by
    change q.2 ∈ Icc (0 : ℝ) 1 at hq
    change (q + (shift, 0)).2 ∈ Icc (0 : ℝ) 1
    simpa only [Prod.snd_add, add_zero] using hq
  exact (hmA.sub (hnA.comp (contDiff_id.add contDiff_const).contDiffOn hShift)).contDiffAt
    (stripClosed_mem_nhds hz)

section Breakings

variable {A : StripData form} {L₀ L₁ : Set (D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {middle outer : HamiltonianChord A L₀ L₁}
  {coordinates : ChordFlowCoordinates A L₀ L₁ middle.val V}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}

/-- Recover the actual negative preglue in the original retained endpoint
tube on the whole half-strip s ≤ -R/4.  The rate exceeds the unchanged
weight; the recovery and bound precede R.  No Hamiltonian is set to zero. -/
theorem exists_negative_retainedCompact_halfStripRecovery
    {input : C(ChordInterval, Target)}
    {w : ContinuationStrip K lower upper input middle.val} {u : Strip A middle outer}
    (T : NegativeCompactFrames lowerBrane upperBrane δ coordinates w u)
    (g : FixedSphereProductReadoutGeometry C) (hPhysical : v.map = u.map)
    (hRate : EndpointRateSupplier A L₀ L₁ δ)
    (hcol : NegativeExactCollar K lower upper A L₀ L₁) :
    ∃ Q : Features × Ambient → Fibre, ∃ rate > (0 : ℝ), δ < rate ∧ ∃ B > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ hR : T.start ≤ R, ∀ z ∈ Floer.openStrip, z.1 ≤ -(R / 4) →
        let ξ := retainedCompactRecoveryCoordinates g Q R
          (negativeOrdinaryAmbientDifference coordinates w u incl R)
        ξ z ∈ ball (0 : Fibre) C.tube.radius ∧
          C.tube.tube (z + (R, 0), ξ z) = stripMap ((T.frames R hR).tube.map 0) z ∧
          ((fun q ↦ C.tube.tube (q + (R, 0), ξ q)) =ᶠ[𝓝 z]
            stripMap ((T.frames R hR).tube.map 0)) ∧
          ContDiffAt ℝ ∞ ξ z ∧
          ‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ B * Real.exp (-(rate * (R / 4))) := by
  obtain ⟨ρ, hρ, Q, Brecovery, hBrecovery, hRecovery⟩ :=
    exists_retainedCompact_regionalRecovery g
  obtain ⟨rate, hrate, hgap, Bambient, hBambient, hAmbient⟩ :=
    exists_negative_ordinaryAmbientDifference_halfStrip coordinates w u incl
      T.preglue_at hRate hcol
  have hquarter : Tendsto (fun R : ℝ ↦ R / 4) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4)
  have hexp : Tendsto (fun R : ℝ ↦ Bambient * Real.exp (-(rate * (R / 4))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hquarter.const_mul_atTop hrate)).const_mul Bambient
  refine ⟨Q, rate, hrate, hgap, Brecovery * Bambient, mul_pos hBrecovery hBambient, ?_⟩
  filter_upwards [hAmbient, hexp.eventually (Iio_mem_nhds (half_pos hρ))]
    with R hAmbientR hsmall
  intro hR z hz hSide
  let e := negativeOrdinaryAmbientDifference coordinates w u incl R
  have he : ContDiffAt ℝ ∞ e z :=
    retained_ambientDifference_contDiffAt
      (negativeBreakingPreglue coordinates w u R) u.map
      (T.preglue_at.at_length R hR).smooth u.smooth R hz
  have hSize := hAmbientR.2 z hz hSide
  have heSmall : ‖e z‖ ≤ ρ / 2 :=
    ((le_add_of_nonneg_right (norm_nonneg _)).trans hSize).trans hsmall.le
  obtain ⟨hSmooth, hJet, hRead⟩ := hRecovery R e z hz he heSmall
  have hDifference : e z =
      incl (stripMap ((T.frames R hR).tube.map 0) z) -
        incl (stripMap v.map (z + (R, 0))) := by
    rw [(T.frames R hR).centre_map, hPhysical]
    rfl
  obtain ⟨hBall, hPoint⟩ := hRead _ hDifference
  have hStrict : ‖e z‖ < ρ / 2 :=
    ((le_add_of_nonneg_right (norm_nonneg _)).trans hSize).trans_lt hsmall
  have hNearSmall : ∀ᶠ q in 𝓝 z, ‖e q‖ < ρ / 2 :=
    he.continuousAt.norm.eventually (Iio_mem_nhds hStrict)
  have hGerm : (fun q ↦ C.tube.tube (q + (R, 0),
      retainedCompactRecoveryCoordinates g Q R e q)) =ᶠ[𝓝 z]
      stripMap ((T.frames R hR).tube.map 0) := by
    filter_upwards [hNearSmall, (isOpen_Ioo.preimage continuous_snd).mem_nhds hz]
      with q hqSmall hqOpen
    have heq : ContDiffAt ℝ ∞ e q :=
      retained_ambientDifference_contDiffAt
        (negativeBreakingPreglue coordinates w u R) u.map
        (T.preglue_at.at_length R hR).smooth u.smooth R hqOpen
    obtain ⟨_, _, hReadq⟩ := hRecovery R e q hqOpen heq hqSmall.le
    have hDifferenceq : e q =
        incl (stripMap ((T.frames R hR).tube.map 0) q) -
          incl (stripMap v.map (q + (R, 0))) := by
      rw [(T.frames R hR).centre_map, hPhysical]
      rfl
    exact (hReadq _ hDifferenceq).2
  refine ⟨hBall, hPoint, hGerm, hSmooth, ?_⟩
  exact hJet.trans ((mul_le_mul_of_nonneg_left hSize hBrecovery.le).trans_eq (by ring))

/-- The corresponding positive recovery uses exactly the original -R
source shift and the whole half-strip s ≥ R/4, with the same supplied
readout, physical endpoint, weight, radius and retained breaking family. -/
theorem exists_positive_retainedCompact_halfStripRecovery
    {output : C(ChordInterval, Target)}
    {w : ContinuationStrip K lower upper middle.val output} {u : Strip A outer middle}
    (T : PositiveCompactFrames lowerBrane upperBrane δ coordinates w u)
    (g : FixedSphereProductReadoutGeometry C) (hPhysical : v.map = u.map)
    (hRate : EndpointRateSupplier A L₀ L₁ δ)
    (hcol : PositiveExactCollar K lower upper A L₀ L₁) :
    ∃ Q : Features × Ambient → Fibre, ∃ rate > (0 : ℝ), δ < rate ∧ ∃ B > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ hR : T.start ≤ R, ∀ z ∈ Floer.openStrip, R / 4 ≤ z.1 →
        let ξ := retainedCompactRecoveryCoordinates g Q (-R)
          (positiveOrdinaryAmbientDifference coordinates w u incl R)
        ξ z ∈ ball (0 : Fibre) C.tube.radius ∧
          C.tube.tube (z - (R, 0), ξ z) = stripMap ((T.frames R hR).tube.map 0) z ∧
          ((fun q ↦ C.tube.tube (q - (R, 0), ξ q)) =ᶠ[𝓝 z]
            stripMap ((T.frames R hR).tube.map 0)) ∧
          ContDiffAt ℝ ∞ ξ z ∧
          ‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ B * Real.exp (-(rate * (R / 4))) := by
  obtain ⟨ρ, hρ, Q, Brecovery, hBrecovery, hRecovery⟩ :=
    exists_retainedCompact_regionalRecovery g
  obtain ⟨rate, hrate, hgap, Bambient, hBambient, hAmbient⟩ :=
    exists_positive_ordinaryAmbientDifference_halfStrip coordinates w u incl
      T.preglue_at hRate hcol
  have hquarter : Tendsto (fun R : ℝ ↦ R / 4) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4)
  have hexp : Tendsto (fun R : ℝ ↦ Bambient * Real.exp (-(rate * (R / 4))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hquarter.const_mul_atTop hrate)).const_mul Bambient
  refine ⟨Q, rate, hrate, hgap, Brecovery * Bambient, mul_pos hBrecovery hBambient, ?_⟩
  filter_upwards [hAmbient, hexp.eventually (Iio_mem_nhds (half_pos hρ))]
    with R hAmbientR hsmall
  intro hR z hz hSide
  let e := positiveOrdinaryAmbientDifference coordinates w u incl R
  have he : ContDiffAt ℝ ∞ e z := by
    change ContDiffAt ℝ ∞ (fun q : Point ↦
      incl (stripMap (positiveBreakingPreglue coordinates w u R) q) -
        incl (stripMap u.map (q - (R, 0)))) z
    simpa only [sub_eq_add_neg, Prod.neg_mk, neg_zero] using
      retained_ambientDifference_contDiffAt
        (positiveBreakingPreglue coordinates w u R) u.map
        (T.preglue_at.at_length R hR).smooth u.smooth (-R) hz
  have hSize := hAmbientR.2 z hz hSide
  have heSmall : ‖e z‖ ≤ ρ / 2 :=
    ((le_add_of_nonneg_right (norm_nonneg _)).trans hSize).trans hsmall.le
  obtain ⟨hSmooth, hJet, hRead⟩ := hRecovery (-R) e z hz he heSmall
  have hDifference : e z =
      incl (stripMap ((T.frames R hR).tube.map 0) z) -
        incl (stripMap v.map (z + (-R, 0))) := by
    rw [(T.frames R hR).centre_map, hPhysical]
    simp only [e, positiveOrdinaryAmbientDifference, sub_eq_add_neg, Prod.neg_mk, neg_zero]
  obtain ⟨hBall, hPoint⟩ := hRead _ hDifference
  have hStrict : ‖e z‖ < ρ / 2 :=
    ((le_add_of_nonneg_right (norm_nonneg _)).trans hSize).trans_lt hsmall
  have hNearSmall : ∀ᶠ q in 𝓝 z, ‖e q‖ < ρ / 2 :=
    he.continuousAt.norm.eventually (Iio_mem_nhds hStrict)
  have hGerm : (fun q ↦ C.tube.tube (q - (R, 0),
      retainedCompactRecoveryCoordinates g Q (-R) e q)) =ᶠ[𝓝 z]
      stripMap ((T.frames R hR).tube.map 0) := by
    filter_upwards [hNearSmall, (isOpen_Ioo.preimage continuous_snd).mem_nhds hz]
      with q hqSmall hqOpen
    have heq : ContDiffAt ℝ ∞ e q := by
      change ContDiffAt ℝ ∞ (fun r : Point ↦
        incl (stripMap (positiveBreakingPreglue coordinates w u R) r) -
          incl (stripMap u.map (r - (R, 0)))) q
      simpa only [sub_eq_add_neg, Prod.neg_mk, neg_zero] using
        retained_ambientDifference_contDiffAt
          (positiveBreakingPreglue coordinates w u R) u.map
          (T.preglue_at.at_length R hR).smooth u.smooth (-R) hqOpen
    obtain ⟨_, _, hReadq⟩ := hRecovery (-R) e q hqOpen heq hqSmall.le
    have hDifferenceq : e q =
        incl (stripMap ((T.frames R hR).tube.map 0) q) -
          incl (stripMap v.map (q + (-R, 0))) := by
      rw [(T.frames R hR).centre_map, hPhysical]
      simp only [e, positiveOrdinaryAmbientDifference, sub_eq_add_neg, Prod.neg_mk, neg_zero]
    simpa only [sub_eq_add_neg, Prod.neg_mk, neg_zero] using (hReadq _ hDifferenceq).2
  refine ⟨hBall, ?_, hGerm, hSmooth, ?_⟩
  · simpa only [sub_eq_add_neg, Prod.neg_mk, neg_zero] using hPoint
  · exact hJet.trans ((mul_le_mul_of_nonneg_left hSize hBrecovery.le).trans_eq (by ring))

end Breakings
end JainFirst.Pairwise.NativeRelativeContinuationSection
