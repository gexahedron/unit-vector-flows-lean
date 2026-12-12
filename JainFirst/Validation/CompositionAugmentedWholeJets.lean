module

public import JainFirst.Validation.CompositionAugmentedCoefficients
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Join the original whole physical jet and the actual fixed-anchor rotation
jet on the same P. The bounded source-clock channels already used in
the exact full-H coefficient also determine the literal two-way shear.
In particular, no smooth extension in an unbounded neck variable is used.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Validation.CompositionAugmentedWholeJets

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.NativeInterface.V2 JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeSelectedContinuationSection
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Pairwise.NativeRelativeContinuationMoving.Readout
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.StageGluing.Frames.Transport (uniqueDiffOn_closedStrip' rawPt)
open JainFirst.Validation.CompositionBoundedHamiltonian
open JainFirst.Validation.CompositionFixedZeroth
open JainFirst.Validation.CompositionAugmentedCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 4500000

local notation "Pt" => (ℝ × ℝ)
local notation "Sq" => (ChordInterval × ChordInterval)
local notation "Clock" => ((ℝ × ℝ) × (ℝ × ℝ))
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "R2" => EuclideanSpace ℝ (Fin 2)

private theorem norm_fderivWithin_pair_le {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Pt → X} {g : Pt → Y} {z : Pt} (hz : z ∈ JainFirst.Floer.closedStrip)
    (hf : DifferentiableWithinAt ℝ f JainFirst.Floer.closedStrip z)
    (hg : DifferentiableWithinAt ℝ g JainFirst.Floer.closedStrip z) {B : ℝ}
    (hfn : ‖fderivWithin ℝ f JainFirst.Floer.closedStrip z‖ ≤ B) (hgn : ‖fderivWithin ℝ g JainFirst.Floer.closedStrip z‖ ≤ B) :
    ‖fderivWithin ℝ (fun w ↦ (f w, g w)) JainFirst.Floer.closedStrip z‖ ≤ B := by
  rw [(hf.hasFDerivWithinAt.prodMk hg.hasFDerivWithinAt).fderivWithin
    (uniqueDiffOn_closedStrip' z hz), ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  exact max_le hfn hgn

private theorem exists_bound_fderiv_clippedLength :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, ‖fderiv ℝ (continuationBoundedLength 2) s‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_fderiv_bound_of_compact
    (contDiff_continuationBoundedLength 2) (isCompact_Icc (a := (-3 : ℝ)) (b := 3))
  refine ⟨C, hC0, fun s ↦ ?_⟩
  by_cases hs : s ∈ Icc (-3 : ℝ) 3
  · exact hC s hs
  by_cases hl : s < -3
  · have he : continuationBoundedLength 2 =ᶠ[𝓝 s] (fun _ ↦ (-3 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hl] with w hw
      calc
        continuationBoundedLength 2 w = -(2 + 1 : ℝ) :=
          continuationBoundedLength_left_const (R := 2) (s := w) (by norm_num)
            (by linarith only [mem_Iio.mp hw])
        _ = -3 := by norm_num
    rw [he.fderiv_eq, fderiv_const_apply, norm_zero]
    exact hC0
  · have hr : 3 < s := lt_of_not_ge fun hrs ↦ hs ⟨le_of_not_gt hl, hrs⟩
    have he : continuationBoundedLength 2 =ᶠ[𝓝 s] (fun _ ↦ (3 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hr] with w hw
      calc
        continuationBoundedLength 2 w = (2 + 1 : ℝ) :=
          continuationBoundedLength_right_const (R := 2) (s := w) (by norm_num)
            (by linarith only [mem_Ioi.mp hw])
        _ = 3 := by norm_num
    rw [he.fderiv_eq, fderiv_const_apply, norm_zero]
    exact hC0

private theorem contDiff_hChannels (T : ℝ) : ContDiff ℝ ∞ (compositionHChannels T) :=
  (((contDiff_continuationBoundedLength 2).comp (contDiff_fst.add contDiff_const)).prodMk
    ((contDiff_continuationBoundedLength 2).comp (contDiff_fst.sub contDiff_const))).prodMk
      (contDiff_const.prodMk contDiff_snd)

private theorem exists_uniform_hChannel_derivatives :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ) (z : Pt), z ∈ JainFirst.Floer.closedStrip →
      ‖fderivWithin ℝ (compositionHChannels T) JainFirst.Floer.closedStrip z‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_fderiv_clippedLength
  let M := max C 1
  have hM : 0 ≤ M := hC0.trans (le_max_left _ _)
  refine ⟨M, hM, fun T z hz ↦ ?_⟩
  have hu (a : ℝ) : ‖fderivWithin ℝ (fun w : Pt ↦ continuationBoundedLength 2 (w.1+a))
      JainFirst.Floer.closedStrip z‖ ≤ M := by
    have ht : HasFDerivAt (fun w : Pt ↦ w.1 + a) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
      hasFDerivAt_fst.add_const a
    have hd : HasFDerivWithinAt (fun w : Pt ↦ continuationBoundedLength 2 (w.1+a))
        ((fderiv ℝ (continuationBoundedLength 2) (z.1+a)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
        JainFirst.Floer.closedStrip z := by
      simpa only [Function.comp_def] using
        (((contDiff_continuationBoundedLength 2).differentiable
          (by simp) (z.1+a)).hasFDerivAt.comp z ht).hasFDerivWithinAt
            (s := JainFirst.Floer.closedStrip)
    rw [hd.fderivWithin (uniqueDiffOn_closedStrip' z hz)]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..))).trans
      ((hC _).trans (le_max_left _ _))
  have hA : ContDiff ℝ ∞ (fun w : Pt ↦
      (continuationBoundedLength 2 (w.1+T), continuationBoundedLength 2 (w.1-T))) :=
    ((contDiff_continuationBoundedLength 2).comp (contDiff_fst.add contDiff_const)).prodMk
      ((contDiff_continuationBoundedLength 2).comp (contDiff_fst.sub contDiff_const))
  have hA' : ‖fderivWithin ℝ (fun w : Pt ↦
      (continuationBoundedLength 2 (w.1+T), continuationBoundedLength 2 (w.1-T))) JainFirst.Floer.closedStrip z‖ ≤ M :=
    norm_fderivWithin_pair_le
      (f := fun w : Pt ↦ continuationBoundedLength 2 (w.1+T))
      (g := fun w : Pt ↦ continuationBoundedLength 2 (w.1-T)) hz
      (((contDiff_continuationBoundedLength 2).comp
        (contDiff_fst.add contDiff_const)).differentiable (by simp) z).differentiableWithinAt
      (((contDiff_continuationBoundedLength 2).comp
        (contDiff_fst.sub contDiff_const)).differentiable (by simp) z).differentiableWithinAt
      (hu T) (by simpa only [sub_eq_add_neg] using hu (-T))
  have hB : ContDiff ℝ ∞ (fun w : Pt ↦ (JainFirst.Pairwise.NativeRelativeContinuation.relativeScale T, w.2)) :=
    contDiff_const.prodMk contDiff_snd
  have hB' : ‖fderivWithin ℝ (fun w : Pt ↦ (JainFirst.Pairwise.NativeRelativeContinuation.relativeScale T, w.2)) JainFirst.Floer.closedStrip z‖ ≤ M := by
    refine norm_fderivWithin_pair_le hz (differentiableWithinAt_const _)
      (hasFDerivAt_snd.hasFDerivWithinAt.differentiableWithinAt) ?_ ?_
    · rw [fderivWithin_const_apply, norm_zero]
      exact hM
    · rw [hasFDerivAt_snd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_closedStrip' z hz)]
      exact (ContinuousLinearMap.norm_snd_le ..).trans (le_max_right _ _)
  exact norm_fderivWithin_pair_le hz (hA.differentiable (by simp) z).differentiableWithinAt
    (hB.differentiable (by simp) z).differentiableWithinAt hA' hB'

private theorem transition_clippedLength (s : ℝ) :
    Real.smoothTransition (continuationBoundedLength 2 s) = Real.smoothTransition s := by
  by_cases hl : s ≤ -2
  · have hl' := continuationBoundedLength_le_left (by norm_num : (0 : ℝ) ≤ 2) hl
    rw [Real.smoothTransition.zero_of_nonpos (by linarith : continuationBoundedLength 2 s ≤ 0),
      Real.smoothTransition.zero_of_nonpos (by linarith : s ≤ 0)]
  by_cases hr : 2 ≤ s
  · have hr' := le_continuationBoundedLength_right (by norm_num : (0 : ℝ) ≤ 2) hr
    rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ continuationBoundedLength 2 s),
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ s)]
  rw [continuationBoundedLength_eq_of_mem ⟨le_of_not_ge hl, le_of_not_ge hr⟩]

/-- This is the forward T0=0 to T clock, not the inverse pullback. -/
def pushedClockFromChannels (forward : Bool) (q : Clock) : ℝ :=
  (1 - q.2.2) * (if forward then Real.smoothTransition q.1.1 - Real.smoothTransition q.1.2
    else -(Real.smoothTransition q.1.1 - Real.smoothTransition q.1.2))

private theorem contDiff_pushedClockFromChannels (forward : Bool) :
    ContDiff ℝ ∞ (pushedClockFromChannels forward) := by
  have hs : ContDiff ℝ ∞ (fun q : Clock ↦
      Real.smoothTransition q.1.1 - Real.smoothTransition q.1.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst.fst).sub
      (Real.smoothTransition.contDiff.comp contDiff_fst.snd)
  cases forward
  · exact (contDiff_const.sub contDiff_snd.snd).mul hs.neg
  · exact (contDiff_const.sub contDiff_snd.snd).mul hs

private theorem pushedClock_eq (forward : Bool) (T : ℝ) {z : Pt} (hz : z ∈ JainFirst.Floer.closedStrip) :
    pushedClockFromChannels forward (compositionHChannels T z) =
      sectionGaugeClock forward 0 T (stripParameter z.1, chordParameter z.2) := by
  have ht : (chordParameter z.2 : ℝ) = z.2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  simp only [pushedClockFromChannels, compositionHChannels, transition_clippedLength,
    sectionGaugeClock, compactClock_stripParameter, ht, clock_apply,
    add_zero, sub_zero, sub_self]
  cases forward
  · simp only [Bool.false_eq_true, ite_false]
    ring
  · simp only [ite_true, sub_zero]

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R2 × R2)) × (D → R2))
local notation "Base" => CobordismFixedBoundaryFeatures Fibre Ambient
local notation "Feature" => (ℝ × (ℝ × Base))
local notation "F" => (Clock × Feature)
local notation "Matrices" => (Bool ⊕ D → M3)
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)

/-- The actual base at identity neck. Its frame is exactly the already
chosen raw splice at the fixed matching chord. -/
def actualSpliceBase (T : ℝ) (P : C(Sq, Target)) (pstar : Bool ⊕ D → UnitSphere)
    (m : C(Sq, Matrices)) : C(Sq, Base) :=
  ⟨fun q ↦ ((q.2 : ℝ), incl (sectionGaugePhysicalMap W forward T 0 P q), movingAssemble pstar (m q)),
    (continuous_subtype_val.comp continuous_snd).prodMk
      (((incl).contMDiff.continuous.comp (sectionGaugePhysicalMap W forward T 0 P).continuous).prodMk
        ((contDiff_movingAssemble pstar).continuous.comp m.continuous))⟩

theorem actualSpliceBase_eq_frame (T : ℝ) (P : C(Sq, Target))
    (pstar : Bool ⊕ D → UnitSphere) (m : C(Sq, Matrices))
    (Fr : CobordismFixedBoundaryAmbientFrame incl (sectionGaugePhysicalMap W forward T 0 P))
    (hFr : ∀ q, Fr.matrix q = movingAssemble pstar (m q)) (q : Sq) :
    actualSpliceBase W forward T P pstar m q =
      cobordismFixedBoundaryFeature incl (sectionGaugePhysicalMap W forward T 0 P) Fr.matrix q := by
  change ((q.2 : ℝ), incl (sectionGaugePhysicalMap W forward T 0 P q), movingAssemble pstar (m q)) =
    ((q.2 : ℝ), incl (sectionGaugePhysicalMap W forward T 0 P q), Fr.matrix q)
  rw [hFr]

/-- Sphere anchoring is preserved by the negative pullback. All three
families of sphere slots are read in their original positions. -/
private theorem movingPos_eq_actual_inverseSheared (T : ℝ) (P : C(Sq, Target))
    (pstar : Bool ⊕ D → UnitSphere) (m : C(Sq, Matrices)) (q : Sq)
    (h : ∀ d, m q d *ᵥ rawPt (pstar d) = rawPt (sphereCoords (P q) d)) :
    movingPos pstar (sectionGaugePhysicalMap W forward T 0 P q).1.1 (m q) =
      incl (sectionGaugePhysicalMap W forward T 0 P q) := by
  let v := sectionGaugePhysicalMap W forward T 0 P
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  have he (d : Bool ⊕ D) : m q d *ᵥ rawPt (pstar d) = rawPt (sphereCoords (v q) d) := by
    rcases d with b | d
    · cases b
      · exact h (.inl false)
      · exact h (.inl true)
    · exact h (.inr d)
  rw [fullIncl_apply]
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) ?_
  · change e.symm (m q (.inl false) *ᵥ rawPt (pstar (.inl false))) = ((v q).1.2.1 : Vec3)
    apply e.injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact he (.inl false)
  · change e.symm (m q (.inl true) *ᵥ rawPt (pstar (.inl true))) = ((v q).1.2.2 : Vec3)
    apply e.injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact he (.inl true)
  · funext d
    change e.symm (m q (.inr d) *ᵥ rawPt (pstar (.inr d))) =
      cobordismFixedBoundary_sphereProductInclusion D (v q).2 d
    apply e.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, sphereIncl_apply]
    exact he (.inr d)

private def augmentedFromCompactInput (pstar : Bool ⊕ D → UnitSphere)
    (u : Clock × Ambient × Matrices) : F :=
  let σ := pushedClockFromChannels forward u.1
  (u.1, (u.1.2.2, (σ, (u.1.2.2,
    planarGaugeAmbientMotion W (-σ) u.2.1, movingAssemble pstar u.2.2))))

private theorem contDiff_augmentedFromCompactInput (pstar : Bool ⊕ D → UnitSphere) :
    ContDiff ℝ ∞ (augmentedFromCompactInput W forward pstar) := by
  have hT : ContDiff ℝ ∞ (fun u : Clock × Ambient × Matrices ↦ u.1.2.2) := contDiff_fst.snd.snd
  have hσ := (contDiff_pushedClockFromChannels forward).comp
    (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Clock × Ambient × Matrices → Clock))
  have hp : ContDiff ℝ ∞ (fun u : Clock × Ambient × Matrices ↦
      planarGaugeAmbientMotion W (-(pushedClockFromChannels forward u.1)) u.2.1) :=
    (contDiff_planarGaugeAmbientMotion W).comp (hσ.neg.prodMk contDiff_snd.fst)
  have hm := (contDiff_movingAssemble pstar).comp
    (contDiff_snd.snd : ContDiff ℝ ∞ (fun u : Clock × Ambient × Matrices ↦ u.2.2))
  exact contDiff_fst.prodMk (hT.prodMk (hσ.prodMk (hT.prodMk (hp.prodMk hm))))

/-- The same finite feature and first-jet carrier works on the whole original
closed strip, not just the three residual bands. This consumes the physical
carrier and the same exact fixed-anchor rotation field; no tube, radius, or
new choice is hidden in the state. -/
theorem exists_actualSplice_compactAugmentedJet
    (P : ℝ → C(Sq, Target)) (pstar : Bool ⊕ D → UnitSphere) (m : ℝ → C(Sq, Matrices))
    (JP : Set (Ambient × (Pt →L[ℝ] Ambient))) (hJP : IsCompact JP)
    {BM : ℝ} (hBM : 0 ≤ BM)
    (hP : ∀ᶠ T : ℝ in atTop,
      ContMDiffOn 𝓘(ℝ, Pt) Model ∞ (stripMap (P T)) JainFirst.Floer.closedStrip ∧
      ∀ z ∈ JainFirst.Floer.closedStrip, (incl (stripMap (P T) z),
        fderivWithin ℝ (fun w ↦ incl (stripMap (P T) w)) JainFirst.Floer.closedStrip z) ∈ JP)
    (hM : ∀ᶠ T : ℝ in atTop,
      (∀ q, m T q ∈ rotationFamilies (Bool ⊕ D)) ∧
      (∀ q d, m T q d *ᵥ rawPt (pstar d) = rawPt (sphereCoords (P T q) d)) ∧
      ContDiffOn ℝ ∞ (stripMap (m T)) JainFirst.Floer.closedStrip ∧
      ∀ z ∈ JainFirst.Floer.closedStrip, ‖fderivWithin ℝ (stripMap (m T)) JainFirst.Floer.closedStrip z‖ ≤ BM) :
    ∃ (K : Set F) (Kc : Set ℂ) (B : ℝ), IsCompact K ∧ IsCompact Kc ∧ 0 ≤ B ∧
      (∀ x ∈ K, x.2.2.2 ∈ movingFeatures pstar Kc) ∧
      ∀ᶠ T : ℝ in atTop,
        let base := actualSpliceBase W forward T (P T) pstar (m T)
        ContDiffOn ℝ ∞ (stripMap base) JainFirst.Floer.closedStrip ∧
        ContDiffOn ℝ ∞ (augmentedFeatureAt forward T base) JainFirst.Floer.closedStrip ∧
        ∀ z ∈ JainFirst.Floer.closedStrip, (augmentedFeatureAt forward T base z,
          fderivWithin ℝ (augmentedFeatureAt forward T base) JainFirst.Floer.closedStrip z) ∈
          K ×ˢ closedBall (0 : Pt →L[ℝ] F) B := by
  obtain ⟨KC, hKC, hClockMem⟩ := exists_compact_compositionHChannels
  obtain ⟨BC, _, hBC⟩ := exists_uniform_hChannel_derivatives
  obtain ⟨BP, hBP⟩ := hJP.exists_bound_of_continuousOn continuous_snd.continuousOn
  let K₀ : Set (Clock × Ambient × Matrices) :=
    KC ×ˢ (Prod.fst '' JP) ×ˢ rotationFamilies (Bool ⊕ D)
  have hK₀ : IsCompact K₀ :=
    hKC.prod ((hJP.image continuous_fst).prod isCompact_rotationFamilies)
  let Φ := augmentedFromCompactInput W forward pstar
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_augmentedFromCompactInput W forward pstar
  obtain ⟨CΦ, hCΦ0, hCΦ⟩ := exists_fderiv_bound_of_compact hΦ hK₀
  let B₀ := max BC (max BP BM)
  have hB₀ : 0 ≤ B₀ := hBM.trans ((le_max_right BP BM).trans (le_max_right BC (max BP BM)))
  let readBase (x : F) := x.2.2.2
  have hReadBase : Continuous readBase := continuous_snd.snd.snd
  let readPlanar (x : Base) : ℂ := x.2.1.1.1
  have hReadPlanar : Continuous readPlanar := continuous_snd.fst.fst.fst
  let Kc : Set ℂ := (readPlanar ∘ readBase ∘ Φ) '' K₀
  have hKc : IsCompact Kc := hK₀.image (hReadPlanar.comp (hReadBase.comp hΦ.continuous))
  let Kb := movingFeatures pstar Kc
  have hKb : IsCompact Kb := isCompact_movingFeatures pstar hKc
  let K : Set F := (Φ '' K₀) ∩ (readBase ⁻¹' Kb)
  have hK : IsCompact K :=
    (hK₀.image hΦ.continuous).inter_right (hKb.isClosed.preimage hReadBase)
  refine ⟨K, Kc, CΦ * B₀, hK, hKc, mul_nonneg hCΦ0 hB₀, fun _ hx ↦ hx.2, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hP, hM] with T hT hP' hM'
  obtain ⟨hPs, hPJ⟩ := hP'
  obtain ⟨hMS, hTransport, hMs, hMB⟩ := hM'
  let base := actualSpliceBase W forward T (P T) pstar (m T)
  let f : Pt → Clock × Ambient × Matrices :=
    fun z ↦ (compositionHChannels T z, (incl (stripMap (P T) z), stripMap (m T) z))
  have hys : ContDiffOn ℝ ∞ (fun z ↦ incl (stripMap (P T) z)) JainFirst.Floer.closedStrip :=
    ((incl).contMDiff.comp_contMDiffOn hPs).contDiffOn
  have hf : ContDiffOn ℝ ∞ f JainFirst.Floer.closedStrip :=
    (contDiff_hChannels T).contDiffOn.prodMk (hys.prodMk hMs)
  have hMem (z : Pt) (hz : z ∈ JainFirst.Floer.closedStrip) : f z ∈ K₀ :=
    ⟨hClockMem T hT z hz, ⟨_, hPJ z hz, rfl⟩, hMS _⟩
  have hEq : EqOn (augmentedFeatureAt forward T base) (Φ ∘ f) JainFirst.Floer.closedStrip := by
    intro z hz
    let q : Sq := (stripParameter z.1, chordParameter z.2)
    have htime : (q.2 : ℝ) = z.2 := congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
    have hinv : sectionGaugeClock forward T 0 q =
        -sectionGaugeClock forward 0 T q := by
      simp only [sectionGaugeClock]
      ring
    have hh : incl (sectionGaugePhysicalMap W forward T 0 (P T) q) =
        planarGaugeAmbientMotion W (- pushedClockFromChannels forward (compositionHChannels T z))
          (incl (P T q)) := by
      change incl (planarGaugeMotion W (sectionGaugeClock forward T 0 q) (P T q)) = _
      rw [hinv, pushedClock_eq forward T hz, planarGaugeAmbientMotion_inclusion]
    change (compositionHChannels T z, (z.2, (sectionGaugeClock forward 0 T q,
      ((q.2 : ℝ), incl (sectionGaugePhysicalMap W forward T 0 (P T) q), movingAssemble pstar (m T q))))) =
      (compositionHChannels T z, (z.2, (pushedClockFromChannels forward (compositionHChannels T z),
      (z.2, planarGaugeAmbientMotion W (-pushedClockFromChannels forward (compositionHChannels T z))
        (incl (P T q)), movingAssemble pstar (m T q)))))
    rw [htime, hh, pushedClock_eq forward T hz]
  have hAug : ContDiffOn ℝ ∞ (augmentedFeatureAt forward T base) JainFirst.Floer.closedStrip :=
    (hΦ.comp_contDiffOn hf).congr fun z hz ↦ hEq hz
  have hBase : ContDiffOn ℝ ∞ (stripMap base) JainFirst.Floer.closedStrip :=
    (contDiff_snd.snd.snd.comp_contDiffOn hAug)
  refine ⟨hBase, hAug, fun z hz ↦ ⟨⟨⟨f z, hMem z hz, (hEq hz).symm⟩, ?_⟩, ?_⟩⟩
  · let q : Sq := (stripParameter z.1, chordParameter z.2)
    let v := sectionGaugePhysicalMap W forward T 0 (P T)
    have hread : readBase (augmentedFeatureAt forward T base z) = base q := rfl
    have hc : (v q).1.1 ∈ Kc := by
      refine ⟨f z, hMem z hz, ?_⟩
      change readPlanar (readBase ((Φ ∘ f) z)) = (v q).1.1
      rw [← hEq hz, hread]
      exact congrArg (fun y : Ambient ↦ y.1.1) (fullIncl_apply (v q))
    refine ⟨((q.2 : ℝ), (v q).1.1, m T q), ⟨q.2.property, hc, hMS q⟩, ?_⟩
    change movingFeature pstar ((q.2 : ℝ), (v q).1.1, m T q) = base q
    change ((q.2 : ℝ), movingPos pstar (v q).1.1 (m T q), movingAssemble pstar (m T q)) =
      ((q.2 : ℝ), incl (v q), movingAssemble pstar (m T q))
    rw [movingPos_eq_actual_inverseSheared W forward T (P T) pstar (m T) q (hTransport q)]
  change fderivWithin ℝ (augmentedFeatureAt forward T base) JainFirst.Floer.closedStrip z ∈
    closedBall (0 : Pt →L[ℝ] F) (CΦ * B₀)
  refine Metric.mem_closedBall.mpr ?_
  rw [dist_zero_right
    (fderivWithin ℝ (augmentedFeatureAt forward T base) JainFirst.Floer.closedStrip z)]
  have hb : ‖fderivWithin ℝ f JainFirst.Floer.closedStrip z‖ ≤ B₀ := by
    apply norm_fderivWithin_pair_le hz ((contDiff_hChannels T).differentiable (by simp) z).differentiableWithinAt
      ((hys.prodMk hMs).differentiableOn (by simp) z hz)
      ((hBC T z hz).trans (le_max_left _ _))
    exact norm_fderivWithin_pair_le hz (hys.differentiableOn (by simp) z hz)
      (hMs.differentiableOn (by simp) z hz)
      ((hBP _ (hPJ z hz)).trans ((le_max_left _ _).trans (le_max_right _ _)))
      ((hMB z hz).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hComp :
      fderivWithin ℝ (Φ ∘ f) JainFirst.Floer.closedStrip z =
        (fderiv ℝ Φ (f z)).comp (fderivWithin ℝ f JainFirst.Floer.closedStrip z) :=
    fderiv_comp_fderivWithin (f := f) (g := Φ) (s := JainFirst.Floer.closedStrip) z
      (hΦ.differentiable (by simp) (f z)) (hf.differentiableOn (by simp) z hz)
      (uniqueDiffOn_closedStrip' z hz)
  rw [fderivWithin_congr' hEq hz, hComp]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hCΦ _ (hMem z hz)) hb (norm_nonneg _) hCΦ0)

end JainFirst.Validation.CompositionAugmentedWholeJets

/--
info: 'JainFirst.Validation.CompositionAugmentedWholeJets.exists_actualSplice_compactAugmentedJet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Validation.CompositionAugmentedWholeJets.exists_actualSplice_compactAugmentedJet
