module

public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHFixedPhysicalReadoutRadius

public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHFixedCompactRaw
public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHPhysicalFeatureBudget
public import JainFirst.Pairwise.NativeSelectedContinuationSectionBackground
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! This additive extension includes the original zero-neck state. All
physical data and the proof are retained; only the unnecessary strict
positivity premise is weakened to nonnegativity. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open JainFirst.Unconditional.ContinuationActualIndex

open Floer Floer.V4 NativeInterface.V2 ContinuationRemovable JainFirst.Pairwise
  Pairwise.NativeCylindricalSelectedComparison Pairwise.NativeRelativeContinuationMoving
  Pairwise.NativeSelectedContinuationSection
  FiniteHReadoutTransport FiniteHPhysicalFeatureBudget

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
  (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "Base" => CobordismFixedBoundaryFeatures Fibre Ambient
local notation "Feature" => Point × (ℝ × Base)
local notation "Jet" => Feature × (Point →L[ℝ] Feature)

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- Choose the coefficient radius from the whole compact feature of one
fixed inverse-center tube, then form its exact weighted raw and physical
charts at that radius. The datum, width, weight, frame, complete chords and
both boundary labels are unchanged. No parameter or coefficient family is
constructed. -/
theorem exists_finiteH_sameCompactReadoutRadius_nonnegative
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
    (forward : Bool) {T : ℝ} (hT : 0 ≤ T)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (K : Set ((UnitSphere × UnitSphere) × (D → UnitSphere)))
    (hj₀ : range j₀ = cobordismFixedBoundaryLower W.outgoingProfile K)
    {form : SmoothTwoForm I Target} {D₀ : ContinuationData form}
    {lower upper : ChordInterval → Set Target} {input output : C(ChordInterval, Target)}
    (u : ContinuationStrip D₀ lower upper input output)
    (hLo : ∀ q, lower q = cobordismFixedBoundaryLower (profile W forward T q) K)
    (hHi : ∀ q, upper q = range j₁)
    (v : C(Square, Target))
    (hvRead : EqOn (stripMap v)
      (fun z ↦ (finiteNeckInverseGraph W forward T (stripMap u.map) z).2) Floer.closedStrip)
    (F : CobordismFixedBoundaryAmbientFrame incl v) {δ : ℝ} (hδ : 0 ≤ δ)
    (c : C(ChordInterval, ℝ)) (hc : ∀ s, c (stripParameter s) = continuationBoundedLength (T+1) s)
    (τ : C(Square, ℝ)) (hτ : ∀ q, τ q = (1 - (q.2 : ℝ)) * compactClock forward T q.1)
    {Br Bv BF : ℝ} (hBr : 0 ≤ Br) (hBv : 0 ≤ Bv) (hBF : 0 ≤ BF)
    (hrB : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (finiteNeckClockExtended forward T) Floer.closedStrip z‖ ≤ Br)
    (hvB : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun w : Point ↦
        incl (finiteNeckInverseGraph W forward T (stripMap u.map) w).2) Floer.closedStrip z‖ ≤ Bv)
    (hFB : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap F.matrix) Floer.closedStrip z‖ ≤ BF) :
    ∃ (hv₀ : ∀ s, v (s,chordStart) ∈ range j₀)
      (hv₁ : ∀ s, v (s,chordFinish) ∈ range j₁)
      (C : CobordismFixedBoundaryCompactTube incl j₀ j₁ v F.matrix)
      (O : Set Ambient) (ρ : Ambient → Target) (b : Point →ᵇ Jet) (U : Set Jet) (r : ℝ)
      (Raw : SpatialStripTube I (M := Target) δ
        (cobordismFixedBoundaryTracePlanes j₀ j₁ v F.frame hv₀ hv₁)),
      let f := clockedPhysicalFeature c τ (cobordismFixedBoundaryFeature incl v F.matrix)
      let χ := stripMap f
      let q := continuationPhysicalReadout W C.smoothReadout
      let S := Raw.postcomposeContinuationGauge (finiteHAbsoluteTubeGauge (D := D) W forward T τ hτ)
      IsOpen O ∧ ContMDiffOn 𝓘(ℝ, Ambient) I ∞ ρ O ∧
      MapsTo (incl : Target → Ambient) univ O ∧ LeftInverse ρ (incl : Target → Ambient) ∧
      IsOpen U ∧ 0 < r ∧ r ≤ C.radius ∧ Raw.compactTube = C.tube ∧ S.radius = r ∧
      (∀ w a (h0 : (0 : Fibre) ∈ ball 0 Raw.radius),
        ((Raw.tube_frame w 0 h0).symm a : Fibre) =
          (F.frame (stripParameter w.1, chordParameter w.2) a : Fibre)) ∧
      ContDiffOn ℝ ∞ χ Floer.closedStrip ∧ ContDiff ℝ ∞ q ∧
      (∀ z ∈ Floer.closedStrip, (χ z).1 = (continuationBoundedLength (T+1) z.1,z.2)) ∧
      (∀ z ∈ Floer.closedStrip, b z = (χ z, fderivWithin ℝ χ Floer.closedStrip z)) ∧
      b ∈ JainFirst.Analysis.boundedCompositionDomain U ∧ U ×ˢ ball (0 : Fibre) S.radius ⊆ domain q O ∧
      (∀ z ∈ Floer.closedStrip, ∀ x ∈ ball (0 : Fibre) S.radius, q (χ z,x) = incl (S.tube (z,x))) ∧
      S.map 0 = u.map ∧
      (∀ a t, S.map a (chordStart,t) = output t ∧ S.map a (chordFinish,t) = input t) ∧
      ∀ a ∈ S.region, ∀ s, S.map a (stripParameter s,chordStart) ∈ lower (stripParameter s) ∧
        S.map a (stripParameter s,chordFinish) ∈ upper (stripParameter s) := by
  obtain ⟨hv₀, hv₁, C, hRetain⟩ :=
    exists_finiteH_fixedCompactRaw W forward T τ hτ j₀ j₁ K hj₀ u hLo hHi v hvRead F hδ
  let base := cobordismFixedBoundaryFeature incl v F.matrix
  let f := clockedPhysicalFeature c τ base
  let q := continuationPhysicalReadout W C.smoothReadout
  obtain ⟨hf, Bχ, _, hχ⟩ :=
    exists_physicalFeature_firstJetBound_of_actualBudgets W forward hT u.map v u.smooth
      (fun z hz ↦ hvRead hz) F c hc τ hτ hBr hBv hBF hrB hvB hFB
  have hq : ContDiff ℝ ∞ q := contDiff_continuationPhysicalReadout W C.readout_smooth
  let _ : Nonempty Target := ⟨v (chordStart,chordStart)⟩
  obtain ⟨O, hO, hiO, _, ρ, hρ, hLeft⟩ :=
    (incl).exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  have hCenter (a : Square) : Injective (vertical q (f a, 0)) ∧ q (f a, 0) ∈ O := by
    let m : Ambient → Ambient := planarGaugeAmbientMotion W (τ a)
    have hM : ContDiff ℝ ∞ m :=
      (contDiff_planarGaugeAmbientMotion W).comp (contDiff_const.prodMk contDiff_id)
    have hV := hasFDerivAt_fiberDerivative C.smoothReadout
      (C.readout_smooth.differentiable (by simp) (base a, 0))
    have hQ := hasFDerivAt_fiberDerivative q (hq.differentiable (by simp) (f a, 0))
    have hComp :=
      (hM.differentiable (by simp) (C.smoothReadout (base a, 0))).hasFDerivAt.comp (0 : Fibre) hV
    have hEq : vertical q (f a, 0) =
        (fderiv ℝ m (C.smoothReadout (base a, 0))).comp (fiberDerivative C.smoothReadout (base a, 0)) :=
      by simpa only [vertical, fiberDerivative] using hQ.unique hComp
    refine ⟨hEq.symm ▸ (injective_fderiv_planarGaugeAmbientMotion W _ _).comp
      (C.readout_deriv_injective a 0 (mem_ball_self C.radius_pos)), ?_⟩
    change planarGaugeAmbientMotion W (τ a) (C.smoothReadout (base a, 0)) ∈ O
    rw [← C.exact_readout a 0 (mem_ball_self C.radius_pos), planarGaugeAmbientMotion_inclusion]
    exact hiO (mem_range_self _)
  obtain ⟨b, U, r, hU, hr, hrC, hJet, hBg, hDomain⟩ :=
    exists_nativeContinuationCoefficientRadius f hf (B := Bχ) hχ q hq hO C.radius_pos hCenter
  obtain ⟨Raw, hCompact, hRad, _, hFrame, hZero, hEnds, hSides⟩ := hRetain r hr hrC
  let g := finiteHAbsoluteTubeGauge (D := D) W forward T τ hτ
  let S := Raw.postcomposeContinuationGauge g
  have hAction (a : Square) (y : Target) :
      g.action a y = planarGaugeMotion W ((1 - (a.2 : ℝ)) * compactClock forward T a.1) y := by
    change planarGaugeMotion W (τ a) y = _
    rw [hτ]
  have hSR : S.radius = r := hRad
  have hDom : U ×ˢ ball (0 : Fibre) S.radius ⊆ domain q O := hSR.symm ▸ hDomain
  refine ⟨hv₀, hv₁, C, O, ρ, b, U, r, Raw, hO, hρ, fun p _ ↦ hiO (mem_range_self p), hLeft,
    hU, hr, hrC, hCompact, hSR, hFrame, hf, hq, ?_, hJet, hBg, hDom, ?_, hZero, hEnds, hSides⟩
  · intro z hz
    exact clockedPhysicalFeature_source c τ base (T+1) hc hz
  · intro z _ x hx
    exact finiteNeck_readout_postcompose_exact W forward T F C c τ hτ Raw hCompact
      (hRad.trans_le hrC) g hAction z hx

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_finiteH_sameCompactReadoutRadius_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_finiteH_sameCompactReadoutRadius_nonnegative

end JainFirst.Unconditional.ContinuationActualIndexAttachment
