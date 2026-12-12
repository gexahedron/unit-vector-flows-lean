module

public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHNonnegativeRadius
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHNonnegativeBudget
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReadout

public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHFixedCompactRaw
public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHPhysicalFeatureBudget
public import JainFirst.Pairwise.NativeSelectedContinuationSectionBackground
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! Construct one physical tube with both the original frozen source clock
and the larger source clock needed by the original joint neck family.
The radius is chosen once, before the weighted tube; no already selected
state space, tube or radius is replaced. The large readout uses the complete
nonzero-sphere domain required by the supplied-tube coefficient producer. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open JainFirst.Unconditional.ContinuationActualIndex

open Floer Floer.V4 NativeInterface.V2 ContinuationRemovable JainFirst.Pairwise
  Pairwise.NativeCylindricalSelectedComparison Pairwise.NativeRelativeContinuationMoving
  Pairwise.NativeSelectedContinuationSection
  FiniteHReadoutTransport FiniteHPhysicalFeatureBudget
  Pairwise.NativeRelativeContinuationMoving.Readout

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

/-- Retained input for the original joint-coefficient producer on this
identical physical tube. Its bounded source clock is allowed to differ from
the frozen section's clock; its native readout and whole radius are exact. -/
structure FiniteHJointPhysicalReadout
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube I (M := Target) δ planes) (T : ℝ) where
  compactFeature : C(Square, Feature)
  feature_smooth : ContDiffOn ℝ ∞ (stripMap compactFeature) Floer.closedStrip
  readout : Feature × Fibre → Ambient
  readout_smooth : ContDiff ℝ ∞ readout
  clock : Feature → Point
  clock_smooth : ContDiff ℝ ∞ clock
  clock_eq : ∀ z ∈ Floer.closedStrip,
    clock (stripMap compactFeature z) = (continuationBoundedLength (|T| + 2) z.1,z.2)
  readout_eq : ∀ z ∈ Floer.closedStrip, ∀ x ∈ ball (0 : Fibre) S.radius,
    readout (stripMap compactFeature z,x) = incl (S.tube (z,x))
  background : Point →ᵇ Jet
  backgroundDomain : Set Jet
  backgroundDomain_open : IsOpen backgroundDomain
  background_mem : background ∈ JainFirst.Analysis.boundedCompositionDomain backgroundDomain
  background_jet : ∀ z ∈ Floer.closedStrip,
    background z = (stripMap compactFeature z,
      fderivWithin ℝ (stripMap compactFeature) Floer.closedStrip z)
  coefficientDomain : backgroundDomain ×ˢ ball (0 : Fibre) S.radius ⊆
    domain readout (ambientSphereOpen (D := D))

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- Choose a single positive radius for the frozen T+1 feature and the
joint |T|+2 feature of the same compact geometry. The weighted raw tube is
constructed only once, at their minimum. The first certificate feeds the
unchanged state-index theorem; the second is the exact supplied-S input to
the original joint-coefficient producer. Both complete chords, the original
weight, moving sides and every nonnegative neck are retained. -/
theorem exists_finiteH_sameCompactDualReadoutRadius_nonnegative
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
      (∀ a ∈ S.region, ∀ s, S.map a (stripParameter s,chordStart) ∈ lower (stripParameter s) ∧
        S.map a (stripParameter s,chordFinish) ∈ upper (stripParameter s)) ∧
      Nonempty (FiniteHJointPhysicalReadout S T) := by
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
  have hCenterAt (clock : C(ChordInterval, ℝ)) (a : Square) :
      Injective (vertical q (clockedPhysicalFeature clock τ base a, 0)) ∧
        q (clockedPhysicalFeature clock τ base a, 0) ∈ O := by
    let f := clockedPhysicalFeature clock τ base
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
  obtain ⟨b, U, rSmall, hU, hrSmall, hrSmallC, hJet, hBg, hDomainSmall⟩ :=
    exists_nativeContinuationCoefficientRadius f hf (B := Bχ) hχ q hq hO C.radius_pos (hCenterAt c)
  obtain ⟨cJoint,hcJoint,_hJointStart,_hJointFinish⟩ :=
    exists_continuationBoundedLength_compactification (R := |T| + 2) (by positivity)
  let fJoint := clockedPhysicalFeature cJoint τ base
  obtain ⟨hfJoint,BJoint,_hBJoint,hJointBound⟩ :=
    exists_physicalFeature_firstJetBound_of_actualBudgets_atCap W forward hT
      (show 0 ≤ |T| + 2 by positivity) u.map v u.smooth
      (fun z hz ↦ hvRead hz) F cJoint hcJoint τ hτ hBr hBv hBF hrB hvB hFB
  have hCenterJoint (a : Square) :
      Injective (vertical q (fJoint a,0)) ∧
        q (fJoint a,0) ∈ ambientSphereOpen (D := D) := by
    refine ⟨(hCenterAt cJoint a).1, ?_⟩
    change planarGaugeAmbientMotion W (τ a) (C.smoothReadout (base a,0)) ∈
      ambientSphereOpen (D := D)
    rw [planarGaugeAmbientMotion_mem_ambientSphereOpen,
      ← C.exact_readout a 0 (mem_ball_self C.radius_pos)]
    exact inclusion_mem_ambientSphereOpen _
  obtain ⟨bJoint,UJoint,rJoint,hUJoint,hrJoint,_hrJointC,
      hJetJoint,hBgJoint,hDomainJoint⟩ :=
    exists_nativeContinuationCoefficientRadius fJoint hfJoint (B := BJoint)
      hJointBound q hq isOpen_ambientSphereOpen C.radius_pos hCenterJoint
  let r := min rSmall rJoint
  have hr : 0 < r := lt_min hrSmall hrJoint
  have hrC : r ≤ C.radius := (min_le_left rSmall rJoint).trans hrSmallC
  obtain ⟨Raw, hCompact, hRad, _, hFrame, hZero, hEnds, hSides⟩ := hRetain r hr hrC
  let g := finiteHAbsoluteTubeGauge (D := D) W forward T τ hτ
  let S := Raw.postcomposeContinuationGauge g
  have hAction (a : Square) (y : Target) :
      g.action a y = planarGaugeMotion W ((1 - (a.2 : ℝ)) * compactClock forward T a.1) y := by
    change planarGaugeMotion W (τ a) y = _
    rw [hτ]
  have hSR : S.radius = r := hRad
  have hDom : U ×ˢ ball (0 : Fibre) S.radius ⊆ domain q O := by
    intro p hp
    exact hDomainSmall ⟨hp.1,
      ball_subset_ball (hSR.trans_le (min_le_left rSmall rJoint)) hp.2⟩
  have hDomJoint : UJoint ×ˢ ball (0 : Fibre) S.radius ⊆
      domain q (ambientSphereOpen (D := D)) := by
    intro p hp
    exact hDomainJoint ⟨hp.1,
      ball_subset_ball (hSR.trans_le (min_le_right rSmall rJoint)) hp.2⟩
  have hReadJoint (z : Point) (_hz : z ∈ Floer.closedStrip)
      (x : Fibre) (hx : x ∈ ball (0 : Fibre) S.radius) :
      q (stripMap fJoint z,x) = incl (S.tube (z,x)) :=
    finiteNeck_readout_postcompose_exact W forward T F C cJoint τ hτ Raw hCompact
      (hRad.trans_le hrC) g hAction z hx
  let joint : FiniteHJointPhysicalReadout S T := {
    compactFeature := fJoint
    feature_smooth := hfJoint
    readout := q
    readout_smooth := hq
    clock := Prod.fst
    clock_smooth := contDiff_fst
    clock_eq := fun z hz ↦
      clockedPhysicalFeature_source cJoint τ base (|T| + 2) hcJoint hz
    readout_eq := hReadJoint
    background := bJoint
    backgroundDomain := UJoint
    backgroundDomain_open := hUJoint
    background_mem := hBgJoint
    background_jet := hJetJoint
    coefficientDomain := hDomJoint }
  refine ⟨hv₀, hv₁, C, O, ρ, b, U, r, Raw, hO, hρ,
    fun p _ ↦ hiO (mem_range_self p), hLeft,
    hU, hr, hrC, hCompact, hSR, hFrame, hf, hq, ?_, hJet, hBg, hDom,
    ?_, hZero, hEnds, hSides, ⟨joint⟩⟩
  · intro z hz
    exact clockedPhysicalFeature_source c τ base (T+1) hc hz
  · intro z _ x hx
    exact finiteNeck_readout_postcompose_exact W forward T F C c τ hτ Raw hCompact
      (hRad.trans_le hrC) g hAction z hx

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_finiteH_sameCompactDualReadoutRadius_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_finiteH_sameCompactDualReadoutRadius_nonnegative

end JainFirst.Unconditional.ContinuationActualIndexAttachment
