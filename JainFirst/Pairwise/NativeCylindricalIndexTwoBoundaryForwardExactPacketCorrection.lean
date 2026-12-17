module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardResidualContinuity
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardExactBackground
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardSymbolContinuity
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardOffsetContinuity
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardSameGaugeCorrection
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardAugmentedOperator
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryNonlinearBounds
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardPhysicalMap

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Assemble solution and physical map continuity for the exact
retained completed equation, original finite charts and same selected
state/right inverse, over one genuine moving source gauge. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices PhaseObservations
open JainFirst.StripGluing
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
open JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.ForwardExactResidualReadout

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 150000

local instance forwardExactPacketCorrectionFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => ((volume.restrict openStrip : Measure Point))

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u₀ v₀ : C(Square,M)}
  {Fr₀ : CobordismFixedBoundaryAmbientFrame i u₀} {Fr₁ : CobordismFixedBoundaryAmbientFrame i v₀}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ} {PL PR : Bool → ℝ → Submodule ℝ E}
  {T₀ : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ Fr₀.matrix}
  {T₁ : CobordismFixedBoundaryCompactTube i j₀ j₁ v₀ Fr₁.matrix}
  (C₀ : CobordismFixedBoundarySpatialSectionData A T₀ δ PL)
  (C₁ : CobordismFixedBoundarySpatialSectionData A T₁ δ PR)
  (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞) (eL eR : E ≃L[ℝ] E)
  (B : Bool → Submodule ℝ E)

local notation "S" => (C₀.S)
local notation "T" => (C₁.S)
local notation "featureL" => (cobordismFixedBoundaryFeature i u₀ Fr₀.matrix)
local notation "featureR" => (cobordismFixedBoundaryFeature i v₀ Fr₁.matrix)
local notation "left" => (cobordismFixedBoundary_physicalFeatures i u₀ Fr₀.matrix)
local notation "right" => (cobordismFixedBoundary_physicalFeatures i v₀ Fr₁.matrix)
local notation "Feat" => (CobordismFixedBoundaryFeatures E W)
local notation "PairFeature" => (Feat × Feat × ℝ)
local notation "TimedJet" => (ℝ × (PairFeature × (Point →L[ℝ] PairFeature)))
local notation "P" ℓ:max => (DirectSplice.tracePlanes ψ S T eL eR B ℓ)
local notation "Φ" ℓ:max => (DirectSplice.coordinate ψ S T eL eR ℓ)
local notation "Γ" ℓ:max => (DirectSplice.movingFrame ψ S T eL eR ℓ)
local notation "Dom" ℓ:max => (StripW1p δ (P ℓ) 4)
local notation "Target" => (StripLp (E := E) 4)
local notation "ClosedBuffer" => (Set.prod (Icc (-2 : ℝ) 2) (Icc (0 : ℝ) 1))
local notation "Middle" => (Set.prod (Ioo (-2 : ℝ) 2) (Icc (0 : ℝ) 1))
local notation "Window" => (Set.prod (Icc (-1 : ℝ) 1) (Ioo (0 : ℝ) 1))

local notation "Jet" => (E × E × E)
local notation "Symbol" => (Lp (Jet →L[ℝ] E) ∞ ν)
local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)
local notation "Whole" => ((ℝ × ℝ) × Jets × TimedJet × Jets)
local notation "Jc" => (cobordismFixedBoundary_endComplex A ψ)


local notation "side" b => ite (b = true) chordFinish chordStart

/-- Tie solution and physical map continuity to the SAME actual
RetainedNeckEquationAt packet, same finite source/fibre readout,
original probes and original selected correction. The quadratic
and small-state bounds are the exact fixed-radius ones from the
original short-window estimate; the native phase is not replaced
by an arbitrary continuous functional family. -/
theorem continuousAt_cylindrical_retained_exactPacket_map
    {α : Type} [TopologicalSpace α] (len : α → ℝ) (hlen : Continuous len) {a₀ : α}
    (hδ : 0 ≤ δ) (Q : ContinuousWeightedSourceGaugeFamily (fun p ↦ P (len p)) a₀)
    {F₀ F₁ : Feat × E → E} {U₀ U₁ : Set (Feat × E)} {rChart : ℝ}
    (N : CompactNeckBall featureL featureR F₀ F₁ U₀ U₁ eL eR T₀.radius T₁.radius rChart)
    (hChart : ball (0 : E) rChart ⊆ ψ.target)
    {ρ : ℝ} (hρ : 0 < ρ) (hρN : ρ ≤ N.radius)
    (hRad₀ : MapsTo eL (ball (0 : E) ρ) (ball 0 C₀.S.radius))
    (hRad₁ : MapsTo eR (ball (0 : E) ρ) (ball 0 C₁.S.radius))
    (K : Set TimedJet) (trim : ℝ) (hK : IsCompact K) (hKF : ∀ z ∈ K, z.2.1 ∈ N.features)
    (hKmem : ∀ ℓ z, z ∈ closedStrip → |z.1| ≤ ℓ-trim → GrowingJets.actualTimedJet left right ℓ z ∈ K)
    (hLen : ∀ p : Q.neighborhood, trim+2 ≤ len p.val)
    (uSmooth : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap u₀) closedStrip)
    (vSmooth : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap v₀) closedStrip)
    {rL rR : ℝ} (hrL : 0 < rL) (hrR : 0 < rR)
    (read₀ : ∀ b : Bool, CobordismFixedBoundaryEndReadoutJets I (stripMap u₀)
      (u₀ (side b,stripTransportMidpoint)) (!b) rL)
    (read₁ : ∀ b : Bool, CobordismFixedBoundaryEndReadoutJets I (stripMap v₀)
      (v₀ (side b,stripTransportMidpoint)) (!b) rR)
    (frame₀ : ∀ b : Bool, CobordismFixedBoundaryMatrixProfile Fr₀.matrix b (fun s ↦ Real.exp (-rL*|s|)))
    (frame₁ : ∀ b : Bool, CobordismFixedBoundaryMatrixProfile Fr₁.matrix b (fun s ↦ Real.exp (-rR*|s|)))
    (KL KR : InteriorPhaseTest E)
    (hPhase : Surjective (cylindricalPhysicalPhase (planes := P (len a₀)) KL KR hδ (len a₀) eL eR))
    (m : Q.neighborhood → Point →ᵇ TimedJet) (offset : Q.neighborhood → Target)
    (M₀ : Q.neighborhood → Symbol)
    (U : ∀ p : Q.neighborhood, SpatialStripTube I (M := M) δ (P (len p.val)))
    (E₀ : ∀ p : Q.neighborhood, Dom (len p.val) → Target)
    (D : ∀ p : Q.neighborhood, Dom (len p.val) →L[ℝ] Target)
    (Sq : ∀ p : Q.neighborhood, Target →L[ℝ] Dom (len p.val))
    (x : ∀ p : Q.neighborhood, Dom (len p.val))
    (hPack : ∀ p : Q.neighborhood, RetainedNeckEquationAt C₀ C₁ ψ eL eR B F₀ F₁ (len p.val) ρ
      (U p) (m p) (offset p) (E₀ p) (D p) (M₀ p))
    {Mnorm C R r V : ℝ} (hM : 0 ≤ Mnorm) (hC : 0 ≤ C) (hV : 0 ≤ V) (hr : 0 < r)
    (hR : 2*r ≤ R) (hSmall : 4*(2*Mnorm)*(4*C)*r ≤ 1) (hValueSmall : 2*V*r < ρ)
    (hVal : ∀ p, ‖(U p).fullBoundedValue‖ ≤ V)
    (hQuad : ∀ p : Q.neighborhood, ∀ u : Dom (len p.val), u ∈ closedBall (0 : Dom (len p.val)) R →
      ∀ v : Dom (len p.val), v ∈ closedBall (0 : Dom (len p.val)) R →
      ‖remainder (E₀ p) (D p) u-remainder (E₀ p) (D p) v‖ ≤ C*(‖u‖+‖v‖)*‖u-v‖)
    (hSq : ∀ p, (D p).comp (Sq p) = ContinuousLinearMap.id ℝ Target)
    (hRange : ∀ p, (Sq p).range =
      (cylindricalPhysicalPhase (planes := P (len p.val)) KL KR hδ (len p.val) eL eR).ker)
    (hNormSq : ∀ p, ‖Sq p‖ ≤ Mnorm)
    (hCorrect : ∀ p, x p ∈ (U p).region ∧
      cylindricalPhysicalPhase (planes := P (len p.val)) KL KR hδ (len p.val) eL eR (x p) = 0 ∧
      E₀ p (x p) = 0 ∧ ‖x p‖ ≤ r/4)
    (hCpt : ContinuousOn (fun p : Q.neighborhood × (Square × E) ↦
      DirectSplice.compactifiedTube ψ S T eL eR (len p.1.val) p.2)
      (univ ×ˢ ((univ : Set Square) ×ˢ ball (0 : E) ρ))) :
    ContinuousAt (fun p ↦ (U p).map (x p)) (⟨a₀,Q.base_mem⟩ : Q.neighborhood) := by
  let q : Q.neighborhood := ⟨a₀,Q.base_mem⟩
  let n (p : Q.neighborhood) := len p.val
  have hn : Continuous n := hlen.comp continuous_subtype_val
  let Λ := compactChordSplice F₀ F₁ eL eR
  let J := stitchedCoefficient (exteriorPrincipal eL C₀.principal) (TimedCoefficients.principal Λ Jc)
    (exteriorPrincipal eR C₁.principal)
  let F := stitchedCoefficient (exteriorZeroth eL C₀.zerothResidual) (TimedCoefficients.zeroth Λ Jc)
    (exteriorZeroth eR C₁.zerothResidual)
  let O : Set Whole := (univ : Set (ℝ × ℝ)) ×ˢ C₀.U ×ˢ
    ((fun x : TimedJet ↦ x.2.1) ⁻¹' N.features) ×ˢ C₁.U
  let βold (p : Q.neighborhood) : Point →ᵇ Whole :=
    stitchedCoefficientBackground (X := Jets) (Z := TimedJet) (Y := Jets)
      (shiftedCoefficientBackground (X := Jets) C₀.background (n p)) (m p)
      (shiftedCoefficientBackground (X := Jets) C₁.background (-(n p)))
  obtain ⟨hO,hJ,hF,_,_,hLip⟩ := exists_retained_stitched_uniformFibreLipschitz C₀ C₁ ψ eL eR N
    hChart hρ hρN hRad₀ hRad₁ K trim hK hKF hKmem
  obtain ⟨β,hβ,hβOld,hβDomain⟩ :=
    exists_continuous_cylindrical_retainedExactBackground C₀ C₁ ψ eL eR B n hn
      m offset M₀ U E₀ D hPack uSmooth vSmooth hrL hrR read₀ read₁ frame₀ frame₁
  have hβRead (p : Q.neighborhood) : EqOn (β p) (βold p) openStrip :=
    fun z hz ↦ hβOld p (show z ∈ closedStrip from
      Ioo_subset_Icc_self (show z.2 ∈ Ioo (0 : ℝ) 1 from hz))
  have hβMem (p : Q.neighborhood) : β p ∈ boundedCompositionDomain O :=
    hβDomain p O (hLip (n p) (hLen p) (m p) (hPack p).2.2.2.1).1
  have hSymbol : Continuous M₀ := continuous_cylindrical_retainedSymbol_of_exactBackground
    C₀ C₁ ψ eL eR B n hρ m offset M₀ U E₀ D hPack O hO hJ hF β hβRead hβ hβMem
  let _ : FiniteDimensional ℝ (E →L[ℝ] W) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feat) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ (Point →L[ℝ] PairFeature) := ContinuousLinearMap.finiteDimensional
  let _ : ProperSpace Whole := FiniteDimensional.proper ℝ Whole
  let f : Whole → E := fun b ↦ F (b,0)
  have hf : ContDiffOn ℝ ∞ f O :=
    hF.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun b hb ↦ ⟨hb,mem_ball_self hρ⟩)
  have hOff : Continuous offset :=
    continuous_cylindrical_retainedOffset_of_exactBackground C₀ C₁ ψ eL eR B n m offset M₀
      U E₀ D hPack O hO f hf β hβ hβMem (fun p z hz _ ↦ by
        change F (β p z,0) = _
        rw [hβRead p hz]
        exact ((hPack p).2.2.2.2.2.2.2.2.2.2.2.2 z hz 0
          (mem_ball_self (U p).radius_pos)).2)
  let phase (p : Q.neighborhood) := cylindricalPhysicalPhase (planes := P (n p)) KL KR hδ (n p) eL eR
  have hD (p : Q.neighborhood) : D p = stripJetOperator δ (P (n p)) 4 (M₀ p) :=
    (hPack p).2.2.2.2.2.2.2.2.2.2.1
  have hAug : Continuous (fun p ↦ ((D p).prod (phase p)).comp
      ((Q.gauge p).sourceEquiv δ hδ 4).toContinuousLinearMap) := by
    have hc := cylindrical_forward_continuous_transportedAugmented Q hδ n hn M₀ hSymbol KL KR eL eR
    refine hc.congr (fun p ↦ ?_)
    rw [hD p]
  have hNear := eventually_cylindrical_sourceGauge_norms Q hδ
  obtain ⟨W₀,hWN,hW,hw⟩ := mem_nhds_iff.mp hNear
  have hRad (p : Q.neighborhood) : (U p).radius = ρ := (hPack p).1
  have hCommon (p : Q.neighborhood) (hp : p ∈ W₀) (w : Dom (len a₀))
      (hw : w ∈ ball (0 : Dom (len a₀)) r) :
      (Q.gauge p).sourceEquiv δ hδ 4 w ∈ (U p).region ∧ ‖valueReader Q (U q) p w‖ < ρ :=
    cylindrical_commonBall_region_and_value Q hδ (U q) p (U p) hV (hVal q) (hVal p)
      (hRad p) hValueSmall (hWN hp).1 (hWN hp).2.2 w (ball_subset_closedBall hw)
  have hEquation : ContinuousOn (fun p : Q.neighborhood × Dom (len a₀) ↦
      E₀ p.1 ((Q.gauge p.1).sourceEquiv δ hδ 4 p.2)) (W₀ ×ˢ ball (0 : Dom (len a₀)) r) :=
    continuousOn_cylindrical_retainedEquation_of_exactBackground C₀ C₁ ψ eL eR B len hδ Q (U q) hρ
      m offset M₀ U E₀ D hPack O hO W₀ (ball 0 r) (fun p ↦ (U p).zero_mem_region) hOff hJ hF
      β hβRead hβ hβMem (fun p hp w hw ↦ (hCommon p hp w hw).2)
      (fun p hp w hw ↦ (hCommon p hp w hw).1)
  let x₀ (p : Q.neighborhood) := ((Q.gauge p).sourceEquiv δ hδ 4).symm (x p)
  have hX₀ : ContinuousAt x₀ q :=
    continuousAt_cylindrical_same_selectedCorrection_in_sourceGauge Q hδ E₀ D phase Sq x hM hC hr
      hR hSmall hSq hRange hNormSq (fun p ↦ (hCorrect p).2) hQuad hPhase hAug W₀ hW hw hEquation
  have hxRead (p : Q.neighborhood) : (Q.gauge p).sourceEquiv δ hδ 4 (x₀ p) = x p :=
    ((Q.gauge p).sourceEquiv δ hδ 4).apply_symm_apply _
  have hxRegion (p : Q.neighborhood) : (Q.gauge p).sourceEquiv δ hδ 4 (x₀ p) ∈ (U p).region := by
    rw [hxRead p]
    exact (hCorrect p).1
  have hMap := DirectSplice.continuousAt_cylindrical_originalPhysicalMaps_of_gauge ψ S T eL eR
    Q hδ (U q) n U x₀ q hX₀ hRad (hxRegion q) (Eventually.of_forall hxRegion)
    (fun p ↦ (hPack p).2.1) hCpt
  exact hMap.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ congrArg (fun z : Dom (n p) ↦ (U p).map z) (hxRead p).symm)

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.continuousAt_cylindrical_retained_exactPacket_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.continuousAt_cylindrical_retained_exactPacket_map
