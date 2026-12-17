module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRotationChartTrace
public import JainFirst.Floer.V4.PairExistence.RoundGraphRotationTransitionBounds
public import JainFirst.Floer.V4.PairExistence.RoundGraphRotationFrameField
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialZerothEnd
public import JainFirst.Native.StripAnalysis.FrameTransport
public import JainFirst.Native.StripAnalysis.VariablePrincipalFredholm
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Floer.Strip

/-!
# Actual local Fredholm comparison on a normalized graph end

The adapted chart gives the constant reference planes. Its local frame is
transported to the original spatial tube by the genuine rotation/chart
transition. The displacement derivative has the exact same rate in this frame.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 125000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "v" => heightGraphStripStraightenedMap G X Y φ u
local notation "A₀" => roundGraphHeightPairData G φ X Y
local notation "J₀" => potentialProductStructure D
local notation "L" X => V2.decoratedLabels G X
local notation "Q" z => (stripParameter (z : Point).1, chordParameter (z : Point).2)
local notation "side" b => (ite (b = true) chordFinish chordStart)
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)

private theorem exists_eventual_tail_radius (positive : Bool) {predicate : ℝ → Prop}
    (h : ∀ᶠ s in tail positive, predicate s) :
    ∃ R ≥ (0 : ℝ), ∀ s : ℝ, (if positive then R < s else s < -R) → predicate s := by
  cases positive
  · obtain ⟨r, hr⟩ := eventually_atBot.mp h
    refine ⟨max 0 (-r), le_max_left _ _, fun s hs ↦ hr s ?_⟩
    change s < -(max 0 (-r)) at hs
    linarith [le_max_right 0 (-r)]
  · obtain ⟨r, hr⟩ := eventually_atTop.mp h
    refine ⟨max 0 r, le_max_left _ _, fun s hs ↦ hr s ?_⟩
    exact (le_max_right 0 r).trans (le_of_lt hs)

/-- Both trace planes, the principal symbol and the true derivative of the
nonlinear zeroth-order term are controlled at the chosen strip end. -/
theorem exists_roundGraphSpatial_endFrame
    (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate v d) (T.coords d).matrix)
    {δ : ℝ} (S : SpatialStripTube Iₛ (M := P) δ (roundGraphSpatialPlanes G φ u T))
    (hK : S.compactTube = roundGraphSpatialCompactTube G φ u T)
    (A : StripData (I := Iₛ) (sphereProductForm D)) (hH : A.hamiltonian = (A₀).hamiltonian)
    (positive : Bool) {a : P} (ha : ∀ t, v (side positive, t) = a)
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) P Fibre ∞) (haψ : a ∈ ψ.source) (ha₀ : ψ a = 0)
    (c : StripTransverseModel Fibre)
    (h₀ : ψ.toOpenPartialHomeomorph.IsImage (L X) c.lowerPlane)
    (h₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow A₀ 0 1 ⁻¹' L Y) c.upperPlane)
    (hc : (J₀).chartPushforward ψ.toOpenPartialHomeomorph 0 = c.principal 0)
    {κ C : ℝ} (hκ : 0 < κ) (hC : 0 < C)
    (hProfile : ∀ᶠ s in tail positive, ∀ t ∈ Width, stripMap v (s, t) ∈ ψ.source ∧
        ‖ψ (stripMap v (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ stripMap v) closedStrip (s, t)‖ ≤
          C * Real.exp (-κ * |s|))
    {W : Set (ℝ × P)} (hW : IsOpen W)
    (hRound : ∀ p ∈ W, A.complexStructure.tangentEndomorphism p = (J₀).toEndomorphism p.2)
    (hFrozen : ∀ᶠ s in tail positive, ∀ t ∈ Width, (t, S.tube ((s, t), 0)) ∈ W)
    (hZero : ∀ z ∈ openStrip, S.pairZerothResidualInFrame A z 0 = 0)
    (background : Point →ᵇ RoundGraphSpatialJetFeatures E)
    (hJet : ∀ z ∈ closedStrip, background z = roundGraphSpatialJetAt G φ u T z) :
    ∃ R ≥ (0 : ℝ), ∃ F : StripTransverseLocalFrame (roundGraphSpatialPlanes G φ u T)
        (stripAlmostComplexPrincipal (roundGraphSpatialCentreComplex G φ u T A)) κ,
      F.model = c ∧
      {z : Point | if positive then R < z.1 else z.1 < -R} ⊆ F.region ∧
      ∃ B ≥ (0 : ℝ), ∀ z ∈ F.region ∩ openStrip,
        ‖fderiv ℝ (fun x : Fibre ↦ roundGraphSpatialZerothResidual G φ u A.complexStructure
          (background z, x)) 0‖ ≤ B * Real.exp (-κ * |z.1|) := by
  let ρ (s : ℝ) := Real.exp (-κ * |s|)
  have habs : Tendsto (fun s : ℝ ↦ |s|) (tail positive) atTop := by
    cases positive
    · exact tendsto_abs_atBot_atTop
    · exact tendsto_abs_atTop_atTop
  have hρ : Tendsto ρ (tail positive) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (habs.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))
  have hρn (s : ℝ) : 0 ≤ ρ s := Real.exp_nonneg _
  have hρ₁ (s : ℝ) : ρ s ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) (abs_nonneg s))
  let J := stripEndChartPrincipal J₀ ψ (stripMap v)
  let Z := stripEndChartZerothOrder J₀ ψ (stripMap v)
  let K := roundGraphRotationChartField G φ u T ψ
  let H := fun z : Point ↦ (K z).inverse
  let K₀ := roundGraphRotationChartTransition G φ u ψ
    (roundGraphRotationChartParameter G φ u T (side positive, stripTransportMidpoint))
  let hSmooth := heightGraphStripStraightenedMap_smooth G X Y φ u
  obtain ⟨B, hB, hJTail⟩ := exists_stripEndChart_coefficientDecay_of_C1 c J₀ ψ
    (ha₀ ▸ ψ.map_source haψ) hc hSmooth ρ hρ hC hProfile
  obtain ⟨M, hM, hKTail⟩ := exists_roundGraphRotationChartTransition_end_C1 G φ u T hCert
    positive ha ψ haψ ψ haψ ha₀ hρ (Eventually.of_forall hρn) hC hProfile
  have hKTail' : ∀ᶠ s in tail positive, ∀ t ∈ Width,
      ‖K (s, t) - K₀‖ + ‖fderivWithin ℝ K closedStrip (s, t)‖ +
        ‖H (s, t) - K₀.inverse‖ + ‖fderivWithin ℝ H closedStrip (s, t)‖ ≤ M * ρ s := hKTail
  have hTail : ∀ᶠ s in tail positive, ∀ t ∈ Width,
      (stripMap v (s, t) ∈ ψ.source ∧ ‖J (s, t) - c.principal (s, t)‖ +
        ‖fderivWithin ℝ J closedStrip (s, t)‖ + ‖Z (s, t)‖ ≤ B * ρ s) ∧
      (‖K (s, t) - K₀‖ + ‖fderivWithin ℝ K closedStrip (s, t)‖ +
        ‖H (s, t) - K₀.inverse‖ + ‖fderivWithin ℝ H closedStrip (s, t)‖ ≤ M * ρ s) ∧
      (t, S.tube ((s, t), 0)) ∈ W := by
    filter_upwards [hJTail, hKTail', hFrozen] with s hs hr hw t ht
    exact ⟨hs t ht, hr t ht, hw t ht⟩
  obtain ⟨R, hR, hTail⟩ := exists_eventual_tail_radius positive hTail
  let U : Set Point := {z | if positive then R < z.1 else z.1 < -R}
  have hU : IsOpen U := by
    cases positive
    · exact isOpen_Iio.preimage continuous_fst
    · exact isOpen_Ioi.preimage continuous_fst
  have hBound (z : Point) (hz : z ∈ U ∩ closedStrip) :
      stripMap v z ∈ ψ.source ∧
      ‖J z - c.principal z‖ + ‖fderivWithin ℝ J closedStrip z‖ + ‖Z z‖ ≤ B * ρ z.1 :=
    (hTail z.1 hz.1 z.2 hz.2).1
  obtain ⟨R', hR', F, hModel, hRegion, hF⟩ :=
    exists_geometric_stripEndFrame_on_region c J₀ ψ hSmooth hU hκ hB.le hBound
  have hUF : F.region ⊆ U := fun z hz ↦ by rw [hRegion] at hz; exact hz.1
  have hSource (z : Point) (hz : z ∈ F.region ∩ closedStrip) : stripMap v z ∈ ψ.source :=
    (hF z hz).1
  have hTransition := roundGraphRotationChartField_smooth G φ u T ψ hSource
  have hInv (z : Point) (hz : z ∈ F.region ∩ closedStrip) :
      LeftInverse (H z) (K z) ∧ RightInverse (H z) (K z) :=
    roundGraphRotationChartField_inverse G φ u T ψ (hSource z hz)
  have hPhysical (z : Point) : S.tube (z, 0) = u.map (Q z) := by
    have h := (S.compactTube_pullback z (0 : Fibre)).symm
    change S.tube (z, 0) = S.compactTube (Q z, 0) at h
    rw [h, hK, roundGraphSpatialCompactTube_zero]
  have hPrincip (z : Point) (hz : z ∈ F.region ∩ closedStrip) (a : Fibre) :
      J z (K z a) = K z (stripAlmostComplexPrincipal (roundGraphSpatialCentreComplex G φ u T A) z a) := by
    have h := (hTail z.1 (hUF hz.1) z.2 hz.2).2.2
    rw [hPhysical z] at h
    exact roundGraphRotationChartField_intertwines G φ u T ψ A hH hz.2 (hSource z hz) (hRound _ h) a
  let P₀ := roundGraphSpatialPlanes G φ u T
  have hPlane (b : Bool) (s : ℝ) (hs : (s, if b then 1 else 0) ∈ F.region) :
      (P₀ b s).map (K (s, if b then 1 else 0)).toLinearMap = c.planes b s := by
    cases b
    · have hParam : chordParameter 0 = chordStart := projIcc_of_mem _ chordStart.property
      have hq : v (stripParameter s, chordStart) ∈ ψ.source := by
        have h := hSource (s, 0) ⟨hs, show (0 : ℝ) ∈ Width from ⟨le_rfl, zero_le_one⟩⟩
        simpa only [stripMap, hParam] using h
      change (P₀ false s).map (roundGraphRotationChartTransition G φ u ψ
        (roundGraphRotationChartParameter G φ u T (stripParameter s, chordParameter 0))).toLinearMap = c.lowerPlane
      rw [hParam]
      exact roundGraphRotationChartTransition_maps_planes G φ u T ψ h₀ h₁ false s hq
    · have hParam : chordParameter 1 = chordFinish := projIcc_of_mem _ chordFinish.property
      have hq : v (stripParameter s, chordFinish) ∈ ψ.source := by
        have h := hSource (s, 1) ⟨hs, show (1 : ℝ) ∈ Width from ⟨zero_le_one, le_rfl⟩⟩
        simpa only [stripMap, hParam] using h
      change (P₀ true s).map (roundGraphRotationChartTransition G φ u ψ
        (roundGraphRotationChartParameter G φ u T (stripParameter s, chordParameter 1))).toLinearMap = c.upperPlane
      rw [hParam]
      exact roundGraphRotationChartTransition_maps_planes G φ u T ψ h₀ h₁ true s hq
  have hMaps (b : Bool) (s : ℝ) (hs : (s, if b then 1 else 0) ∈ F.region) :
      MapsTo (K (s, if b then 1 else 0)) (P₀ b s) (c.planes b s) ∧
      MapsTo (H (s, if b then 1 else 0)) (c.planes b s) (P₀ b s) := by
    let w : Point := (s, if b then 1 else 0)
    have hw : w ∈ closedStrip := by
      change (if b then (1 : ℝ) else 0) ∈ Width
      cases b
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
    have hmap := hPlane b s hs
    refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · have ha' : K w a ∈ (P₀ b s).map (K w).toLinearMap := Submodule.mem_map.2 ⟨a, ha, rfl⟩
      exact hmap ▸ ha'
    · obtain ⟨a', ha', hEq⟩ := Submodule.mem_map.1 (hmap.symm ▸ ha)
      change H w a ∈ P₀ b s
      have hEq' : K w a' = a := hEq
      rw [← hEq', (hInv w ⟨hs, hw⟩).1 a']
      exact ha'
  let N := M + max ‖K₀‖ ‖K₀.inverse‖
  have hN : 0 ≤ N := by positivity
  have hKB (z : Point) (hz : z ∈ F.region ∩ openStrip) : ‖K z‖ ≤ N ∧ ‖H z‖ ≤ N := by
    have h := (hTail z.1 (hUF hz.1) z.2 (Ioo_subset_Icc_self hz.2)).2.1
    change ‖K z - K₀‖ + ‖fderivWithin ℝ K closedStrip z‖ +
      ‖H z - K₀.inverse‖ + ‖fderivWithin ℝ H closedStrip z‖ ≤ M * ρ z.1 at h
    have hle := mul_le_of_le_one_right hM.le (hρ₁ z.1)
    refine ⟨(norm_le_norm_sub_add (K z) K₀).trans ?_, (norm_le_norm_sub_add (H z) K₀.inverse).trans ?_⟩
    · dsimp only [N]
      linarith only [h, hle, le_max_left ‖K₀‖ ‖K₀.inverse‖, norm_nonneg (H z - K₀.inverse),
        norm_nonneg (fderivWithin ℝ K closedStrip z), norm_nonneg (fderivWithin ℝ H closedStrip z)]
    · dsimp only [N]
      linarith only [h, hle, le_max_right ‖K₀‖ ‖K₀.inverse‖, norm_nonneg (K z - K₀),
        norm_nonneg (fderivWithin ℝ K closedStrip z), norm_nonneg (fderivWithin ℝ H closedStrip z)]
  have hKD (z : Point) (hz : z ∈ F.region ∩ openStrip) :
      ‖fderiv ℝ K z‖ ≤ M * ρ z.1 ∧ ‖fderiv ℝ H z‖ ≤ M * ρ z.1 := by
    have h := (hTail z.1 (hUF hz.1) z.2 (Ioo_subset_Icc_self hz.2)).2.1
    have hn := stripClosed_mem_nhds hz.2
    change ‖K z - K₀‖ + ‖fderivWithin ℝ K closedStrip z‖ +
      ‖H z - K₀.inverse‖ + ‖fderivWithin ℝ H closedStrip z‖ ≤ M * ρ z.1 at h
    rw [fderivWithin_of_mem_nhds hn, fderivWithin_of_mem_nhds hn] at h
    constructor <;> linarith only [h, norm_nonneg (K z - K₀), norm_nonneg (H z - K₀.inverse),
      norm_nonneg (fderiv ℝ K z), norm_nonneg (fderiv ℝ H z)]
  have hGPlane (s : ℝ) :
      ((s, 0) ∈ F.region → MapsTo (K (s, 0)) (P₀ false s) (c.planes false s)) ∧
      ((s, 1) ∈ F.region → MapsTo (K (s, 1)) (P₀ true s) (c.planes true s)) :=
    ⟨fun hs ↦ (hMaps false s hs).1, fun hs ↦ (hMaps true s hs).1⟩
  have hHPlane (s : ℝ) :
      ((s, 0) ∈ F.region → MapsTo (H (s, 0)) (c.planes false s) (P₀ false s)) ∧
      ((s, 1) ∈ F.region → MapsTo (H (s, 1)) (c.planes true s) (P₀ true s)) :=
    ⟨fun hs ↦ (hMaps false s hs).2, fun hs ↦ (hMaps true s hs).2⟩
  obtain ⟨F', hF'M, hF'R, _, _⟩ := F.exists_transport K H hTransition.1 hTransition.2 hInv hPrincip
    hGPlane hHPlane hN hM.le hKB hKD
  let r := max R R'
  refine ⟨r, hR.trans (le_max_left _ _), F', hF'M.trans hModel, ?_, ?_⟩
  · intro z hz
    rw [hF'R, hRegion]
    have hl : R ≤ r := le_max_left _ _
    have hr : R' ≤ r := le_max_right _ _
    cases positive
    · change z.1 < -r at hz
      have hz₀ : z.1 < 0 := by linarith [hR.trans hl]
      exact ⟨by change z.1 < -R; linarith, by change R' < |z.1|; rw [abs_of_neg hz₀]; linarith⟩
    · change r < z.1 at hz
      exact ⟨hl.trans_lt hz, hr.trans_lt (hz.trans_le (le_abs_self _))⟩
  let Jb := ‖c.principal 0‖ + B
  refine ⟨N * (N + 1 + Jb) * (B + M), by positivity, fun z hz ↦ ?_⟩
  rw [hF'R] at hz
  have hcZ : z ∈ F.region ∩ closedStrip := ⟨hz.1, Ioo_subset_Icc_self hz.2⟩
  have h := hBound z ⟨hUF hz.1, hcZ.2⟩
  have hJB : ‖J z‖ ≤ Jb := by
    have hsmall := h.2.trans (mul_le_of_le_one_right hB.le (hρ₁ z.1))
    have hb : ‖J z - c.principal z‖ ≤ B := by
      linarith only [hsmall, norm_nonneg (fderivWithin ℝ J closedStrip z), norm_nonneg (Z z)]
    calc
      ‖J z‖ ≤ ‖J z - c.principal z‖ + ‖c.principal z‖ := norm_le_norm_sub_add _ _
      _ ≤ B + ‖c.principal z‖ := add_le_add hb le_rfl
      _ = Jb := add_comm _ _
  have hZ' := add_le_add (hF z hcZ).2 (hKD z hz).1
  rw [← add_mul] at hZ'
  have hWz := (hTail z.1 (hUF hz.1) z.2 hcZ.2).2.2
  rw [fderiv_roundGraphSpatialZerothResidual_eq_endChart G φ u T S hK A hH ψ F.regionOpen
    (fun w hw ↦ hSource w ⟨hw.1, Ioo_subset_Icc_self hw.2⟩) hW hRound hz hWz (hZero z hz.2) (hJet z hcZ.2)]
  exact norm_stripPullbackZerothOrder_le_expDecay K H J Z z
    (hKB z hz).1 (hKB z hz).2 hJB hZ'

end JainFirst.Floer.V4

