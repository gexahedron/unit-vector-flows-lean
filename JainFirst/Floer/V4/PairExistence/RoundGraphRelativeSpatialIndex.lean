module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeNormalizedEndC1
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeSpatialSectionChart
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialEndFrame
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialTraceSpan
public import JainFirst.Floer.V4.PairExistence.SpatialStripSectionIndex
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialRoundPrincipal
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCompactPrincipal
public import JainFirst.Native.StripAnalysis.LocalFrameRestriction
import all JainFirst.Native.StripAnalysis.PrincipalHomotopy
import all JainFirst.Native.SliceStationaryStrips
public import JainFirst.Floer.V4.PairExistence.StripChordGraphTails
public import JainFirst.Native.StripAnalysis.TwoEndDecay
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSectionChart
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain
import all JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Floer.Strip

/-!
# Same-domain index reduction for actual relative graph strip sections

The common weight interval is chosen before the relative compatible pair.
The actual nonlinear section, tube, transport and moving trace planes are
retained. Its integer Fredholm index is reduced to the fixed round principal
operator on that same completed domain. This does not yet compute that index.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal continuous_stripParameter)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 125000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "J₀" => potentialProductStructure D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "L" X => V2.decoratedLabels G X
local notation "B" X => NativeInterface.V2.graphBranes G φ (V2.decoration X)
local notation "pair₀" => roundGraphHeightPairData G φ
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem strip_slice_norm_le_of_open {Z : Type} [NormedAddCommGroup Z]
    {K : Point → Z} (hK : ContinuousOn K closedStrip) {s C : ℝ}
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, ‖K (s, t)‖ ≤ C) :
    ∀ t ∈ Width, ‖K (s, t)‖ ≤ C := by
  intro t ht
  have hc : ContinuousOn (fun t : ℝ ↦ ‖K (s, t)‖) Width :=
    (hK.norm.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hw ↦ hw))
  have ht' : t ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
  exact ContinuousWithinAt.closure_le ht' ((hc t ht).mono Ioo_subset_Icc_self) continuousWithinAt_const h

/-- The actual graph section and its round principal operator on the identical
weighted moving-plane domain are Fredholm with equal index. The weight
interval is uniform before choosing the admissible relative structure. -/
theorem exists_roundGraphRelativePair_uniform_index_spatialSectionCharts_with_round_fredholm :
    ∃ ε > (0 : ℝ), ∀
      (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) σ)
      (_ : ∀ X Y : Option V2.Label, (pair X Y).hamiltonian = (pair₀ X Y).hamiltonian)
      (_ : RoundGraphChordGraphNeighborhoods G pair)
      (X Y : Option V2.Label)
      (input output : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y))
      (u : Strip (pair X Y) input output) (δ : ℝ), 0 < δ → δ < ε →
      let u₀ := HeightGraphStripMap.ofStrip G X Y u
      let w := heightGraphStripStraightenedMap G X Y φ u₀
      ∃ T : StripProductTransport w,
        (∀ d, SphereStripCertifiedTails (stripSphereCoordinate w d) (T.coords d).matrix) ∧
        ∃ b : Point →ᵇ Jets,
          (∀ z ∈ closedStrip, b z = roundGraphSpatialJetAt G φ u₀ T z) ∧
          let planes := roundGraphSpatialPlanes G φ u₀ T
          let A := pair X Y
          let g := roundGraphSpatialPrincipal G φ u₀ A.complexStructure
          let f := roundGraphSpatialZerothResidual G φ u₀ A.complexStructure
          ∃ (S : SpatialStripTube Iₛ (M := P) δ planes) (U : Set Jets) (hU : IsOpen U)
            (hG : ContDiffOn ℝ ∞ g (U ×ˢ ball (0 : Fibre) S.radius))
            (hF : ContDiffOn ℝ ∞ f (U ×ˢ ball (0 : Fibre) S.radius)),
            b ∈ boundedCompositionDomain U ∧
            S.compactTube = roundGraphSpatialCompactTube G φ u₀ T ∧ S.map 0 = u.map ∧
            (∀ (x : StripW1p δ planes 4) (t : ChordInterval),
              S.map x (chordStart, t) = u.map (chordStart, t) ∧
                S.map x (chordFinish, t) = u.map (chordFinish, t)) ∧
            let c := S.spatialSectionChart b U hU g f hG hF A input output
            c.SectionRealized A input output (B X) (B Y) ∧
            HasFDerivAt c.sectionMap (S.spatialLinearization b U hU g f hG hF) 0 ∧
            (S.spatialLinearization b U hU g f hG hF).IsFredholm ∧
            (S.spatialLinearization b U hU g f hG hF).index =
              (stripConstantPrincipal (StripProductTransport.modelStructure (u := w)) δ planes 4).index ∧
            (stripConstantPrincipal (StripProductTransport.modelStructure (u := w)) δ planes 4).IsFredholm := by
  obtain ⟨ε, hε, hEnd⟩ := exists_roundGraphRelativePair_uniform_normalizedEndC1 G φ
  refine ⟨ε, hε, fun pair hH hRound X Y input output u δ hδ hδε ↦ ?_⟩
  obtain ⟨γ, hγ, hRef⟩ := hEnd pair hH hRound
  obtain ⟨T, hCert, b, hJet, hSection⟩ :=
    exists_roundGraphRelativePair_spatialSectionCharts G φ pair hH hRound X Y input output u δ hδ
  let u₀ := HeightGraphStripMap.ofStrip G X Y u
  let w := heightGraphStripStraightenedMap G X Y φ u₀
  let planes := roundGraphSpatialPlanes G φ u₀ T
  let A := pair X Y
  let g := roundGraphSpatialPrincipal G φ u₀ A.complexStructure
  let f := roundGraphSpatialZerothResidual G φ u₀ A.complexStructure
  obtain ⟨S, U, hU, hG, hF, hBg, hTube, hMap, hEndMap, hRealized, hFD⟩ := hSection
  refine ⟨T, hCert, b, hJet, S, U, hU, hG, hF, hBg, hTube, hMap, hEndMap, hRealized, hFD, ?_⟩
  let κ := γ / 2
  have hκ : 0 < κ := half_pos hγ
  have hκγ : κ < γ := half_lt_self hγ
  let J := roundGraphSpatialCentreComplex G φ u₀ T A
  let Jref := roundGraphSpatialReferenceComplex G φ u₀ T
  let K := fun z : Point ↦ fderiv ℝ (fun x : Fibre ↦ f (b z, x)) 0
  have hZero (z : Point) (hz : z ∈ openStrip) : S.pairZerothResidualInFrame A z 0 = 0 :=
    S.pairZerothResidualInFrame_eq_zero_of_strip A u hMap hz
  have hCentre (z : Point) : S.tube (z, 0) = stripMap u.map z := by
    have h := (S.compactTube_pullback z (0 : Fibre)).symm
    let q : ChordInterval × ChordInterval := (stripParameter z.1, chordParameter z.2)
    calc
      S.tube (z, 0) = S.compactTube (q, 0) := h
      _ = roundGraphSpatialCompactTube G φ u₀ T (q, 0) :=
        congrArg (fun f ↦ f (q, 0)) hTube
      _ = u₀.map q := roundGraphSpatialCompactTube_zero G φ u₀ T q
      _ = stripMap u.map z := rfl
  have hLocal (positive : Bool) :
      ∃ R ≥ (0 : ℝ), ∃ F : StripTransverseLocalFrame planes (fun _ ↦ Jref.toLinearMap.toContinuousLinearMap) κ,
        {z : Point | if positive then R < z.1 else z.1 < -R} ⊆ F.region ∧
        (stripConstantPrincipal (F.model.principal 0) δ F.model.planes 4).IsInvertible ∧
        (∀ z ∈ F.region ∩ closedStrip, J z = Jref) ∧
        ∃ C ≥ (0 : ℝ), ∀ z ∈ F.region ∩ openStrip, ‖K z‖ ≤ C * Real.exp (-κ * |z.1|) := by
    obtain ⟨ψ, hψ, c, hzero, ha, h₀, h₁, hc, hInv, hDecay⟩ := hRef X Y input output u positive
    obtain ⟨C, hC, hProfile⟩ := hDecay κ hκ hκγ
    let a := if positive then input else output
    have hRound' := hRound
    unfold RoundGraphChordGraphNeighborhoods at hRound'
    obtain ⟨W, hW, hChord, hRoundW⟩ := hRound' X Y a
    have hChord' : ∀ t ∈ Width, (t, (if !positive then output else input).val (chordParameter t)) ∈ W := by
      cases positive
      · exact hChord
      · exact hChord
    obtain ⟨r, _, hEndW⟩ := u.exists_endGraph_mapsTo_of_isOpen (!positive) isCompact_Icc hW hChord'
    have hSideW : ∀ᶠ s in tail positive, if !positive then s ≤ -r else r ≤ s := by
      cases positive
      · exact eventually_le_atBot (-r)
      · exact eventually_ge_atTop r
    have hFrozen : ∀ᶠ s in tail positive, ∀ t ∈ Width, (t, S.tube ((s, t), 0)) ∈ W := by
      filter_upwards [hSideW] with s hs t ht
      rw [hCentre]
      exact hEndW s t ht hs
    obtain ⟨R, hR, F, hModel, hCoverage, hK⟩ := exists_roundGraphSpatial_endFrame G φ u₀ T hCert
      S hTube A (hH X Y) positive ha ψ hψ hzero c h₀ h₁ hc hκ hC hProfile hW hRoundW
      hFrozen hZero b hJet
    let R' := max R r
    let U' : Set Point := {z | if positive then R' < z.1 else z.1 < -R'}
    have hU' : IsOpen U' := by
      cases positive
      · exact isOpen_Iio.preimage continuous_fst
      · exact isOpen_Ioi.preimage continuous_fst
    have hUF : U' ⊆ F.region := by
      intro z hz
      apply hCoverage
      cases positive
      · exact lt_of_lt_of_le hz (neg_le_neg (le_max_left R r))
      · exact lt_of_le_of_lt (le_max_left R r) hz
    have hSide (z : Point) (hz : z ∈ U') :
        if !positive then z.1 ≤ -r else r ≤ z.1 := by
      cases positive
      · exact (le_of_lt hz).trans (neg_le_neg (le_max_right R r))
      · exact (le_max_right R r).trans (le_of_lt hz)
    have hFixed (z : Point) (hz : z ∈ U' ∩ closedStrip) : J z = Jref := by
      have hw : (z.2, S.tube (z, 0)) ∈ W := by
        rw [hCentre]
        exact hEndW z.1 z.2 hz.2 (hSide z hz.1)
      have hr := hRoundW (z.2, S.tube (z, 0)) hw
      rw [hCentre] at hr
      apply AlmostComplexStructure.isEmbedding_toContinuousLinearMap.injective
      exact (roundGraphSpatialCentrePrincipal_eq_model_of_round G φ u₀ T A z hr).trans
        (roundGraphSpatialReferenceComplex_matrix G φ u₀ T).symm
    let F' := F.restrict U' hU' hUF
    let Fround := F'.congrPrincipal (fun z hz ↦
      congrArg (fun a : AlmostComplexStructure Fibre ↦ a.toLinearMap.toContinuousLinearMap)
        (hFixed z hz).symm)
    refine ⟨R', hR.trans (le_max_left R r), Fround, fun _ hz ↦ hz, ?_, hFixed, ?_⟩
    · change (stripConstantPrincipal (F.model.principal 0) δ F.model.planes 4).IsInvertible
      rw [hModel]
      exact hInv δ (by rwa [abs_of_nonneg hδ.le])
    · obtain ⟨C, hC, hd⟩ := hK
      exact ⟨C, hC, fun z hz ↦ hd z ⟨hUF hz.1, hz.2⟩⟩
  obtain ⟨R₀, hR₀, left, hLeft, hLeftInv, hLeftFixed, C₀, _, hK₀⟩ := hLocal false
  obtain ⟨R₁, _, right, hRight, hRightInv, hRightFixed, C₁, _, hK₁⟩ := hLocal true
  let R := max R₀ R₁
  have hR : 0 ≤ R := hR₀.trans (le_max_left _ _)
  have hLeft' : {z : Point | z.1 < -R} ⊆ left.region := by
    intro z hz
    apply hLeft
    change z.1 < -R at hz
    change z.1 < -R₀
    exact hz.trans_le (neg_le_neg (le_max_left _ _))
  have hRight' : {z : Point | R < z.1} ⊆ right.region := by
    intro z hz
    apply hRight
    change R < z.1 at hz
    change R₁ < z.1
    exact lt_of_le_of_lt (le_max_right _ _) hz
  have hK : Continuous K := by
    let q : Point → Jets × Fibre := fun z ↦ (b z, 0)
    have hq : Continuous q := b.continuous.prodMk continuous_const
    have hd : MapsTo q univ (U ×ˢ ball (0 : Fibre) S.radius) :=
      fun z _ ↦ ⟨hBg (subset_closure (mem_range_self z)), mem_ball_self S.radius_pos⟩
    have hC := continuousOn_univ.1 ((S.spatialHadamard_smooth U hU f hF).continuousOn.comp
      hq.continuousOn hd)
    refine hC.congr ?_
    intro z
    exact fiberHadamardFactor_zero f (b z)
  have hKdec : ∃ C ≥ (0 : ℝ), ∀ z ∈ closedStrip, ‖K z‖ ≤ C * Real.exp (-κ * |z.1|) := by
    apply exists_global_strip_expDecay_of_tailBounds K hK.continuousOn hκ.le (R := R) (C₀ := C₀) (C₁ := C₁)
    · intro z hz hs
      exact strip_slice_norm_le_of_open hK.continuousOn (fun t ht ↦ hK₀ (z.1, t) ⟨hLeft' hs, ht⟩) z.2 hz
    · intro z hz hs
      exact strip_slice_norm_le_of_open hK.continuousOn (fun t ht ↦ hK₁ (z.1, t) ⟨hRight' hs, ht⟩) z.2 hz
  obtain ⟨C, hC, hKd⟩ := hKdec
  let Ω := StripProductTransport.modelSymplecticForm w
  have hLag (q : Bool) (s : ℝ) : Ω.IsLagrangian (planes q s) :=
    roundGraphSpatialPlanes_isLagrangian G φ u₀ T q s
  have hJ : ContDiffOn ℝ ∞ (stripAlmostComplexPrincipal J) closedStrip :=
    contDiffOn_roundGraphSpatialCentrePrincipal G φ u₀ T A
  let Jcompact : C(ChordInterval × ChordInterval, AlmostComplexStructure Fibre) :=
    ⟨roundGraphSpatialCompactCentreComplex G φ u₀ T A,
      continuous_roundGraphSpatialCompactCentreComplex G φ u₀ T A⟩
  let q : C(Point, ChordInterval × ChordInterval) :=
    ⟨fun z ↦ (stripParameter z.1, chordParameter z.2),
      (continuous_stripParameter.comp continuous_fst).prodMk
        (continuous_projIcc.comp continuous_snd)⟩
  have hPull (z : Point) (hz : z ∈ closedStrip) : Jcompact (q z) = J z :=
    roundGraphSpatialCompactCentreComplex_pullback G φ u₀ T A z hz
  have hSmooth : ContDiffOn ℝ ∞
      (fun z ↦ (Jcompact (q z)).toLinearMap.toContinuousLinearMap) closedStrip :=
    hJ.congr (fun z hz ↦ congrArg
      (fun a : AlmostComplexStructure Fibre ↦ a.toLinearMap.toContinuousLinearMap) (hPull z hz))
  have hPrincipal (z : Point) (hz : z ∈ openStrip) :
      g (b z, 0) = (Jcompact (q z)).toLinearMap.toContinuousLinearMap := by
    rw [hPull z (Ioo_subset_Icc_self hz), hJet z (Ioo_subset_Icc_self hz)]
    exact roundGraphSpatialPrincipal_eq_centreComplex G φ u₀ T A z
      (Ioo_subset_Icc_self hz) _ _
  have hFixed (z : Point) (hz : z ∈ (left.region ∪ right.region) ∩ closedStrip) :
      Jcompact (q z) = Jref := by
    rw [hPull z hz.2]
    rcases hz.1 with hleft | hright
    · exact hLeftFixed z ⟨hleft, hz.2⟩
    · exact hRightFixed z ⟨hright, hz.2⟩
  have hIndex := S.spatialSection_fderiv_index_eq_round_of_compact_compatible_with_round_fredholm
    hδ.le b U hU g f hG hF hBg right.model Ω (planes false 0) (hLag false 0)
    Jref (roundGraphSpatialReferenceComplex_compatible G φ u₀ T)
    Jcompact (roundGraphSpatialCompactCentreComplex_compatible G φ u₀ T A) q hSmooth K hPrincipal
    (fun _ _ ↦ rfl) hκ ⟨C, hC, fun z hz ↦ hKd z (Ioo_subset_Icc_self hz)⟩
    R hR left right hLeft' hRight' hFixed hRightInv hLeftInv hRightInv (by
      intro side s _
      obtain ⟨n, e, hSmooth, hSpan⟩ := exists_roundGraphSpatialTraceSpan G φ u₀ T side
      exact ⟨Fin n, inferInstance, univ, isOpen_univ, mem_univ s, fun t i ↦ e i t,
        fun i ↦ (hSmooth i).contDiffOn, fun t _ ↦ hLag side t, fun t _ ↦ hSpan t⟩)
  rw [(S.spatialSection_hasFDerivAt_zero b U hU g f hG hF hBg).fderiv] at hIndex
  change (S.spatialLinearization b U hU g f hG hF).IsFredholm ∧
    (S.spatialLinearization b U hU g f hG hF).index =
      (stripConstantPrincipal Jref.toLinearMap.toContinuousLinearMap δ planes 4).index ∧
    (stripConstantPrincipal Jref.toLinearMap.toContinuousLinearMap δ planes 4).IsFredholm at hIndex
  rwa [roundGraphSpatialReferenceComplex_matrix] at hIndex

/-- The actual relative graph section has the index of its constant round
principal operator on the identical weighted moving-plane domain. The weight
interval is uniform before choosing the admissible relative structure. -/
theorem exists_roundGraphRelativePair_uniform_index_spatialSectionCharts :
    ∃ ε > (0 : ℝ), ∀
      (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) σ)
      (_ : ∀ X Y : Option V2.Label, (pair X Y).hamiltonian = (pair₀ X Y).hamiltonian)
      (_ : RoundGraphChordGraphNeighborhoods G pair)
      (X Y : Option V2.Label)
      (input output : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y))
      (u : Strip (pair X Y) input output) (δ : ℝ), 0 < δ → δ < ε →
      let u₀ := HeightGraphStripMap.ofStrip G X Y u
      let w := heightGraphStripStraightenedMap G X Y φ u₀
      ∃ T : StripProductTransport w,
        (∀ d, SphereStripCertifiedTails (stripSphereCoordinate w d) (T.coords d).matrix) ∧
        ∃ b : Point →ᵇ Jets,
          (∀ z ∈ closedStrip, b z = roundGraphSpatialJetAt G φ u₀ T z) ∧
          let planes := roundGraphSpatialPlanes G φ u₀ T
          let A := pair X Y
          let g := roundGraphSpatialPrincipal G φ u₀ A.complexStructure
          let f := roundGraphSpatialZerothResidual G φ u₀ A.complexStructure
          ∃ (S : SpatialStripTube Iₛ (M := P) δ planes) (U : Set Jets) (hU : IsOpen U)
            (hG : ContDiffOn ℝ ∞ g (U ×ˢ ball (0 : Fibre) S.radius))
            (hF : ContDiffOn ℝ ∞ f (U ×ˢ ball (0 : Fibre) S.radius)),
            b ∈ boundedCompositionDomain U ∧
            S.compactTube = roundGraphSpatialCompactTube G φ u₀ T ∧ S.map 0 = u.map ∧
            (∀ (x : StripW1p δ planes 4) (t : ChordInterval),
              S.map x (chordStart, t) = u.map (chordStart, t) ∧
                S.map x (chordFinish, t) = u.map (chordFinish, t)) ∧
            let c := S.spatialSectionChart b U hU g f hG hF A input output
            c.SectionRealized A input output (B X) (B Y) ∧
            HasFDerivAt c.sectionMap (S.spatialLinearization b U hU g f hG hF) 0 ∧
            (S.spatialLinearization b U hU g f hG hF).IsFredholm ∧
            (S.spatialLinearization b U hU g f hG hF).index =
              (stripConstantPrincipal (StripProductTransport.modelStructure (u := w)) δ planes 4).index := by
  obtain ⟨ε, hε, H⟩ := exists_roundGraphRelativePair_uniform_index_spatialSectionCharts_with_round_fredholm G φ
  refine ⟨ε, hε, ?_⟩
  intro pair hH hRound X Y input output u δ hδ hδε
  obtain ⟨T, hCert, b, hJet, S, U, hU, hG, hF, hBg, hTube, hMap, hEndMap, hRealized, hFD,
    hFred, hIndex, _⟩ := H pair hH hRound X Y input output u δ hδ hδε
  exact ⟨T, hCert, b, hJet, S, U, hU, hG, hF, hBg, hTube, hMap, hEndMap, hRealized, hFD,
    hFred, hIndex⟩

end JainFirst.Floer.V4

