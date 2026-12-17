module

public import JainFirst.Native.SpatialRelativeSection
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialParameterDerivative
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSectionChart
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSectionChart
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientIdentification
import all JainFirst.Floer.V4.PairExistence.SpatialStripGeometricSection
import all JainFirst.Native.BlockC2Geometry

/-!
# The actual joint weighted section for relative graph strip data

The full-state chart at the reference parameter is kept in the conclusion.
On an open neighborhood of its center the joint section is the weighted
geometric residual on the actual smooth core, with the same physical map,
frame and growing jet completion. Frozen endpoint neighborhoods remove the
support cutoff from the actual parameter derivative.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface NativeInterface.V2
open JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 4200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E Λ : Type} [Fintype V] [Fintype E] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "σ" => sphereProductForm D
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "B" Z => NativeInterface.V2.graphBranes G φ (V2.decoration Z)
local notation "L" Z => V2.decoratedLabels G Z
local notation "pair" => StripData (I := Iₛ) (M := P) σ

/-- The literal tangent action of a parameter direction on the held-fixed
physical transverse velocity, read in the center's actual tube frame. -/
def roundGraphRelativeParameterValue {δ : ℝ}
    {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube Iₛ (M := P) δ planes) (A : Λ → pair) (rParam : Λ) (a : Λ)
    (w : Point) : Fibre :=
  let y := S.tube (w, 0)
  let v := mfderiv 𝓘(ℝ, Point) Iₛ (fun z ↦ S.tube (z, 0)) w (0, 1) -
    chordVectorField (A rParam) w.2 y
  S.tube_frame w 0 (mem_ball_self S.radius_pos)
    (fderiv ℝ (fun param ↦ (show Fibre from (A param).complexStructure.tangentEndomorphism (w.2, y) v))
      rParam a)

/-- Construct the joint Banach-space section from a literal graph-strip
background and a jointly smooth family with unchanged height Hamiltonian.
Both native chord graphs lie in one open set where all parameters agree. -/
theorem exists_roundGraph_relativeJointSection_of_jetBackground
    (A : Λ → pair) (rParam : Λ)
    {input output : HamiltonianChord (I := Iₛ) (M := P) (A rParam) (L X) (L Y)}
    (v : Strip (I := Iₛ) (M := P) (A rParam) (L₀ := L X) (L₁ := L Y) input output)
    (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ
      (HeightGraphStripMap.ofStrip G X Y (P₀ := A rParam) v)))
    (hJ : JointStripComplexSmooth (fun param ↦ (A param).complexStructure))
    (hHeight : ∀ param, chordVectorField (A param) =
      fun _ ↦ (σ).hamiltonianVectorField (sphereProductHeight (roundGraphHeightAxes G φ X Y)))
    {N : Set (ℝ × P)} (hN : IsOpen N)
    (hEnd : ∀ (t : ChordInterval),
      ((t : ℝ), v.map (chordStart, t)) ∈ N ∧ ((t : ℝ), v.map (chordFinish, t)) ∈ N)
    (hFrozen : ∀ param q, q ∈ N →
      (A param).complexStructure.tangentEndomorphism q =
        (A rParam).complexStructure.tangentEndomorphism q)
    (δ : ℝ) (hδ : 0 < δ) (background : Point →ᵇ Jets)
    (hJet : ∀ w ∈ closedStrip, background w =
      roundGraphSpatialJetAt G φ (HeightGraphStripMap.ofStrip G X Y v) T w)
    (hCompact : closure (range background) ⊆
      Prod.fst ⁻¹' range (roundGraphSpatialFeatures G φ (HeightGraphStripMap.ofStrip G X Y v) T)) :
    let u := HeightGraphStripMap.ofStrip G X Y (P₀ := A rParam) v
    let planes := roundGraphSpatialPlanes G φ u T
    let W := StripW1p δ planes 4
    let Z := StripLp (E := Fibre) 4
    let g₀ := roundGraphSpatialPrincipal G φ u (A rParam).complexStructure
    let f₀ := roundGraphSpatialZerothResidual G φ u (A rParam).complexStructure
    ∃ (S : SpatialStripTube Iₛ (M := P) δ planes) (U : Set Jets) (hU : IsOpen U)
      (hg₀ : ContDiffOn ℝ ∞ g₀ (U ×ˢ ball (0 : Fibre) S.radius))
      (hf₀ : ContDiffOn ℝ ∞ f₀ (U ×ˢ ball (0 : Fibre) S.radius)),
      background ∈ boundedCompositionDomain U ∧
      S.compactTube = roundGraphSpatialCompactTube G φ u T ∧
      S.map 0 = v.map ∧
      U ×ˢ ball (0 : Fibre) S.radius ⊆
        roundGraphSpatialPrimary ⁻¹' roundGraphSpatialCoefficientDomain G φ u ∧
      let c := S.spatialSectionChart background U hU g₀ f₀ hg₀ hf₀ (A rParam) input output
      c.SectionRealized (A rParam) input output (B X) (B Y) ∧
      ∃ U' : Set W, ∃ C : W × Λ → Z,
        IsOpen U' ∧ 0 ∈ U' ∧ U' ⊆ S.region ∧ ContDiffOn ℝ ∞ C (U' ×ˢ univ) ∧
        C (0, rParam) = 0 ∧
        (∀ b ∈ U', C (b, rParam) = c.sectionMap b) ∧
        HasFDerivAt (fun b ↦ C (b, rParam))
          (S.spatialLinearization background U hU g₀ f₀ hg₀ hf₀) 0 ∧
        (∀ b ∈ U' ∩ S.core, ∀ param,
          (C (b, param) : Point → Fibre) =ᵐ[ν] fun w ↦
            Real.exp (δ * |w.1|) • S.frame b w
              (stripResidual (A param) (S.map b) w)) ∧
        ∃ dParam : Λ →L[ℝ] Z,
          HasFDerivAt (fun param ↦ C (0, param)) dParam rParam ∧
          ∀ a : Λ, dParam a =ᵐ[ν] fun w ↦
            Real.exp (δ * |w.1|) • roundGraphRelativeParameterValue S A rParam a w := by
  let u := HeightGraphStripMap.ofStrip G X Y (P₀ := A rParam) v
  obtain ⟨U₀, r₀, hU₀, hr₀, hRange, hProduct⟩ := exists_roundGraphSpatialCoefficientDomain G φ u T
  obtain ⟨S, hRad, hTube, hmap, _, hPlanes, hNorm⟩ :=
    exists_roundGraph_spatialStripTube G φ u T δ hδ.le r₀ hr₀
  let U : Set Jets := Prod.fst ⁻¹' U₀
  have hU : IsOpen U := hU₀.preimage continuous_fst
  have hB : background ∈ boundedCompositionDomain U := fun _ b ↦ hRange (hCompact b)
  let g (q : Λ × (Jets × Fibre)) := roundGraphSpatialPrincipal G φ u (A q.1).complexStructure q.2
  let f (q : Λ × (Jets × Fibre)) := roundGraphSpatialZerothResidual G φ u (A q.1).complexStructure q.2
  have hDomain : U ×ˢ ball (0 : Fibre) S.radius ⊆
      roundGraphSpatialPrimary ⁻¹' roundGraphSpatialCoefficientDomain G φ u :=
    fun _ h ↦ hProduct ⟨h.1, ball_subset_ball hRad h.2⟩
  have hg := (contDiffOn_roundGraphSpatialPrincipal_family G φ u _ hJ).mono (prod_mono Subset.rfl hDomain)
  have hf := (contDiffOn_roundGraphSpatialZerothResidual_family G φ u _ hJ).mono
    (prod_mono Subset.rfl hDomain)
  have hC (w : Point) (x : Fibre) (hx : x ∈ ball 0 S.radius) :
      (roundGraphSpatialFeatureMap G φ u T w, x) ∈ roundGraphSpatialCoefficientDomain G φ u :=
    hProduct ⟨hRange (mem_range_self _), ball_subset_ball hRad hx⟩
  have hPG (param : Λ) (w : Point) (hw : w ∈ openStrip) (x : Fibre) (hx : x ∈ ball 0 S.radius) :
      g (param, background w, x) = S.pairPrincipalInFrame (A param) w x := by
    change roundGraphSpatialPrincipal G φ u (A param).complexStructure (background w, x) = _
    rw [hJet w (Ioo_subset_Icc_self hw)]
    exact roundGraphSpatialPrincipal_eq_pair G φ u T S hTube (A param) w
      (Ioo_subset_Icc_self hw) x hx (hC w x hx)
  have hPF (param : Λ) (w : Point) (hw : w ∈ openStrip) (x : Fibre) (hx : x ∈ ball 0 S.radius) :
      f (param, background w, x) = S.pairZerothResidualInFrame (A param) w x := by
    change roundGraphSpatialZerothResidual G φ u (A param).complexStructure (background w, x) = _
    rw [hJet w (Ioo_subset_Icc_self hw)]
    exact roundGraphSpatialZerothResidual_eq_pair G φ u T S hTube (A param) (hHeight param)
      w hw x hx (hC w x hx)
  let g₀ (q : Jets × Fibre) := g (rParam, q)
  let f₀ (q : Jets × Fibre) := f (rParam, q)
  have hg₀ : ContDiffOn ℝ ∞ g₀ (U ×ˢ ball (0 : Fibre) S.radius) :=
    hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h ↦ ⟨mem_univ _, h⟩)
  have hf₀ : ContDiffOn ℝ ∞ f₀ (U ×ˢ ball (0 : Fibre) S.radius) :=
    hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h ↦ ⟨mem_univ _, h⟩)
  let c := S.spatialSectionChart background U hU g₀ f₀ hg₀ hf₀ (A rParam) input output
  have hreal : c.SectionRealized (A rParam) input output (B X) (B Y) := by
    apply S.spatialSectionChart_realized_of_pairCoefficients (A rParam) v hmap background U hU
      g₀ f₀ hg₀ hf₀ hB (hPG rParam) (hPF rParam) (B X) (B Y)
      (graphBranes_support G φ (V2.decoration X)) (graphBranes_support G φ (V2.decoration Y)) hδ
    · intro b hb s a
      simpa using hPlanes b (S.core_subset_region hb) false s a
    · intro b hb s a
      exact hPlanes b (S.core_subset_region hb) true s a
    · exact hNorm
  have h0 : EqOn (fun w ↦ f₀ (background w, 0)) (fun _ ↦ 0) openStrip := by
    intro w hw
    change f (rParam, background w, 0) = 0
    rw [hPF rParam w hw 0 (mem_ball_self S.radius_pos)]
    exact S.pairZerothResidualInFrame_eq_zero_of_strip (A rParam) v hmap hw
  have hc : ContinuousOn (fun w ↦ f₀ (background w, 0)) closedStrip :=
    hf₀.continuousOn.comp (background.continuous.continuousOn.prodMk continuousOn_const)
      (fun _ _ ↦ ⟨hB (subset_closure (mem_range_self _)), mem_ball_self S.radius_pos⟩)
  have hzero : ∀ w ∈ closedStrip, f (rParam, background w, 0) = 0 :=
    h0.of_subset_closure hc continuousOn_const (fun _ hw ↦ Ioo_subset_Icc_self hw)
      JainFirst.Native.Slice.Block.closedStrip_subset_closure
  obtain ⟨Lw, r, _, hr, hTail⟩ := exists_spatialStripTube_uniformEndWindow S hN (by simpa only [hmap])
  let U' := S.region ∩ S.fullBoundedValue ⁻¹' ball 0 r
  have hU' : IsOpen U' := S.region_isOpen.inter (isOpen_ball.preimage S.fullBoundedValue.continuous)
  have h0U' : 0 ∈ U' := ⟨S.zero_mem_region, by simpa only [mem_preimage, map_zero] using mem_ball_self hr⟩
  let C := S.spatialRelativeSection background U hU rParam g f hg hf Lw
  have hReference : ∀ b ∈ U', C (b, rParam) = c.sectionMap b := by
    intro b hb
    exact S.spatialRelativeSection_reference background U hU rParam g f hg hf Lw hB b hb.1
  have hFreeze (b : StripW1p δ (roundGraphSpatialPlanes G φ u T) 4) (hb : b ∈ U')
      (w : Point) (hw : w ∈ openStrip) (hL : Lw ≤ |w.1|) (param : Λ) :
      f (param, background w, S.fullBoundedValue b w) =
        f (rParam, background w, S.fullBoundedValue b w) := by
    have hwC := Ioo_subset_Icc_self hw
    have ht := hTail b hb.1 (mem_ball_zero_iff.1 hb.2) w hwC hL
    let x := S.fullBoundedValue b w
    have hy : stripMap (S.map b) w = S.tube (w, x) := by
      rw [S.stripMap_eq_tube hb.1 hwC]
      change _ = S.tube (w, S.fullBoundedValue b w)
      rw [S.fullBoundedValue_apply,
        show closedStripValuePoint w = ⟨w, hwC⟩ from Subtype.ext (closedStripValuePoint_coe hwC)]
    rw [hy] at ht
    change roundGraphSpatialZerothResidual G φ u (A param).complexStructure (background w, x) =
      roundGraphSpatialZerothResidual G φ u (A rParam).complexStructure (background w, x)
    rw [hJet w hwC]
    exact roundGraphSpatialZerothResidual_eq_of_tangentEndomorphism G φ u _ _
      (roundGraphSpatialJetAt G φ u T w, x) (S.tube (w, x))
      (roundGraphSpatialAmbient_eq_tube G φ u T S hTube w x) (by
        change (A param).complexStructure.tangentEndomorphism
          ((roundGraphSpatialFeatureMap G φ u T w).1, S.tube (w, x)) =
          (A rParam).complexStructure.tangentEndomorphism
            ((roundGraphSpatialFeatureMap G φ u T w).1, S.tube (w, x))
        rw [roundGraphSpatialFeatureMap_time G φ u T hwC]
        exact hFrozen param _ ht)
  refine ⟨S, U, hU, hg₀, hf₀, hB, hTube, hmap, hDomain, hreal, U', C, hU', h0U', fun _ h ↦ h.1,
    (S.spatialRelativeSection_contDiffOn background U hU rParam g f hg hf Lw hB).mono
      (prod_mono (fun _ h ↦ h.1) Subset.rfl), ?_, hReference, ?_, ?_, ?_⟩
  · rw [hReference 0 h0U']
    exact S.spatialSection_zero background U hU g₀ f₀ hg₀ hf₀
  · exact S.spatialRelativeSection_state_at_center background U hU rParam g f hg hf Lw hB
  · rintro b ⟨hb, hbCore⟩ param
    obtain ⟨ξ, hξ, hjet⟩ := S.core_realized hbCore
    have hcoeff (w : Point) (hw : w ∈ openStrip) (hL : Lw ≤ |w.1|) :
        f (param, background w, ξ w) = f (rParam, background w, ξ w) := by
      rw [← S.fullBoundedValue_smooth ξ b hξ hjet (Ioo_subset_Icc_self hw)]
      exact hFreeze b hb w hw hL param
    have hs := S.spatialRelativeSection_smoothCore background U hU rParam g f hg hf Lw
      hB hzero ξ b hb.1 param hξ hjet hcoeff
    filter_upwards [hs, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with w hw hwS
    exact hw.trans (congrArg (Real.exp (δ * |w.1|) • ·)
      (S.frame_stripResidual_eq_featureCoefficients (A param) background _ _
        (hPG param) (hPF param) hbCore ξ hξ hjet hwS).symm)
  · obtain ⟨dParam, hDiff, hAE⟩ := S.spatialRelativeSection_parameter_at_center_uncut
      background U hU rParam g f hg hf Lw hB (by
        intro w hw hL param
        simpa only [map_zero, FunLike.coe_zero, Pi.zero_apply] using
          hFreeze 0 h0U' w hw hL param)
    refine ⟨dParam, hDiff, fun a ↦ ?_⟩
    filter_upwards [hAE a, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with w hw hwS
    rw [hw]
    change Real.exp (δ * |w.1|) • fderiv ℝ (fun param ↦
      roundGraphSpatialZerothResidual G φ u (A param).complexStructure (background w, 0)) rParam a = _
    rw [hJet w (Ioo_subset_Icc_self hwS)]
    exact congrArg (Real.exp (δ * |w.1|) • ·)
      (fderiv_roundGraphSpatialZerothResidual_parameter G φ u T S hTube A rParam
        hJ hHeight w hwS (hC w 0 (mem_ball_self S.radius_pos)) a)

end JainFirst.Floer.V4
