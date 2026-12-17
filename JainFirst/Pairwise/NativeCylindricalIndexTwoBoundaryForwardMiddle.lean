module
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryNeckBall
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryCompactifiedTube
public import JainFirst.Floer.V4.PairExistence.CompactSpliceUniformModel
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialBoundaryWeakChart

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Uniform smallness of the genuine middle finite feature readout at the
shrinking selected corrections. The cutoff is never frozen or replaced. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open TauCeti.Floer (pregluingCutoff pregluingCutoff_nonneg pregluingCutoff_le_one)
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 120000

local notation "Square" => (ChordInterval × ChordInterval)

variable {X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- With the literal common t-dependent features and actual cutoff, the
full finite displaced readout is uniformly small on the growing neck
once both original tails are far enough from their cores and the actual
coordinate displacement is small. This is obtained for the same N
returned by the selected tube construction. -/
theorem cylindrical_finiteMiddle_uniform_small
    (a : C(Square,X)) (b : C(Square,Y))
    {F₀ : X × E → E} {F₁ : Y × E → E} {U₀ : Set (X × E)} {U₁ : Set (Y × E)}
    {eL eR : E ≃L[ℝ] E} {r₀ r₁ rChart : ℝ}
    (N : CompactNeckBall a b F₀ F₁ U₀ U₁ eL eR r₀ r₁ rChart)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∃ T ≥ (0 : ℝ), ∀ (ℓ s : ℝ) (t : ChordInterval) (β : ℝ),
      |s| ≤ ℓ-T → β ∈ Icc (0 : ℝ) 1 → ∀ x : E, ‖x‖ < η →
      let q := (a (stripParameter (s+ℓ),t),b (stripParameter (s-ℓ),t),β)
      (q,x) ∈ N.features ×ˢ ball 0 N.radius ∧
        ‖compactChordSplice F₀ F₁ eL eR (q,x)‖ < ε := by
  let Z := X × Y × ℝ
  let f (z : ChordInterval × ℝ) : Z := (a (chordFinish,z.1),b (chordStart,z.1),z.2)
  let K := f '' ((univ : Set ChordInterval) ×ˢ Icc (0 : ℝ) 1)
  have hf : Continuous f :=
    (a.continuous.comp (continuous_const.prodMk continuous_fst)).prodMk
      ((b.continuous.comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd)
  have hK : IsCompact K := (isCompact_univ.prod isCompact_Icc).image hf
  let W := N.features ×ˢ ball (0 : E) N.radius
  let Λ := compactChordSplice F₀ F₁ eL eR
  have hWO : IsOpen W := N.features_isOpen.prod isOpen_ball
  have hKW : K ×ˢ ({0} : Set E) ⊆ W := by
    rintro ⟨q,x⟩ ⟨⟨⟨t,β⟩,hβ,rfl⟩,hx⟩
    have hX : x = 0 := hx
    subst x
    exact ⟨N.endpoint_features t β hβ.2,mem_ball_self N.radius_pos⟩
  have hZero : ∀ q ∈ K, Λ (q,0) = 0 := by
    rintro q ⟨⟨t,β⟩,hβ,rfl⟩
    exact N.endpoint_value t β hβ.2
  obtain ⟨η,hη,hUniform⟩ := exists_uniform_near_compact_spliceModel Λ
    (hK.prod isCompact_singleton) hWO hKW N.smooth.continuousOn hε
  let V : Set Z := ⋃ q ∈ K, ball q η
  have hV : IsOpen V := isOpen_iUnion fun q ↦ isOpen_iUnion fun _ ↦ isOpen_ball
  have hKV : K ⊆ V := fun q hq ↦ mem_iUnion.2 ⟨q,mem_iUnion.2 ⟨hq,mem_ball_self hη⟩⟩
  obtain ⟨T,hT,hTrim⟩ := exists_two_compactTails_mem_after_fixedTrim a b hV
    (fun t β hβ ↦ hKV ⟨(t,β),⟨mem_univ _,hβ⟩,rfl⟩)
  refine ⟨η,hη,T,hT,?_⟩
  intro ℓ s t β hS hβ x hX q
  obtain ⟨q₀,hq₀,hQ⟩ : ∃ q₀ ∈ K, dist q q₀ < η := by
    rcases mem_iUnion.1 (hTrim ℓ s t β hS hβ) with ⟨c,hc⟩
    rcases mem_iUnion.1 hc with ⟨hcK,hqc⟩
    exact ⟨c,hcK,hqc⟩
  have hh : dist (q,x) (q₀,(0 : E)) < η := by
    rw [Prod.dist_eq,dist_zero_right,max_lt_iff]
    exact ⟨hQ,hX⟩
  have h := hUniform (q₀,0) ⟨hq₀,mem_singleton _⟩ (q,x) hh
  exact ⟨h.1,by simpa only [hZero q₀ hq₀,dist_zero_right] using h.2⟩

section Actual

local instance forwardMiddleFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)

variable {H M : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E}
  (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
  (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
  (a : C(Square,X)) (b : C(Square,Y))
  {F₀ : X × E → E} {F₁ : Y × E → E} {U₀ : Set (X × E)} {U₁ : Set (Y × E)}
  {eL eR : E ≃L[ℝ] E} {r₀ r₁ rChart : ℝ}
  (N : CompactNeckBall a b F₀ F₁ U₀ U₁ eL eR r₀ r₁ rChart)

local notation "Λ" => (compactChordSplice F₀ F₁ eL eR)
local notation "FeatureAt" ℓ:max z:max => (a (stripParameter ((z : Point).1+ℓ),chordParameter z.2),
  b (stripParameter (z.1-ℓ),chordParameter z.2),pregluingCutoff z.1)

/-- Same exact middle-band physical estimate, uniform over every
actual corrected packet at each sufficiently long length. -/
theorem cylindrical_correctedMiddle_uniform_packet
    (hψ : (0 : E) ∈ ψ.target)
    {R ε : ℝ} (hR : 0 < R) (hChart : closedBall (0 : E) R ⊆ ψ.target) (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ᶠ ℓ : ℝ in atTop, ∀ {B : Bool → ℝ → Submodule ℝ E}
      (U : SpatialStripTube I (M := M) δ B) (x : StripW1p δ B 4),
      (x ∈ U.region ∧
      U.tube = DirectSplice.tube ψ S T eL eR ℓ ∧
      (∀ z ∈ closedStrip, |z.1| ≤ 1 → ∀ v ∈ ball (0 : E) N.radius,
        DirectSplice.coordinate ψ S T eL eR ℓ z v = Λ (FeatureAt ℓ z,v)) ∧
      (∀ z ∈ closedStrip, |z.1| ≤ 1 → ∀ v ∈ ball (0 : E) N.radius,
        (z.1 ≤ -1 → (DirectSplice.fibreJacobian ψ S T ℓ z).1.IsInvertible ∧
          S.tube (z+(ℓ,0),eL v) ∈ ψ.source) ∧
        (1 ≤ z.1 → (DirectSplice.fibreJacobian ψ S T ℓ z).2.IsInvertible ∧
          T.tube (z-(ℓ,0),eR v) ∈ ψ.source))) →
      ‖U.fullBoundedValue x‖ < η →
    ∀ z ∈ closedStrip, |z.1| ≤ 1 →
      stripMap (U.map x) z ∈ ψ.symm '' closedBall (0 : E) R ∧
      stripMap (U.map x) z ∈ ψ.source ∧
      dist (stripMap (U.map x) z) (ψ.symm 0) < ε := by
  have hc : ContinuousAt ψ.symm (0 : E) :=
    ψ.contMDiffOn_invFun.continuousOn.continuousAt (ψ.open_target.mem_nhds hψ)
  obtain ⟨ρ,hρ,hRead⟩ := Metric.continuousAt_iff.mp hc ε hε
  obtain ⟨η,hη,M₀,_,hFinite⟩ := cylindrical_finiteMiddle_uniform_small a b N
    (lt_min hR hρ)
  refine ⟨η,hη,?_⟩
  filter_upwards [eventually_ge_atTop (M₀+1)] with ℓ hLength B U x hi hiSmall
  intro z hz hBand
  let v : E := U.fullBoundedValue x z
  have hv : ‖v‖ < η := (U.fullBoundedValue x).norm_coe_le_norm z |>.trans_lt hiSmall
  have hTrim : |z.1| ≤ ℓ-M₀ := hBand.trans (by linarith)
  have hFinite' := hFinite ℓ z.1 (chordParameter z.2) (pregluingCutoff z.1)
    hTrim ⟨pregluingCutoff_nonneg _,pregluingCutoff_le_one _⟩ v hv
  have hV : v ∈ ball (0 : E) N.radius := hFinite'.1.2
  obtain ⟨hLeft,hRight⟩ := hi.2.2.2 z hz hBand v hV
  let q := Λ (FeatureAt ℓ z,v)
  have hUnit : ‖q‖ < min R ρ := hFinite'.2
  have hK : q ∈ closedBall (0 : E) R := by
    simpa only [mem_closedBall,dist_zero_right] using (hUnit.trans_le (min_le_left _ _)).le
  have hMap : stripMap (U.map x) z = ψ.symm q := by
    rw [U.stripMap_eq_tube_fullBoundedValue hi.1 hz,hi.2.1,
      DirectSplice.tube_eq_buffered_chartCoordinate ψ S T eL eR ℓ z v hLeft hRight,
      hi.2.2.1 z hz hBand v hV]
  rw [hMap]
  exact ⟨⟨q,hK,rfl⟩,ψ.map_target (hChart hK),
    hRead (by simpa only [dist_zero_right] using hUnit.trans_le (min_le_right _ _))⟩

/-- The literal middle points in the true spliced correction are in an
arbitrarily small fixed closed chart ball and physically close to the
matched stationary chord. The supplied equality is the buffered
`exists_retained_neckTube_geometry` output for the very same N and ψ. -/
theorem cylindrical_correctedMiddle_close_and_compact
    (hψ : (0 : E) ∈ ψ.target)
    {ι : Type} {p : Filter ι} (ℓ : ι → ℝ) (hℓ : Tendsto ℓ p atTop)
    (B : ι → Bool → ℝ → Submodule ℝ E)
    (U : ∀ i, SpatialStripTube I (M := M) δ (B i)) (x : ∀ i, StripW1p δ (B i) 4)
    (hPacket : ∀ᶠ i in p, x i ∈ (U i).region ∧
      (U i).tube = DirectSplice.tube ψ S T eL eR (ℓ i) ∧
      (∀ z ∈ closedStrip, |z.1| ≤ 1 → ∀ v ∈ ball (0 : E) N.radius,
        DirectSplice.coordinate ψ S T eL eR (ℓ i) z v = Λ (FeatureAt (ℓ i) z,v)) ∧
      (∀ z ∈ closedStrip, |z.1| ≤ 1 → ∀ v ∈ ball (0 : E) N.radius,
        (z.1 ≤ -1 → (DirectSplice.fibreJacobian ψ S T (ℓ i) z).1.IsInvertible ∧
          S.tube (z+(ℓ i,0),eL v) ∈ ψ.source) ∧
        (1 ≤ z.1 → (DirectSplice.fibreJacobian ψ S T (ℓ i) z).2.IsInvertible ∧
          T.tube (z-(ℓ i,0),eR v) ∈ ψ.source)))
    (hSmall : Tendsto (fun i ↦ ‖(U i).fullBoundedValue (x i)‖) p (𝓝 0))
    {R ε : ℝ} (hR : 0 < R) (hChart : closedBall (0 : E) R ⊆ ψ.target) (hε : 0 < ε) :
    ∀ᶠ i in p, ∀ z ∈ closedStrip, |z.1| ≤ 1 →
      stripMap ((U i).map (x i)) z ∈ ψ.symm '' closedBall (0 : E) R ∧
      stripMap ((U i).map (x i)) z ∈ ψ.source ∧
      dist (stripMap ((U i).map (x i)) z) (ψ.symm 0) < ε := by
  obtain ⟨η,hη,hLong⟩ := cylindrical_correctedMiddle_uniform_packet S T ψ a b N hψ hR hChart hε
  filter_upwards [hPacket,hℓ.eventually hLong,hSmall.eventually (gt_mem_nhds hη)] with i hi hLen hs
  exact hLen (U i) (x i) hi hs

end Actual

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_finiteMiddle_uniform_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_finiteMiddle_uniform_small

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_correctedMiddle_uniform_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_correctedMiddle_uniform_packet

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_correctedMiddle_close_and_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_correctedMiddle_close_and_compact
