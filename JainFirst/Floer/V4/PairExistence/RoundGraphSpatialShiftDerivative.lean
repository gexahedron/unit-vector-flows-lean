module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialRecoveryVelocity
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialRecoveryEstimate
public import JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation
public import JainFirst.Floer.CompactStripShift
public import JainFirst.Native.StripAnalysis.StripLongitudinalTailBounds
public import JainFirst.Native.StripAnalysis.StripRecoveryVelocityBounds
public import JainFirst.Native.StripAnalysis.StripJetParameter
public import JainFirst.Native.StripAnalysis.WeightedJetDerivative
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain
import all JainFirst.Native.BlockF2ClosedCore
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-! Physical shifts differentiate in the same weighted coordinates at a nearby zero. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7600000
set_option synthInstance.maxHeartbeats 155000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {X Y : Option V2.Label}

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ι" => sphereProductInclusion D
local notation "L" X => V2.decoratedLabels G X
local notation "ds" => ((1, 0) : Point)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- A family representing the genuine shifts in the same tube has a
Banach derivative on the original growing weighted strip completion. -/
theorem exists_roundGraphSpatialShiftDerivative
    (A : StripData (I := Iₛ) (sphereProductForm D))
    {input output : HamiltonianChord (I := Iₛ) A (L X) (L Y)} (u v : Strip A input output)
    (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)))
    {δ rate : ℝ} (hδ : 0 ≤ δ) (hRate : δ < rate)
    (hEnds : ∀ (y : Strip A input output), y = u ∨ y = v → ∀ (out : Bool) (k : ℕ),
      ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ s t, t ∈ Icc (0 : ℝ) 1 →
        (if out then s ≤ -R else R ≤ s) →
        ‖iteratedFDerivWithin ℝ k (fun z : Point ↦ ι (stripMap y.map z) -
          ι ((if out then output else input).val (chordParameter z.2))) closedStrip (s, t)‖ ≤
          C * Real.exp (-rate * |s|))
    (S : SpatialStripTube Iₛ (M := P) δ (roundGraphSpatialPlanes G φ (HeightGraphStripMap.ofStrip G X Y u) T))
    (hTube : S.compactTube = roundGraphSpatialCompactTube G φ (HeightGraphStripMap.ofStrip G X Y u) T)
    (background : Point →ᵇ Jets)
    (hJet : ∀ z ∈ closedStrip, background z = roundGraphSpatialJetAt G φ (HeightGraphStripMap.ofStrip G X Y u) T z)
    {ρ : ℝ} (hρ : 0 < ρ) (U : Set Features) (hU : IsOpen U)
    (hFeat : range (roundGraphSpatialFeatures G φ (HeightGraphStripMap.ofStrip G X Y u) T) ⊆ U)
    (Q : Features × Ambient → Fibre) (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Ambient) ρ))
    (hRecover : ∀ (p : Square) (y : P), ‖ι y - ι (u.map p)‖ < ρ →
      let x := Q (roundGraphSpatialFeatures G φ (HeightGraphStripMap.ofStrip G X Y u) T p, ι y - ι (u.map p))
      x ∈ ball (0 : Fibre) S.radius ∧ roundGraphSpatialCompactTube G φ (HeightGraphStripMap.ofStrip G X Y u)
        T (p, x) = y)
    (f : ℝ → StripW1p δ (roundGraphSpatialPlanes G φ (HeightGraphStripMap.ofStrip G X Y u) T) 4)
    (hFamily : ∀ᶠ r in 𝓝 (0 : ℝ), f r ∈ S.region ∧ S.map (f r) = compactStripShift r v.map ∧
      ∀ z ∈ closedStrip, ‖ι (stripMap v.map (z + (r, 0))) - ι (stripMap u.map z)‖ ≤ ρ / 2) :
    ∃ orbit : StripW1p δ (roundGraphSpatialPlanes G φ (HeightGraphStripMap.ofStrip G X Y u) T) 4,
      HasDerivAt f orbit 0 ∧
      (orbit.val : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
        stripJet δ (fun z ↦ (S.frame (f 0) z : Fibre ≃L[ℝ] Fibre)
          (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap v.map) z ds)) := by
  let u₀ := HeightGraphStripMap.ofStrip G X Y u
  let v₀ := HeightGraphStripMap.ofStrip G X Y v
  let a := roundGraphSpatialFeatures G φ u₀ T
  let χ := roundGraphSpatialFeatureMap G φ u₀ T
  let c (w : Strip A input output) : Point → Ambient := ι ∘ stripMap w.map
  let ends (out : Bool) (t : ℝ) := ι ((if out then output else input).val (chordParameter t))
  have hc (w : Strip A input output) : ContDiffOn ℝ ∞ (c w) closedStrip :=
    ((sphereProductInclusion_contMDiff D).comp_contMDiffOn w.smooth).contDiffOn
  have he (out : Bool) : ContDiffOn ℝ ∞ (ends out) (Icc (0 : ℝ) 1) :=
    ((sphereProductInclusion_contMDiff D).comp_contMDiffOn
      (if out then output else input).property.2.2.1).contDiffOn
  have hB (w : Strip A input output) (hw : w = u ∨ w = v) :=
    exists_strip_longitudinal_bounds_of_chordJets (c w) (hc w) ends he (hδ.trans hRate.le) (by
      intro out k
      obtain ⟨C, R, hC, hR, hJ⟩ := hEnds w hw out k
      refine ⟨C, R, hC, hR, ?_⟩
      rintro ⟨s, t⟩ hz hs
      simpa only [c, ends, Function.comp_apply, neg_mul] using hJ s t hz hs)
  obtain ⟨Bᵤ, _, _, _, hBᵤ⟩ := hB u (Or.inl rfl)
  obtain ⟨Bᵥ, _, Cᵥ, hCᵥ, hBᵥ⟩ := hB v (Or.inr rfl)
  let B := max (2 * ‖background‖) (max Bᵤ Bᵥ)
  have hB₀ : 0 ≤ B := (by positivity : 0 ≤ 2 * ‖background‖).trans (le_max_left _ _)
  have hb z (hz : z ∈ closedStrip) : ‖fderivWithin ℝ χ closedStrip z‖ ≤ B ∧
      ‖fderivWithin ℝ (c u) closedStrip z‖ ≤ B ∧ ‖fderivWithin ℝ (c v) closedStrip z‖ ≤ B :=
    ⟨(norm_fderivWithin_roundGraphSpatialFeatureMap_le G φ u₀ T background hJet hz).trans (le_max_left _ _),
      ((hBᵤ z hz).1.trans (le_max_left _ _)).trans (le_max_right _ _),
      ((hBᵥ z hz).1.trans (le_max_right _ _)).trans (le_max_right _ _)⟩
  let admissible (r : ℝ) := f r ∈ S.region ∧ S.map (f r) = compactStripShift r v.map ∧
    ∀ z ∈ closedStrip, ‖c v (z + (r, 0)) - c u z‖ ≤ ρ / 2
  obtain ⟨R, hR, hProp⟩ := Metric.mem_nhds_iff.1
    (show {r : ℝ | admissible r} ∈ 𝓝 (0 : ℝ) from hFamily)
  let K := range a ×ˢ closedBall (0 : Ambient) (ρ / 2)
  have hK : IsCompact K := (isCompact_range (roundGraphSpatialFeatures G φ u₀ T).continuous).prod
    (isCompact_closedBall _ _)
  have hKdom : K ⊆ U ×ˢ ball (0 : Ambient) ρ := prod_mono hFeat (closedBall_subset_ball (half_lt_self hρ))
  have hRange (r : ℝ) (hr : r ∈ ball (0 : ℝ) R) (z : Point) (hz : z ∈ closedStrip) :
      (χ z, c v (z + (r, 0)) - c u z) ∈ K :=
    ⟨mem_range_self (stripParameter z.1, chordParameter z.2), mem_closedBall_zero_iff.2 ((hProp hr).2.2 z hz)⟩
  obtain ⟨hΦ, C, hC, hVel⟩ := exists_stripRecovery_velocityJet_bound χ (c u) (c v)
    (contDiffOn_roundGraphSpatialFeatureMap G φ u₀ T) (hc u) (hc v) hB₀ hCᵥ (hδ.trans hRate.le)
    hb (fun z hz ↦ (hBᵥ z hz).2) Q hK (hU.prod isOpen_ball) hKdom hQ hRange
  let Φ (p : ℝ × Point) := Q (χ p.2, c v (p.2 + (p.1, 0)) - c u p.2)
  let vel (r : ℝ) (z : Point) := fderiv ℝ Q (χ z, c v (z + (r, 0)) - c u z)
    (0, stripLongitudinal (c v) (z + (r, 0)))
  have hShift (r : ℝ) (z : Point) : stripMap (compactStripShift r v.map) z = stripMap v.map (z + (r, 0)) := by
    rw [stripMap_compactStripShift]
    exact congrArg (stripMap v.map) (Prod.ext rfl (by simp only [Prod.snd_add, add_zero]))
  have hRead (r : ℝ) (hr : r ∈ ball (0 : ℝ) R) :
      EqOn (S.fullBoundedValue (f r) : Point → Fibre) (fun z ↦ Φ (r, z)) closedStrip := by
    intro z hz
    obtain ⟨hrReg, hrMap, hrNear⟩ := hProp hr
    let p := (stripParameter z.1, chordParameter z.2)
    let y := stripMap v.map (z + (r, 0))
    have hn : ‖ι y - ι (u.map p)‖ < ρ := (hrNear z hz).trans_lt (half_lt_self hρ)
    obtain ⟨hball, hq⟩ := hRecover p y hn
    have hQR : S.tube (z, Φ (r, z)) = y := by
      rw [← S.compactTube_pullback, hTube]
      exact hq
    have hv : S.fullBoundedValue (f r) z = S.value (f r) ⟨z, hz⟩ := by
      rw [S.fullBoundedValue_apply,
        show closedStripValuePoint z = ⟨z, hz⟩ from Subtype.ext (closedStripValuePoint_coe hz)]
    rw [hv]
    exact S.tube_injective z (S.value_ball hrReg _) hball
      ((S.stripMap_eq_tube hrReg hz).symm.trans ((congrArg (fun m : C(Square, P) ↦ stripMap m z) hrMap).trans
        ((hShift r z).trans hQR.symm)))
  have hRaw : ∀ᶠ r in 𝓝 (0 : ℝ), ((f r).val : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
      fun z ↦ Real.exp (δ * |z.1|) • stripJet 0 (fun y ↦ Φ (r, y)) z := by
    filter_upwards [ball_mem_nhds (0 : ℝ) hR] with r hr
    have hs : ContDiffOn ℝ ∞ (fun z ↦ Φ (r, z)) closedStrip :=
      hΦ.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hz ↦ ⟨hr, hz⟩)
    have hrEq := hRead r hr
    have hv := S.fullBoundedValue_rawJet_of_contDiffOn hδ (f r) (hs.congr hrEq)
    have hopen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
    filter_upwards [hv, ae_restrict_mem hopen.measurableSet] with z hz hzOpen
    have hLocal : ∀ᶠ y in 𝓝 z, y ∈ openStrip := hopen.mem_nhds hzOpen
    have heq : (S.fullBoundedValue (f r) : Point → Fibre) =ᶠ[𝓝 z] (fun y ↦ Φ (r, y)) :=
      hLocal.mono fun _ hy ↦ hrEq (Ioo_subset_Icc_self hy)
    rw [hz, ← stripJet_eq_smul_zero]
    simp only [stripJet, heq.self_of_nhds, heq.fderivWithin_eq_of_nhds]
  have hzero : (0 : ℝ) ∈ ball (0 : ℝ) R := mem_ball_self hR
  obtain ⟨orbit, hDeriv, horbit⟩ := exists_hasDerivAt_of_uniform_exp_stripJet_derivative (by norm_num)
    hRate hC hR f (fun r ↦ stripJet 0 (fun z ↦ Φ (r, z))) (fun r ↦ stripJet 0 (vel r)) hRaw
    (fun z hz r hr ↦ hasDerivAt_stripJet_zero_parameter
      ((hΦ.contDiffAt (prod_mem_nhds (isOpen_ball.mem_nhds hr) (stripClosed_mem_nhds hz))).of_le (by simp))
      hz (vel r) (hVel r hr).2.1)
    (continuousOn_stripJet_zero_of_contDiffOn_open (((hVel 0 hzero).1.of_le (by simp)).mono
      (fun _ hz ↦ Ioo_subset_Icc_self hz)))
    (fun z hz r hr ↦ (hVel r hr).2.2 z (Ioo_subset_Icc_self hz))
  refine ⟨orbit, hDeriv, ?_⟩
  obtain ⟨hReg₀, hMap₀, hSmall₀⟩ := hProp hzero
  have hMap : S.map (f 0) = v₀.map := hMap₀.trans (compactStripShift_zero v.map)
  let ξ := fun z ↦ (S.frame (f 0) z : Fibre ≃L[ℝ] Fibre) (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap v.map) z ds)
  have hPhys : EqOn (vel 0) ξ openStrip := by
    intro z hz
    have hZ : z + ((0, 0) : Point) = z := by ext <;> simp only [Prod.fst_add, Prod.snd_add, add_zero]
    have hN : ‖ι (stripMap v.map z) - ι (stripMap u.map z)‖ < ρ := by
      have hn := (hSmall₀ z (Ioo_subset_Icc_self hz)).trans_lt (half_lt_self hρ)
      rw [hZ] at hn
      exact hn
    dsimp only [vel, c]
    rw [hZ]
    exact roundGraphSpatialRecovery_velocity_eq_frame G φ u₀ v₀ T S hTube (f 0) hReg₀ hMap U hU hFeat Q hQ
      hRecover hz hN
  have hopen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  filter_upwards [horbit, ae_restrict_mem hopen.measurableSet] with z hz hzOpen
  have hLocal : ∀ᶠ y in 𝓝 z, y ∈ openStrip := hopen.mem_nhds hzOpen
  have heq : vel 0 =ᶠ[𝓝 z] ξ := hLocal.mono fun _ hy ↦ hPhys hy
  rw [hz, ← stripJet_eq_smul_zero]
  change stripJet δ (vel 0) z = stripJet δ ξ z
  simp only [stripJet, heq.self_of_nhds, heq.fderivWithin_eq_of_nhds]

end JainFirst.Floer.V4

