module

public import JainFirst.Analysis.StripShiftIntegral
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialAveragedKernel
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialPointPhase
public import JainFirst.Floer.V4.PairExistence.SpatialStripAveragedSlice
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.SliceStationaryStrips
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.ContinuousMap.Compact

/-!
# The averaged physical translation phase of the actual graph chart

The scalar phase realizes the native slice on the regional tube, has
slope one at the actual central shift, and depends jointly continuously
on a compactified map and the shift through its point values.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis
open JainFirst.Native.Slice.Block (continuous_stripParameter stripClosed_mem_nhds)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 140000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u)) {δ : ℝ}

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ι" => sphereProductInclusion D
local notation "feat" => roundGraphSpatialFeatures G φ u T
local notation "χ" => roundGraphSpatialFeatureMap G φ u T
local notation "phys" => stripMap u.map
local notation "ν" => (volume.restrict openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (S : SpatialStripTube (sphereProductModel (Dart E)) (M := (Dart E → UnitSphere)) δ
  (roundGraphSpatialPlanes G φ u T))
  (hTube : S.compactTube = roundGraphSpatialCompactTube G φ u T)

include hTube in
/-- The retained chart has a normalized bounded averaged slice and the
corresponding physical phase on all continuous compactified maps. The
shift derivative has the same compact-open continuity as the phase. -/
theorem exists_roundGraphSpatialAveragedPhase (hδ : 0 ≤ δ)
    (orbit : StripW1p δ (roundGraphSpatialPlanes G φ u T) 4) (hOrbit : orbit ≠ 0)
    (hRaw : (orbit.val : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
      stripJet δ (fun z ↦ (S.frame 0 z : Fibre ≃L[ℝ] Fibre)
        (mfderiv 𝓘(ℝ, Point) Iₛ phys z (1, 0))))
    {ρ : ℝ} (hρ : 0 < ρ) (U : Set Features) (hU : IsOpen U) (hFeat : range feat ⊆ U)
    (Q : Features × Amb → Fibre) (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Amb) ρ))
    (hQ₀ : ∀ p : Square, Q (feat p, 0) = 0)
    (hRecover : ∀ (p : Square) (y : P), ‖ι y - ι (u.map p)‖ < ρ →
      let x := Q (feat p, ι y - ι (u.map p))
      x ∈ ball (0 : Fibre) S.radius ∧ roundGraphSpatialCompactTube G φ u T (p, x) = y) :
    ∃ (slice : StripW1p δ (roundGraphSpatialPlanes G φ u T) 4 →L[ℝ] ℝ) (K : Point × Amb → ℝ),
      slice orbit = 1 ∧ ContDiff ℝ ∞ K ∧
      let F := fun (r : ℝ) (v : C(Square, P)) ↦ stripShiftIntegral K (1, 0) (ι ∘ stripMap v) r
      F 0 u.map = 0 ∧ HasDerivAt (fun r ↦ F r u.map) 1 0 ∧ Continuous (uncurry F) ∧
      Continuous (fun p : ℝ × C(Square, P) ↦ deriv (fun r ↦ F r p.2) p.1) ∧
      ∀ b ∈ S.region, (∀ z : Point, ‖ι (stripMap (S.map b) z) - ι (phys z)‖ < ρ / 2) →
        F 0 (S.map b) = slice b := by
  obtain ⟨β, hβ, hβc, ℓ, hβS, _, hNorm⟩ := S.exists_normalized_averagedSlice hδ hOrbit
  let slice := (SpatialStripTube.averagedValueFunctional β hβ.continuous hβc ℓ).comp S.fullBoundedValue
  obtain ⟨K, hK, hKS, hKQ⟩ := exists_roundGraphSpatialAveragedKernel G φ u T β hβ hβS ℓ hρ U hU hFeat Q hQ
  let e : Point := (1, 0)
  let c : Point → Amb := ι ∘ phys
  let v (m : C(Square, P)) : Point → Amb := ι ∘ stripMap m
  let F (r : ℝ) (m : C(Square, P)) := stripShiftIntegral K e (v m) r
  have hc : ContDiffOn ℝ ∞ c closedStrip :=
    ((sphereProductInclusion_contMDiff D).comp_contMDiffOn u.smooth).contDiffOn
  have hp : Continuous (fun z : Point ↦ (stripParameter z.1, chordParameter z.2)) :=
    (continuous_stripParameter.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)
  have hv : Continuous (uncurry v) :=
    (sphereProductInclusion_contMDiff D).continuous.comp
      (continuous_eval.comp (continuous_fst.prodMk (hp.comp continuous_snd)))
  have hdiag (z : Point) : K (z, c z) = 0 := by
    have hz : ‖c z - ι (phys z)‖ < ρ / 2 := by simpa [c] using half_pos hρ
    rw [hKQ z (c z) hz]
    change β z * ℓ (Q (feat (stripParameter z.1, chordParameter z.2), c z - c z)) = 0
    rw [sub_self, hQ₀, map_zero, mul_zero]
  have hRead := roundGraphSpatialTranslationOrbit_readout G φ u T S hTube orbit hRaw
  have hTS : tsupport K ⊆ (tsupport β) ×ˢ (univ : Set Amb) :=
    (isClosed_closure.prod isClosed_univ).closure_subset_iff.2
      (support_subset_iff'.2 fun p hp ↦ hKS p.1 p.2 (fun hs ↦ hp ⟨hs, mem_univ _⟩))
  have hId (z : Point) : fderiv ℝ K (z, c z) (-e, 0) = β z * ℓ (S.fullBoundedValue orbit z) := by
    by_cases hzS : z ∈ tsupport β
    · have hz := hβS hzS
      let J := fderiv ℝ K (z, c z)
      let w (r : ℝ) := z + r • e
      let a (r : ℝ) := ℓ (Q (χ z, ι (phys (w r)) - ι (phys z)))
      have hw₀ : w 0 = z := by simp [w]
      have hw : HasDerivAt w e 0 := by
        let L := ContinuousLinearMap.toSpanSingleton ℝ e
        simpa [L, w] using (L.hasFDerivAt.const_add z : HasFDerivAt _ L (0 : ℝ)).hasDerivAt
      have hc₀ := hc.contDiffAt (stripClosed_mem_nhds hz)
      have hcw := (hc₀.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hw hw₀.symm
      have hK₀ : HasFDerivAt K J (z, c z) := (hK.differentiable (by simp) _).hasFDerivAt
      have hVert := hK₀.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const (0 : ℝ) z).prodMk hcw)
        (Prod.ext rfl (congrArg c hw₀.symm))
      have hDiag := hK₀.comp_hasDerivAt_of_eq 0 (hw.prodMk hcw)
        (Prod.ext hw₀.symm (congrArg c hw₀.symm))
      have hConst : (fun r : ℝ ↦ K (w r, c (w r))) = fun _ ↦ 0 := funext fun r ↦ hdiag (w r)
      have hDzero : HasDerivAt (fun r : ℝ ↦ K (w r, c (w r))) 0 0 := by
        rw [hConst]
        exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
      have hJV : J (e, fderiv ℝ c z e) = 0 := hDiag.unique hDzero
      have hJa : J (-e, 0) = J (0, fderiv ℝ c z e) := by
        have hAdd : (e, fderiv ℝ c z e) + (-e, (0 : Amb)) = (0, fderiv ℝ c z e) := by simp
        rw [← hAdd, map_add, hJV, zero_add]
      have hvnear : ∀ᶠ r in 𝓝 (0 : ℝ), ‖c (w r) - c z‖ < ρ / 2 := by
        have hCw : ContinuousAt (fun r : ℝ ↦ ‖c (w r) - c z‖) 0 :=
          (hcw.continuousAt.sub continuousAt_const).norm
        have h₀ : ‖c (w 0) - c z‖ < ρ / 2 := by simpa [hw₀] using half_pos hρ
        exact hCw (isOpen_Iio.mem_nhds h₀)
      have heq : (fun r ↦ K (z, c (w r))) =ᶠ[𝓝 (0 : ℝ)] (fun r ↦ β z * a r) := by
        filter_upwards [hvnear] with r hr
        exact hKQ z (c (w r)) hr
      have hh := (roundGraphSpatialPointPhase_realization G φ u T S hTube hz ℓ hρ U hFeat Q hQ hRecover).2.2.2.2.2
      have hA : HasDerivAt a (ℓ (S.fullBoundedValue orbit z)) 0 := by
        rw [congrArg ℓ (hRead hz)]
        exact hh
      exact hJa.trans (hVert.unique ((hA.const_mul (β z)).congr_of_eventuallyEq heq))
    · rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hzS (hTS h).1), zero_apply,
        image_eq_zero_of_notMem_tsupport hzS, zero_mul]
  obtain ⟨hCont, hContD, hDeriv⟩ := stripShiftIntegral_hasDerivAt_continuous K
    (hK.of_le (by simp)) hβc hKS e v hv
  refine ⟨slice, K, hNorm, hK, ?_, ?_, hCont, ?_, ?_⟩
  · change F 0 u.map = 0
    simp only [F, stripShiftIntegral, zero_smul, add_zero]
    change (∫ z, K (z, c z)) = 0
    simp only [hdiag, integral_zero]
  · have h := hDeriv 0 u.map
    have he : (∫ z, fderiv ℝ K (z - (0 : ℝ) • e, v u.map z) (-e, 0)) = 1 := by
      simp only [zero_smul, sub_zero]
      change (∫ z, fderiv ℝ K (z, c z) (-e, 0)) = 1
      simp_rw [hId]
      exact (SpatialStripTube.averagedValueFunctional_apply β hβ.continuous hβc ℓ _).symm.trans hNorm
    rw [he] at h
    exact h
  · have hEq : (fun p : ℝ × C(Square, P) ↦ deriv (fun r ↦ F r p.2) p.1) =
        fun p ↦ ∫ z, fderiv ℝ K (z - p.1 • e, v p.2 z) (-e, 0) :=
      funext fun p ↦ (hDeriv p.1 p.2).deriv
    change Continuous (fun p : ℝ × C(Square, P) ↦ deriv (fun r ↦ F r p.2) p.1)
    rw [hEq]
    exact hContD
  · intro b hb hclose
    change F 0 (S.map b) = slice b
    simp only [F, stripShiftIntegral, zero_smul, add_zero, slice, ContinuousLinearMap.comp_apply,
      SpatialStripTube.averagedValueFunctional_apply]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    by_cases hzS : z ∈ tsupport β
    · have hz := hβS hzS
      have hC : ‖ι (stripMap (S.map b) z) - ι (phys z)‖ < ρ := (hclose z).trans (half_lt_self hρ)
      have hpq := (roundGraphSpatialPointPhase_realization G φ u T S hTube hz ℓ hρ U hFeat Q hQ hRecover).2.2.2.2.1
        b hb hC
      exact (hKQ z (v (S.map b) z) (hclose z)).trans (congrArg (β z * ·) hpq)
    · change K (z, v (S.map b) z) = β z * ℓ (S.fullBoundedValue b z)
      rw [hKS _ _ hzS, image_eq_zero_of_notMem_tsupport hzS, zero_mul]

end JainFirst.Floer.V4

