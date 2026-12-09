module

public import JainFirst.Analysis.StripShiftIntegral
public import JainFirst.Pairwise.TrineSpatialAveragedKernel
public import JainFirst.Pairwise.TrineSpatialPointPhase
public import JainFirst.Floer.V4.PairExistence.SpatialStripAveragedSlice
import all JainFirst.Pairwise.TrineSpatialResidualDomain
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.SliceStationaryStrips
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.ContinuousMap.Compact

/-!
# The actual trine averaged phase on the original weighted tube

For every nonstationary actual trine strip, the physical longitudinal
field constructs a normalized scalar phase. Its pullback to the actual
weighted tube is one bounded linear functional. The phase and its shift
derivative are jointly continuous on all compactified continuous maps.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open JainFirst.Native.Slice.Block (continuous_stripParameter stripClosed_mem_nhds)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 140000

local notation "P" => TrineProduct
local notation "Iₛ" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Amb" => (Fin 3 → Vec3)
local notation "Features" => TrineSpatialFeatures
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ι" => trineSpatialInclusion

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map)) {δ : ℝ}

local notation "feat" => trineSpatialFeatures u.map T
local notation "χ" => trineSpatialResidualFeatureMap u.map T
local notation "phys" => stripMap u.map
local notation "ν" => (volume.restrict openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (S : SpatialStripTube Iₛ (M := P) δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))
  (hTube : S.compactTube = trineSpatialCompactTube u.map T)

include hTube in
/-- The retained chart has a normalized bounded averaged slice and the
corresponding physical phase on all continuous compactified maps. The
shift derivative has the same compact-open continuity as the phase. -/
theorem exists_trineSpatialAveragedPhase (hu : u.Nonstationary)
    {ρ : ℝ} (hρ : 0 < ρ) (U : Set Features) (hU : IsOpen U) (hFeat : range feat ⊆ U)
    (Q : Features × Amb → Fibre) (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Amb) ρ))
    (hQ₀ : ∀ p : Square, Q (feat p, 0) = 0)
    (hRecover : ∀ (p : Square) (y : P), ‖ι y - ι (u.map p)‖ < ρ →
      let x := Q (feat p, ι y - ι (u.map p))
      x ∈ ball (0 : Fibre) S.radius ∧ trineSpatialCompactTube u.map T (p, x) = y) :
    ∃ (slice : StripW1p δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)) 4 →L[ℝ] ℝ) (K : Point × Amb → ℝ),
      ContDiff ℝ ∞ K ∧
      (∀ orbit : StripW1p δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)) 4,
        EqOn (S.fullBoundedValue orbit : Point → Fibre) (trineSpatialNativeTranslationField u T) openStrip →
        slice orbit = 1) ∧
      let F := fun (r : ℝ) (v : C(Square, P)) ↦ stripShiftIntegral K (1, 0) (ι ∘ stripMap v) r
      F 0 u.map = 0 ∧ HasDerivAt (fun r ↦ F r u.map) 1 0 ∧ Continuous (uncurry F) ∧
      Continuous (fun p : ℝ × C(Square, P) ↦ deriv (fun r ↦ F r p.2) p.1) ∧
      (∀ a m, DifferentiableAt ℝ (fun r ↦ F r m) a) ∧
      ∀ b ∈ S.region, (∀ z : Point, ‖ι (stripMap (S.map b) z) - ι (phys z)‖ < ρ / 2) →
        F 0 (S.map b) = slice b := by
  obtain ⟨β, hβ, hβc, ℓ, hβS, _, hNorm⟩ :=
    exists_trineSpatialNativeTranslationTest u T S hTube hu
  let slice := (SpatialStripTube.averagedValueFunctional β hβ.continuous hβc ℓ).comp S.fullBoundedValue
  obtain ⟨K, hK, hKS, hKQ⟩ := exists_trineSpatialAveragedKernel u T β hβ hβS ℓ hρ U hU hFeat Q hQ
  let e : Point := (1, 0)
  let c : Point → Amb := ι ∘ phys
  let v (m : C(Square, P)) : Point → Amb := ι ∘ stripMap m
  let F (r : ℝ) (m : C(Square, P)) := stripShiftIntegral K e (v m) r
  have hc : ContDiffOn ℝ ∞ c closedStrip :=
    ((contMDiff_trineSpatialInclusion).comp_contMDiffOn u.smooth).contDiffOn
  have hp : Continuous (fun z : Point ↦ (stripParameter z.1, chordParameter z.2)) :=
    (Floer.continuous_stripParameter.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)
  have hv : Continuous (uncurry v) :=
    (contMDiff_trineSpatialInclusion).continuous.comp
      (continuous_eval.comp (continuous_fst.prodMk (hp.comp continuous_snd)))
  have hdiag (z : Point) : K (z, c z) = 0 := by
    have hz : ‖c z - ι (phys z)‖ < ρ / 2 := by simpa [c] using half_pos hρ
    rw [hKQ z (c z) hz]
    change β z * ℓ (Q (feat (stripParameter z.1, chordParameter z.2), c z - c z)) = 0
    rw [sub_self, hQ₀, map_zero, mul_zero]
  have hTS : tsupport K ⊆ (tsupport β) ×ˢ (univ : Set Amb) :=
    (isClosed_closure.prod isClosed_univ).closure_subset_iff.2
      (support_subset_iff'.2 fun p hp ↦ hKS p.1 p.2 (fun hs ↦ hp ⟨hs, mem_univ _⟩))
  have hId (z : Point) : fderiv ℝ K (z, c z) (-e, 0) = β z * ℓ (trineSpatialNativeTranslationField u T z) := by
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
      have hh := (trineSpatialPointPhase_realization u T S hTube hz ℓ hρ U hFeat Q hQ hRecover).2.2.2.2.2
      have hA : HasDerivAt a (ℓ (trineSpatialNativeTranslationField u T z)) 0 := by
        rw [trineSpatialNativeTranslationField_eq_mfderiv u T S hTube hz]
        exact hh
      exact hJa.trans (hVert.unique ((hA.const_mul (β z)).congr_of_eventuallyEq heq))
    · rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hzS (hTS h).1), zero_apply,
        image_eq_zero_of_notMem_tsupport hzS, zero_mul]
  obtain ⟨hCont, hContD, hDeriv⟩ := stripShiftIntegral_hasDerivAt_continuous K
    (hK.of_le (by simp)) hβc hKS e v hv
  refine ⟨slice, K, hK, ?_, ?_, ?_, hCont, ?_, ?_, ?_⟩
  · intro orbit hRead
    change (∫ z, β z * ℓ (S.fullBoundedValue orbit z)) = 1
    have he : (fun z ↦ β z * ℓ (S.fullBoundedValue orbit z)) =
        fun z ↦ β z * ℓ (trineSpatialNativeTranslationField u T z) := by
      funext z
      by_cases hz : z ∈ tsupport β
      · rw [hRead (hβS hz)]
      · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, zero_mul]
    rw [he]
    exact hNorm
  · change F 0 u.map = 0
    simp only [F, stripShiftIntegral, zero_smul, add_zero]
    change (∫ z, K (z, c z)) = 0
    simp only [hdiag, integral_zero]
  · have h := hDeriv 0 u.map
    have he : (∫ z, fderiv ℝ K (z - (0 : ℝ) • e, v u.map z) (-e, 0)) = 1 := by
      simp only [zero_smul, sub_zero]
      change (∫ z, fderiv ℝ K (z, c z) (-e, 0)) = 1
      simp_rw [hId]
      exact hNorm
    rw [he] at h
    exact h
  · have hEq : (fun p : ℝ × C(Square, P) ↦ deriv (fun r ↦ F r p.2) p.1) =
        fun p ↦ ∫ z, fderiv ℝ K (z - p.1 • e, v p.2 z) (-e, 0) :=
      funext fun p ↦ (hDeriv p.1 p.2).deriv
    change Continuous (fun p : ℝ × C(Square, P) ↦ deriv (fun r ↦ F r p.2) p.1)
    rw [hEq]
    exact hContD
  · exact fun a m ↦ (hDeriv a m).differentiableAt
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
      have hpq := (trineSpatialPointPhase_realization u T S hTube hz ℓ hρ U hFeat Q hQ hRecover).2.2.2.2.1
        b hb hC
      exact (hKQ z (v (S.map b) z) (hclose z)).trans (congrArg (β z * ·) hpq)
    · change K (z, v (S.map b) z) = β z * ℓ (S.fullBoundedValue b z)
      rw [hKS _ _ hzS, image_eq_zero_of_notMem_tsupport hzS, zero_mul]

end JainFirst.Pairwise.TrineAmbient
