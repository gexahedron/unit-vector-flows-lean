module

public import JainFirst.Pairwise.NativeOrdinaryPhasePositionPoint
public import JainFirst.Analysis.StripShiftIntegral
public import JainFirst.Floer.StripParameterTopology
public import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.SliceStationaryStrips
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.ContinuousMap.Compact

/-! A smooth ambient kernel for an arbitrary supplied normalized ordinary
component phase test. No phase, frame, tube or stage is changed. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.NativeOrdinaryPhasePosition

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open JainFirst.Native.Slice.Block (continuous_stripParameter stripClosed_mem_nhds)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 140000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {A : StripData (sphereProductForm (Dart E))} {stage : Finset E}
  {input output : mixedStageChord G A stage} (u : Strip A input output)
  (T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened axes))
  {δ : ℝ}

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Ambient" => (D → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ι" => sphereProductInclusion D
local notation "coreMap" => MixedStageCompatibleCoreMap.ofStrip G u
local notation "feat" => mixedStageCompatibleCoreSpatialFeatures G axes coreMap T
local notation "χ" => mixedStageCompatibleCoreSpatialFeatureMap G axes coreMap T
local notation "phys" => stripMap u.map

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

omit [Fintype V] [DecidableEq E] in
/-- A smooth physical observation agrees with the exact finite-coordinate
inverse near the entire original strip. Its source support is interior. -/
theorem exists_ordinarySpatialAveragedKernel
    (β : Point → ℝ) (hβ : ContDiff ℝ ∞ β) (hSupp : tsupport β ⊆ Floer.openStrip)
    (ℓ : Fibre →L[ℝ] ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (U : Set Features) (hU : IsOpen U)
    (hFeat : range (mixedStageCompatibleCoreSpatialFeatures G axes
      (MixedStageCompatibleCoreMap.ofStrip G u) T) ⊆ U)
    (Q : Features × Ambient → Fibre)
    (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Ambient) ρ)) :
    ∃ K : Point × Ambient → ℝ, ContDiff ℝ ∞ K ∧
      (∀ z y, z ∉ tsupport β → K (z,y) = 0) ∧
      ∀ z y, ‖y - ι (stripMap u.map z)‖ < ρ / 2 →
        K (z,y) = β z * ℓ (Q
          (mixedStageCompatibleCoreSpatialFeatureMap G axes
            (MixedStageCompatibleCoreMap.ofStrip G u) T z,
            y - ι (stripMap u.map z))) := by
  let m := MixedStageCompatibleCoreMap.ofStrip G u
  let feature := mixedStageCompatibleCoreSpatialFeatures G axes m T
  let featureMap := mixedStageCompatibleCoreSpatialFeatureMap G axes m T
  let K₀ := range feature ×ˢ closedBall (0 : Ambient) (ρ / 2)
  let : ProperSpace Ambient := FiniteDimensional.proper ℝ Ambient
  let : ProperSpace (Features × Ambient) := FiniteDimensional.proper ℝ (Features × Ambient)
  have hK₀ : IsCompact K₀ :=
    (isCompact_range feature.continuous).prod (isCompact_closedBall (0 : Ambient) (ρ / 2))
  have hKU : K₀ ⊆ U ×ˢ ball (0 : Ambient) ρ :=
    prod_mono hFeat (closedBall_subset_ball (half_lt_self hρ))
  obtain ⟨Q',hQ',_,_,_,hEq⟩ :=
    hQ.exists_contDiff_eventuallyEq_on_isCompact hK₀ (hU.prod isOpen_ball) hKU
  let c : Point → Ambient := ι ∘ stripMap u.map
  let R (p : Point × Ambient) := (featureMap p.1,p.2 - c p.1)
  let K (p : Point × Ambient) := β p.1 • ℓ (Q' (R p))
  have hc : ContDiffOn ℝ ∞ c Floer.closedStrip :=
    ((sphereProductInclusion_contMDiff D).comp_contMDiffOn u.smooth).contDiffOn
  let B := Floer.openStrip ×ˢ (univ : Set Ambient)
  have hB : IsOpen B := (isOpen_Ioo.preimage continuous_snd).prod isOpen_univ
  have hMaps : MapsTo (Prod.fst : Point × Ambient → Point) B Floer.closedStrip :=
    fun _ hz ↦ Ioo_subset_Icc_self hz.1
  have hR : ContDiffOn ℝ ∞ R B :=
    ((contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes m T).comp
      contDiff_fst.contDiffOn hMaps).prodMk
        (contDiff_snd.contDiffOn.sub (hc.comp contDiff_fst.contDiffOn hMaps))
  have hConc : ContDiffOn ℝ ∞ (fun z : Point × Ambient ↦ ℓ (Q' (R z))) B :=
    ℓ.contDiff.comp_contDiffOn (hQ'.comp_contDiffOn hR)
  have hβB : tsupport (β ∘ (Prod.fst : Point × Ambient → Point)) ⊆ B := by
    intro p hp
    exact ⟨hSupp (tsupport_comp_subset_preimage β continuous_fst hp),mem_univ _⟩
  have hK : ContDiff ℝ ∞ K := hConc.contDiff_smul_of_tsupport_subset hB
    (hβ.comp contDiff_fst).contDiffOn hβB
  refine ⟨K,hK,fun z y hz ↦ ?_,fun z y hy ↦ ?_⟩
  · change β z • ℓ (Q' (R (z,y))) = 0
    rw [image_eq_zero_of_notMem_tsupport hz,zero_smul]
  · have hPoint : R (z,y) ∈ K₀ :=
      ⟨mem_range_self (stripParameter z.1,chordParameter z.2),
        mem_closedBall_zero_iff.mpr hy.le⟩
    change β z * ℓ (Q' (R (z,y))) = β z * ℓ (Q (R (z,y)))
    rw [(hEq _ hPoint).self_of_nhds]


variable (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
  (mixedStageCompatibleCoreSpatialPlanes G φ axes (MixedStageCompatibleCoreMap.ofStrip G u) T))
  (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes
    (MixedStageCompatibleCoreMap.ofStrip G u) T)

include hTube in
/-- The supplied compact test has a globally smooth scalar realization whose shift
phase and shift derivative are continuous on physical maps with the compact-open
topology. No new test or phase functional is selected. -/
theorem exists_ordinarySpatialFixedTestKernel
    (β : Point → ℝ) (hβ : ContDiff ℝ ∞ β) (hβc : HasCompactSupport β)
    (hβS : tsupport β ⊆ openStrip) (ℓ : Fibre →L[ℝ] ℝ)
    (hNorm : (∫ z, β z * ℓ (mixedStageCompatibleCoreTranslationField G φ axes u T z)) = 1)
    {ρ : ℝ} (hρ : 0 < ρ) (U : Set Features) (hU : IsOpen U) (hFeat : range feat ⊆ U)
    (Q : Features × Amb → Fibre) (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Amb) ρ))
    (hQ₀ : ∀ p : Square, Q (feat p, 0) = 0)
    (hRecover : ∀ (p : Square) (y : P), ‖ι y - ι (u.map p)‖ < ρ →
      let x := Q (feat p, ι y - ι (u.map p))
      x ∈ ball (0 : Fibre) S.radius ∧ mixedStageCompatibleCoreSpatialCompactTube G φ axes coreMap T (p, x) = y) :
    ∃ K : Point × Amb → ℝ,
      ContDiff ℝ ∞ K ∧
      (∀ z y, z ∉ tsupport β → K (z, y) = 0) ∧
      (∀ z y, ‖y - ι (phys z)‖ < ρ / 2 →
        K (z, y) = β z * ℓ (Q (χ z, y - ι (phys z)))) ∧
      let m₀ : C(Point, P) := ⟨phys, u.map.continuous.comp
        ((Floer.continuous_stripParameter.comp continuous_fst).prodMk
          (continuous_projIcc.comp continuous_snd))⟩
      let F := fun (r : ℝ) (m : C(Point, P)) ↦ stripShiftIntegral K (1, 0) (ι ∘ m) r
      F 0 m₀ = 0 ∧ HasDerivAt (fun r ↦ F r m₀) 1 0 ∧ Continuous (uncurry F) ∧
      Continuous (fun p : ℝ × C(Point, P) ↦ deriv (fun r ↦ F r p.2) p.1) ∧
      (∀ a m, DifferentiableAt ℝ (fun r ↦ F r m) a) := by
  obtain ⟨K, hK, hKS, hKQ⟩ := exists_ordinarySpatialAveragedKernel G axes u T β hβ hβS ℓ hρ U hU hFeat Q hQ
  let e : Point := (1, 0)
  let c : Point → Amb := ι ∘ phys
  let m₀ : C(Point, P) := ⟨phys, u.map.continuous.comp
    ((Floer.continuous_stripParameter.comp continuous_fst).prodMk
      (continuous_projIcc.comp continuous_snd))⟩
  let v (m : C(Point, P)) : Point → Amb := ι ∘ m
  let F (r : ℝ) (m : C(Point, P)) := stripShiftIntegral K e (v m) r
  have hc : ContDiffOn ℝ ∞ c closedStrip :=
    ((sphereProductInclusion_contMDiff (Dart E)).comp_contMDiffOn u.smooth).contDiffOn
  have hv : Continuous (uncurry v) :=
    (sphereProductInclusion_contMDiff (Dart E)).continuous.comp continuous_eval
  have hdiag (z : Point) : K (z, c z) = 0 := by
    have hz : ‖c z - ι (phys z)‖ < ρ / 2 := by simpa [c] using half_pos hρ
    rw [hKQ z (c z) hz]
    change β z * ℓ (Q (feat (stripParameter z.1, chordParameter z.2), c z - c z)) = 0
    rw [sub_self, hQ₀, map_zero, mul_zero]
  have hTS : tsupport K ⊆ (tsupport β) ×ˢ (univ : Set Amb) :=
    (isClosed_closure.prod isClosed_univ).closure_subset_iff.2
      (support_subset_iff'.2 fun p hp ↦ hKS p.1 p.2 (fun hs ↦ hp ⟨hs, mem_univ _⟩))
  have hId (z : Point) : fderiv ℝ K (z, c z) (-e, 0) = β z * ℓ (mixedStageCompatibleCoreTranslationField G φ axes u T z) := by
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
      have hh := (ordinarySpatialPointPhase_realization G φ axes u T S hTube hz ℓ hρ U hFeat Q hQ hRecover).2.2.2.2.2
      have hA : HasDerivAt a (ℓ (mixedStageCompatibleCoreTranslationField G φ axes u T z)) 0 := by
        rw [mixedStageCompatibleCoreTranslationField_eq_mfderiv G φ axes u T S hTube hz]
        exact hh
      exact hJa.trans (hVert.unique ((hA.const_mul (β z)).congr_of_eventuallyEq heq))
    · rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hzS (hTS h).1), zero_apply,
        image_eq_zero_of_notMem_tsupport hzS, zero_mul]
  obtain ⟨hCont, hContD, hDeriv⟩ := stripShiftIntegral_hasDerivAt_continuous K
    (hK.of_le (by simp)) hβc hKS e v hv
  refine ⟨K, hK, hKS, hKQ, ?_, ?_, hCont, ?_, ?_⟩
  · change F 0 m₀ = 0
    simp only [F, stripShiftIntegral, zero_smul, add_zero]
    change (∫ z, K (z, c z)) = 0
    simp only [hdiag, integral_zero]
  · have h := hDeriv 0 m₀
    have he : (∫ z, fderiv ℝ K (z - (0 : ℝ) • e, v m₀ z) (-e, 0)) = 1 := by
      simp only [zero_smul, sub_zero]
      change (∫ z, fderiv ℝ K (z, c z) (-e, 0)) = 1
      simp_rw [hId]
      exact hNorm
    rw [he] at h
    exact h
  · have hEq : (fun p : ℝ × C(Point, P) ↦ deriv (fun r ↦ F r p.2) p.1) =
        fun p ↦ ∫ z, fderiv ℝ K (z - p.1 • e, v p.2 z) (-e, 0) :=
      funext fun p ↦ (hDeriv p.1 p.2).deriv
    change Continuous (fun p : ℝ × C(Point, P) ↦ deriv (fun r ↦ F r p.2) p.1)
    rw [hEq]
    exact hContD
  · exact fun a m ↦ (hDeriv a m).differentiableAt

end JainFirst.Pairwise.NativeOrdinaryPhasePosition
