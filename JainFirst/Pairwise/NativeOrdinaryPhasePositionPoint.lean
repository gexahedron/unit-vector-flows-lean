module

public import JainFirst.Pairwise.MixedStageCompatibleCoreTranslationField
public import JainFirst.Unconditional.StageRegularity.Frame.SpatialRecovery
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientIdentification
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Native.BlockF2ClosedCore
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-! The derivative of the literal inverse displacement at every ordinary
component, including the empty stage. The given frame and tube remain fixed. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.NativeOrdinaryPhasePosition

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 125000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {A : StripData (sphereProductForm (Dart E))} {stage : Finset E}
  {input output : mixedStageChord G A stage} (u : Strip A input output)
  (T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened axes))
  {δ : ℝ}

local notation "P" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (Dart E → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ι" => sphereProductInclusion (Dart E)
local notation "m" => MixedStageCompatibleCoreMap.ofStrip G u
local notation "feat" => mixedStageCompatibleCoreSpatialFeatures G axes m T
local notation "phys" => stripMap u.map

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
  (mixedStageCompatibleCoreSpatialPlanes G φ axes (MixedStageCompatibleCoreMap.ofStrip G u) T))
  (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes
    (MixedStageCompatibleCoreMap.ofStrip G u) T)

private theorem ordinarySpatialTube_frame_zero {z : Point} (hz : z ∈ closedStrip) :
    (S.frame 0 z : Fibre ≃L[ℝ] Fibre) = S.tube_frame z 0 (mem_ball_self S.radius_pos) := by
  classical
  have h := S.frame_eq_tubeFrame (S.core_subset_region S.zero_mem_core) hz
  let E₀ (a : Fibre) : Fibre ≃L[ℝ] Fibre :=
    if ha : a ∈ ball 0 S.radius then S.tube_frame z a ha else ContinuousLinearEquiv.refl ℝ Fibre
  have he (a : Fibre) (ha : a ∈ ball 0 S.radius) : E₀ a = S.tube_frame z a ha := by
    simp only [E₀, dite_eq_left ha]
  have hzero : S.value 0 (⟨z, hz⟩ : ClosedStripDomain) = 0 := by simp
  rw [h, ← he _ (S.value_ball (S.core_subset_region S.zero_mem_core) ⟨z, hz⟩), hzero,
    he 0 (mem_ball_self S.radius_pos)]

include hTube in
/-- The actual recovery function gives a smooth scalar phase near the
chosen interior point. On regional states it agrees with the bounded
point slice. Its derivative along the actual central shift is the
readout of the physical longitudinal tangent. -/
theorem ordinarySpatialPointPhase_realization {z : Point} (hz : z ∈ openStrip)
    (ℓ : Fibre →L[ℝ] ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (U : Set Features) (hFeat : range feat ⊆ U)
    (Q : Features × Amb → Fibre) (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Amb) ρ))
    (hRecover : ∀ (p : Square) (y : P), ‖ι y - ι (u.map p)‖ < ρ →
      let x := Q (feat p, ι y - ι (u.map p))
      x ∈ ball (0 : Fibre) S.radius ∧ mixedStageCompatibleCoreSpatialCompactTube G φ axes m T (p, x) = y) :
    let p := (stripParameter z.1, chordParameter z.2)
    let Ω := {y : P | ‖ι y - ι (phys z)‖ < ρ}
    let phase := fun y : P ↦ ℓ (Q (feat p, ι y - ι (phys z)))
    IsOpen Ω ∧ phys z ∈ Ω ∧ ContMDiffOn Iₛ 𝓘(ℝ, ℝ) ∞ phase Ω ∧ phase (phys z) = 0 ∧
    (∀ b ∈ S.region, stripMap (S.map b) z ∈ Ω →
      phase (stripMap (S.map b) z) = ℓ (S.fullBoundedValue b z)) ∧
    HasDerivAt (fun r : ℝ ↦ phase (phys (z + r • (1, 0))))
      (ℓ ((S.frame 0 z : Fibre ≃L[ℝ] Fibre) (mfderiv 𝓘(ℝ, Point) Iₛ phys z (1, 0)))) 0 := by
  let p : Square := (stripParameter z.1, chordParameter z.2)
  let c : Point → Amb := ι ∘ phys
  let Ω := {y : P | ‖ι y - c z‖ < ρ}
  let Ωa := {y : Amb | ‖y - c z‖ < ρ}
  let q : Amb → Fibre := fun y ↦ Q (feat p, y - c z)
  let phase := fun y : P ↦ ℓ (q (ι y))
  let τ := fun x : Fibre ↦ S.tube (z, x)
  let A := mixedStageCompatibleCoreSpatialAmbient G φ axes m
  let f := fun x : Fibre ↦ A (feat p, x)
  have hc : z ∈ closedStrip := Ioo_subset_Icc_self hz
  have hcentre : τ 0 = phys z := mixedStageCompatibleCoreTranslationTube_centre G φ axes u T S hTube z
  have hι := sphereProductInclusion_contMDiff (Dart E)
  have ho : IsOpen Ω := isOpen_lt (hι.continuous.sub continuous_const).norm continuous_const
  have h0 : phys z ∈ Ω := by
    change ‖c z - c z‖ < ρ
    rwa [sub_self, norm_zero]
  have hτq (y : P) (hy : y ∈ Ω) : q (ι y) ∈ ball (0 : Fibre) S.radius ∧ τ (q (ι y)) = y := by
    obtain ⟨hb, he⟩ := hRecover p y hy
    refine ⟨hb, ?_⟩
    change S.tube (z, q (ι y)) = y
    rwa [← S.compactTube_pullback, hTube]
  have hq0 : q (c z) = 0 := by
    obtain ⟨hb, he⟩ := hτq (phys z) h0
    exact S.tube_injective z hb (mem_ball_self S.radius_pos) (he.trans hcentre.symm)
  have hQamb : ContDiffOn ℝ ∞ q Ωa := by
    have hMaps : MapsTo (fun y : Amb ↦ (feat p, y - c z)) Ωa (U ×ˢ ball (0 : Amb) ρ) :=
      fun _ hy ↦ ⟨hFeat (mem_range_self p), mem_ball_zero_iff.2 hy⟩
    exact hQ.comp (contDiff_const.prodMk (contDiff_id.sub contDiff_const)).contDiffOn hMaps
  have hphase : ContMDiffOn Iₛ 𝓘(ℝ, ℝ) ∞ phase Ω :=
    ℓ.contDiff.contMDiff.comp_contMDiffOn (hQamb.contMDiffOn.comp hι.contMDiffOn (fun _ hy ↦ hy))
  refine ⟨ho, h0, hphase, ?_, ?_, ?_⟩
  · change ℓ (q (c z)) = 0
    rw [hq0, map_zero]
  · intro b hb hm
    have hbval : S.fullBoundedValue b z ∈ ball (0 : Fibre) S.radius := S.value_ball hb _
    have heq : stripMap (S.map b) z = τ (S.fullBoundedValue b z) := by
      rw [S.stripMap_eq_tube hb hc, S.fullBoundedValue_apply,
        show closedStripValuePoint z = ⟨z, hc⟩ from Subtype.ext (closedStripValuePoint_coe hc)]
    obtain ⟨hqball, hq⟩ := hτq _ hm
    exact congrArg ℓ (S.tube_injective z hqball hbval (hq.trans heq))
  have hfEq (x : Fibre) : f x = ι (τ x) := mixedStageCompatibleCoreSpatialAmbient_eq_tube G φ axes m T S hTube z x
  have hf0 : f 0 = c z := (hfEq 0).trans (congrArg ι hcentre)
  let df : Fibre →L[ℝ] Amb := fiberDerivative A (feat p, 0)
  have hf : HasFDerivAt f df 0 := hasFDerivAt_fiberDerivative A
    ((contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes m).differentiable (by simp) (feat p, 0))
  have hDomain : IsOpen Ωa := isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
  have hcentA : c z ∈ Ωa := by
    change ‖c z - c z‖ < ρ
    rwa [sub_self, norm_zero]
  have hNear : ∀ᶠ x in 𝓝 (0 : Fibre), f x ∈ Ωa :=
    hf.continuousAt (hDomain.mem_nhds (hf0.symm ▸ hcentA))
  have hInv : q ∘ f =ᶠ[𝓝 (0 : Fibre)] (id : Fibre → Fibre) := by
    have hBall : ∀ᶠ x in 𝓝 (0 : Fibre), x ∈ ball (0 : Fibre) S.radius :=
      isOpen_ball.mem_nhds (mem_ball_self S.radius_pos)
    filter_upwards [hNear, hBall] with x hx hxBall
    have hy : τ x ∈ Ω := by
      change ‖ι (τ x) - c z‖ < ρ
      rw [← hfEq x]
      exact hx
    obtain ⟨hqx, he⟩ := hτq (τ x) hy
    change q (f x) = x
    rw [hfEq x]
    exact S.tube_injective z hqx hxBall he
  let dq : Amb →L[ℝ] Fibre := fderiv ℝ q (c z)
  have hqD : HasFDerivAt q dq (c z) :=
    ((hQamb.contDiffAt (hDomain.mem_nhds hcentA)).differentiableAt (by simp)).hasFDerivAt
  have hqD' : HasFDerivAt q dq (f 0) := hf0.symm ▸ hqD
  have hComp := (hqD'.comp 0 hf).unique ((hasFDerivAt_id (0 : Fibre)).congr_of_eventuallyEq hInv)
  let dp : Point →L[ℝ] Fibre := mfderiv 𝓘(ℝ, Point) Iₛ phys z
  let dι (x : P) : Fibre →L[ℝ] Amb := mfderiv Iₛ 𝓘(ℝ, Amb) ι x
  let dC : Point →L[ℝ] Amb := fderiv ℝ c z
  let e : Point := (1, 0)
  let ξ := (S.frame 0 z : Fibre ≃L[ℝ] Fibre) (dp e)
  have hPhys := (u.smooth.contMDiffAt (stripClosed_mem_nhds hz)).mdifferentiableAt (by simp)
  have hEmb := hι.mdifferentiableAt (by simp) (x := phys z)
  have hcD : HasFDerivAt c ((dι (phys z)).comp dp) z :=
    (hEmb.hasMFDerivAt.comp z hPhys.hasMFDerivAt).hasFDerivAt
  have hcd : dC e = dι (phys z) (dp e) :=
    congrArg (fun L : Point →L[ℝ] Amb ↦ L e) hcD.fderiv
  have hFrame : (S.frame 0 z : Fibre ≃L[ℝ] Fibre) = S.tube_frame z 0 (mem_ball_self S.radius_pos) :=
    ordinarySpatialTube_frame_zero G φ axes u T S hc
  have hTrace := mixedStageCompatibleCoreSpatialVertical_eq_tube G φ axes m T S hTube z 0 (mem_ball_self S.radius_pos) ξ
  have hE : df ξ = dC e := by
    calc
      df ξ = dι (τ 0) ((S.tube_frame z 0 (mem_ball_self S.radius_pos)).symm ξ) := hTrace
      _ = dι (τ 0) (dp e) := by
        let e₀ : Fibre ≃L[ℝ] Fibre := S.tube_frame z 0 (mem_ball_self S.radius_pos)
        have hξ : ξ = e₀ (dp e) := congrArg (fun f : Fibre ≃L[ℝ] Fibre ↦ f (dp e)) hFrame
        exact (congrArg (fun x : Fibre ↦ dι (τ 0) (e₀.symm x)) hξ).trans
          (congrArg (fun x : Fibre ↦ dι (τ 0) x) (e₀.symm_apply_apply (dp e)))
      _ = dι (phys z) (dp e) := congrArg (fun x : P ↦ dι x (dp e)) hcentre
      _ = dC e := hcd.symm
  have hPhaseD : dq (dC e) = ξ := by
    rw [← hE]
    exact congrArg (fun L : Fibre →L[ℝ] Fibre ↦ L ξ) hComp
  let w (r : ℝ) := z + r • e
  have hw0 : w 0 = z := by simp [w]
  have hw : HasDerivAt w e 0 := by
    let L := ContinuousLinearMap.toSpanSingleton ℝ e
    simpa [L, w] using (L.hasFDerivAt.const_add z : HasFDerivAt _ L (0 : ℝ)).hasDerivAt
  have hcDD : HasFDerivAt c dC z := hcD.differentiableAt.hasFDerivAt
  have hcw : HasDerivAt (c ∘ w) (dC e) 0 := hcDD.comp_hasDerivAt_of_eq 0 hw hw0.symm
  have hqcw := hqD.comp_hasDerivAt_of_eq 0 hcw (congrArg c hw0.symm)
  have hfinal := ℓ.hasFDerivAt.comp_hasDerivAt 0 hqcw
  change HasDerivAt (fun r : ℝ ↦ phase (phys (w r))) (ℓ (dq (dC e))) 0 at hfinal
  rw [hPhaseD] at hfinal
  exact hfinal

end JainFirst.Pairwise.NativeOrdinaryPhasePosition
