module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialTranslationField
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialTranslationField
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientIdentification
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialRecovery
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Native.BlockF2ClosedCore
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# A local physical phase for the native translation slice

At an interior point, the actual inverse displacement coordinates read
one scalar phase in the target. Its value is the bounded native slice
and its derivative along the central physical translation is one.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 125000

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
local notation "phys" => stripMap u.map

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (S : SpatialStripTube (sphereProductModel (Dart E)) (M := (Dart E → UnitSphere)) δ
  (roundGraphSpatialPlanes G φ u T))
  (hTube : S.compactTube = roundGraphSpatialCompactTube G φ u T)

include hTube in
/-- The actual recovery function gives a smooth scalar phase near the
chosen interior point. On regional states it agrees with the bounded
point slice. Its derivative along the actual central shift is the
readout of the physical longitudinal tangent. -/
theorem roundGraphSpatialPointPhase_realization {z : Point} (hz : z ∈ openStrip)
    (ℓ : Fibre →L[ℝ] ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (U : Set Features) (hFeat : range feat ⊆ U)
    (Q : Features × Amb → Fibre) (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Amb) ρ))
    (hRecover : ∀ (p : Square) (y : P), ‖ι y - ι (u.map p)‖ < ρ →
      let x := Q (feat p, ι y - ι (u.map p))
      x ∈ ball (0 : Fibre) S.radius ∧ roundGraphSpatialCompactTube G φ u T (p, x) = y) :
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
  let A := roundGraphSpatialAmbient G φ u
  let f := fun x : Fibre ↦ A (feat p, x)
  have hc : z ∈ closedStrip := Ioo_subset_Icc_self hz
  have hcentre : τ 0 = phys z := roundGraphSpatialTube_centre G φ u T S hTube z
  have hι := sphereProductInclusion_contMDiff D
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
  have hfEq (x : Fibre) : f x = ι (τ x) := roundGraphSpatialAmbient_eq_tube G φ u T S hTube z x
  have hf0 : f 0 = c z := (hfEq 0).trans (congrArg ι hcentre)
  let df : Fibre →L[ℝ] Amb := fiberDerivative A (feat p, 0)
  have hf : HasFDerivAt f df 0 := hasFDerivAt_fiberDerivative A
    ((contDiff_roundGraphSpatialAmbient G φ u).differentiable (by simp) (feat p, 0))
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
    spatialTube_frame_zero G φ u T S hc
  have hTrace := roundGraphSpatialVertical_eq_tube G φ u T S hTube z 0 (mem_ball_self S.radius_pos) ξ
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

end JainFirst.Floer.V4

