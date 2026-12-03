module

public import JainFirst.Pairwise.TrineSpatialInverseCoordinates
public import JainFirst.Floer.V4.PairExistence.SpatialStripMapTopology
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Native.SliceStationaryStrips
import all JainFirst.Floer.Strip
import Mathlib.Topology.ContinuousMap.Compact

/-! Continuous recovery of the original trine tube coordinates from native maps. -/

public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Native.Slice.Block (continuous_stripParameter)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000

private theorem exists_continuous_readout_of_compact_recovery
    {P A Z F K W : Type*}
    [TopologicalSpace P] [TopologicalSpace Z] [TopologicalSpace K] [CompactSpace K]
    [LocallyCompactSpace K] [TopologicalSpace W]
    [NormedAddCommGroup A] [NormedAddCommGroup F]
    (inclusion : C(P, A)) (feature : C(K, Z)) (center : C(K, P)) (η : C(W, K))
    (U : Set Z) {ρ : ℝ} (hρ : 0 < ρ) (Q : Z × A → F)
    (hRange : range feature ⊆ U) (hQ : ContinuousOn Q (U ×ˢ ball 0 ρ)) :
    ∃ O : Set C(K, P), IsOpen O ∧ center ∈ O ∧
      ∃ R : O → (W →ᵇ F), Continuous R ∧
        (∀ (m : O) (k : K), ‖inclusion (m.val k) - inclusion (center k)‖ < ρ) ∧
        ∀ (m : O) (w : W), R m w =
          Q (feature (η w), inclusion (m.val (η w)) - inclusion (center (η w))) := by
  let post : C(K, P) → C(K, A) := ContinuousMap.comp inclusion
  let O : Set C(K, P) := post ⁻¹' ball (post center) ρ
  have hO : IsOpen O := isOpen_ball.preimage (ContinuousMap.continuous_postcomp inclusion)
  have h0 : center ∈ O := mem_ball_self hρ
  let diff (p : O × K) : A := inclusion (p.1.val p.2) - inclusion (center p.2)
  have hEval : Continuous (fun p : C(K, P) × K ↦ p.1 p.2) := continuous_eval
  have hDiff : Continuous diff :=
    (inclusion.continuous.comp (hEval.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))).sub
      ((inclusion.comp center).continuous.comp continuous_snd)
  have hDist (m : O) (k : K) : ‖inclusion (m.val k) - inclusion (center k)‖ < ρ := by
    have hmem : dist (post m.val) (post center) < ρ := m.property
    have hv := (ContinuousMap.dist_apply_le_dist (f := post m.val) (g := post center) k).trans_lt hmem
    simpa only [post, ContinuousMap.comp_apply, dist_eq_norm] using hv
  let fn (p : O × K) : F := Q (feature p.2, diff p)
  have hMaps (p : O × K) : (feature p.2, diff p) ∈ U ×ˢ ball (0 : A) ρ := by
    exact ⟨hRange (mem_range_self p.2), mem_ball_zero_iff.mpr (hDist p.1 p.2)⟩
  have hFn : Continuous fn :=
    hQ.comp_continuous ((feature.continuous.comp continuous_snd).prodMk hDiff) hMaps
  let C₀ (m : O) : C(K, F) :=
    ⟨fun k ↦ fn (m, k), hFn.comp (continuous_const.prodMk continuous_id)⟩
  have hC₀ : Continuous C₀ := ContinuousMap.continuous_of_continuous_uncurry _ hFn
  let R (m : O) : W →ᵇ F := (BoundedContinuousFunction.mkOfCompact (C₀ m)).compContinuous η
  have hR : Continuous R := (BoundedContinuousFunction.continuous_compContinuous η).comp
    ((ContinuousMap.isometryEquivBoundedOfCompact K F).continuous.comp hC₀)
  exact ⟨O, hO, h0, R, hR, hDist, fun _ _ ↦ rfl⟩

local notation "P" => TrineProduct
local notation "Iₛ" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Ambient" => (Fin 3 → Vec3)
local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable (f₀ : C(Square, P)) (T : StripProductTransport (trineSpatialIndexedMap f₀))
  (hEdge : ∀ side s, f₀ (trineSpatialEdge side s) ∈ (trineArcBrane side).support)
  {δ : ℝ} (S : SpatialStripTube Iₛ (M := P) δ (trineSpatialPlanes f₀ T hEdge))

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "i" => trineSpatialInclusion
local notation "a" => trineSpatialFeatures f₀ T

/-- A compact-open neighbourhood of the actual reference map admits a
continuous value readout. On regional tube maps this is exactly the native
bounded representative on the full coordinate plane. -/
theorem exists_trineSpatialTube_continuous_readout
    (hTube : S.compactTube = trineSpatialCompactTube f₀ T) :
    ∃ O : Set C(Square, P), IsOpen O ∧ f₀ ∈ O ∧
      ∃ R : O → (Point →ᵇ Fibre), Continuous R ∧
        ∀ b ∈ S.region, ∀ hm : S.map b ∈ O, R ⟨S.map b, hm⟩ = S.fullBoundedValue b := by
  obtain ⟨ρ, U, Q, hρ, _, hRange, hQ, _, hRecover⟩ :=
    exists_trineSpatialInverseCoordinates f₀ T (r₀ := S.radius) S.radius_pos
  let inclusion : C(P, Ambient) := ⟨i, contMDiff_trineSpatialInclusion.continuous⟩
  let η : C(Point, Square) :=
    ⟨fun w ↦ (stripParameter w.1, chordParameter w.2),
      (Floer.continuous_stripParameter.comp continuous_fst).prodMk
        (continuous_projIcc.comp continuous_snd)⟩
  obtain ⟨O, hO, h0, R, hR, hClose, hRead⟩ :=
    exists_continuous_readout_of_compact_recovery inclusion a f₀ η U hρ Q hRange hQ.continuousOn
  refine ⟨O, hO, h0, R, hR, fun b hb hm ↦ ?_⟩
  apply BoundedContinuousFunction.ext
  intro w
  let m : O := ⟨S.map b, hm⟩
  let q := η w
  let x : Fibre := Q (a q, i (S.map b q) - i (f₀ q))
  obtain ⟨hx, hxMap⟩ := hRecover q (S.map b q) (hClose m q)
  have hxTube : S.tube (w, x) = stripMap (S.map b) w := by
    rw [← S.compactTube_pullback, hTube]
    exact hxMap
  have hy : S.fullBoundedValue b w ∈ ball (0 : Fibre) S.radius := by
    rw [S.fullBoundedValue_apply]
    exact S.value_ball hb _
  have hyTube : S.tube (w, S.fullBoundedValue b w) = stripMap (S.map b) w := by
    rw [← S.compactTube_pullback, S.fullBoundedValue_apply, ← S.compactValues_pullback b hb w]
    rfl
  change R m w = S.fullBoundedValue b w
  rw [hRead m w]
  change x = S.fullBoundedValue b w
  exact S.tube_injective w hx hy (hxTube.trans hyTube.symm)

end JainFirst.Pairwise.TrineAmbient
