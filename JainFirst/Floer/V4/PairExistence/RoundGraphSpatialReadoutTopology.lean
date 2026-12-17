module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialRecovery
public import JainFirst.Floer.V4.PairExistence.SpatialStripMapTopology
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Native.SliceStationaryStrips
import all JainFirst.Floer.Strip
import Mathlib.Topology.ContinuousMap.Compact

/-!
# The actual continuous value readout from nearby physical maps

The compact uniform recovery is applied in the genuine ambient coordinates
of the compactified maps. Precomposition with the native strip parameter
gives the bounded continuous coordinates used by the nonlinear section.
-/

public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2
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

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))
  {δ : ℝ} (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
    (roundGraphSpatialPlanes G φ u T))

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Ambient" => (D → Vec3)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "i" => sphereProductInclusion D
local notation "a" => roundGraphSpatialFeatures G φ u T

/-- A compact-open neighbourhood of the actual reference map admits a
continuous value readout. On regional tube maps this is exactly the native
bounded representative on the full coordinate plane. -/
theorem exists_roundGraphSpatialTube_continuous_readout
    (hTube : S.compactTube = roundGraphSpatialCompactTube G φ u T) :
    ∃ O : Set C(Square, P), IsOpen O ∧ u.map ∈ O ∧
      ∃ R : O → (Point →ᵇ Fibre), Continuous R ∧
        ∀ b ∈ S.region, ∀ hm : S.map b ∈ O, R ⟨S.map b, hm⟩ = S.fullBoundedValue b := by
  obtain ⟨ρ, U, Q, hρ, _, hRange, hQ, _, hRecover⟩ :=
    exists_roundGraphSpatialRecovery G φ u T (r₀ := S.radius) S.radius_pos
  let inclusion : C(P, Ambient) := ⟨i, (sphereProductInclusion_contMDiff D).continuous⟩
  let η : C(Point, Square) :=
    ⟨fun w ↦ (stripParameter w.1, chordParameter w.2),
      (continuous_stripParameter.comp continuous_fst).prodMk
        (continuous_projIcc.comp continuous_snd)⟩
  obtain ⟨O, hO, h0, R, hR, hClose, hRead⟩ :=
    exists_continuous_readout_of_compact_recovery inclusion a u.map η U hρ Q hRange hQ.continuousOn
  refine ⟨O, hO, h0, R, hR, fun b hb hm ↦ ?_⟩
  apply BoundedContinuousFunction.ext
  intro w
  let m : O := ⟨S.map b, hm⟩
  let q := η w
  let x : Fibre := Q (a q, i (S.map b q) - i (u.map q))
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

end JainFirst.Floer.V4
