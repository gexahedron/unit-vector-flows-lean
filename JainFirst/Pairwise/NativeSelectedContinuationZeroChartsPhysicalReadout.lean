module

public import JainFirst.Pairwise.CobordismFixedBoundaryTubeInverse
public import JainFirst.Pairwise.NativeSelectedContinuationSectionTube
public import JainFirst.Floer.V4.PairExistence.SpatialStripMapTopology
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Native.SliceStationaryStrips
import Mathlib.Topology.ContinuousMap.Compact

/-! Compact-open recovery of the original full bounded fibre value. The
displacement reader need only be a left inverse on the exact smaller fibre
ball. The theorem does not posit ambient-to-native point surjectivity. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000

private theorem exists_continuation_continuous_readout_of_compact_recovery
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

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => ChordInterval × ChordInterval

variable {E W H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {center : C(Square, M)} {A : C(Square, E →L[ℝ] W)}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

omit [IsManifold I ∞ M] in
/-- A parameter-free readout of the exact fixed tube in the topology on
compactified physical maps. A smaller value radius restricts the chart
neighbourhood; it does not change the retained weighted section or its tube. -/
theorem CobordismFixedBoundaryCompactTube.exists_continuation_continuous_valueReadout
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ center A)
    (S : SpatialStripTube I (M := M) δ planes) (hTube : S.compactTube = T.tube) :
    ∃ (r : ℝ) (O : Set C(Square, M)), 0 < r ∧ IsOpen O ∧ center ∈ O ∧
      ∃ read : O → (Point →ᵇ E), Continuous read ∧
        ∀ x ∈ S.region, ‖S.fullBoundedValue x‖ < r → ∀ hx : S.map x ∈ O,
          read ⟨S.map x,hx⟩ = S.fullBoundedValue x := by
  obtain ⟨U, Q, ρ, r, _, hRange, hρ, hr, _, hQ, _, hInverse, _⟩ :=
    T.exists_displacementInverse
  let incl : C(M, W) := ⟨i, i.contMDiff.continuous⟩
  let η : C(Point, Square) := ⟨fun w ↦ (stripParameter w.1, chordParameter w.2),
    (Floer.continuous_stripParameter.comp continuous_fst).prodMk
      (continuous_projIcc.comp continuous_snd)⟩
  let a := cobordismFixedBoundaryFeature i center A
  obtain ⟨O, hO, hCenter, read, hRead, _, hReadEval⟩ :=
    exists_continuation_continuous_readout_of_compact_recovery incl a center η U hρ Q hRange hQ.continuousOn
  refine ⟨r,O,hr,hO,hCenter,read,hRead,?_⟩
  intro x hx hrx hm
  apply BoundedContinuousFunction.ext
  intro w
  have hb : S.fullBoundedValue x w ∈ ball (0 : E) r := mem_ball_zero_iff.mpr
    (((S.fullBoundedValue x).norm_coe_le_norm w).trans_lt hrx)
  have he : T.tube (η w, S.fullBoundedValue x w) = S.map x (η w) := by
    rw [← hTube, S.fullBoundedValue_apply, ← S.compactValues_pullback x hx w]
    rfl
  change read ⟨S.map x,hm⟩ w = _
  rw [hReadEval, ← he]
  exact (hInverse (η w) (S.fullBoundedValue x w) hb).2

end JainFirst.Pairwise
