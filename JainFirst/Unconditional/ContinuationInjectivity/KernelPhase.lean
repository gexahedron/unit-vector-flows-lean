module

public import JainFirst.Unconditional.ContinuationInjectivity.ManifoldShiftIntegral
public import JainFirst.Unconditional.ContinuationInjectivity.PhysicalMaps
public import JainFirst.Analysis.ContinuousShiftRoot

/-!
# Local uniqueness for the same scalar physical phase

A smooth compactly supported kernel is only an extension of the
original fixed phase on a physical neighbourhood.  Moving a source
translation into this kernel gives a continuous derivative on physical
maps.  The original covector normalization makes that derivative one,
so local scalar uniqueness applies to the original phase itself.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationInjectivity

open JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "Point" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Point)

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A locally agreeing smooth kernel with the original normalized
longitudinal derivative proves uniqueness of small shifts for the
supplied physical phase.  The phase and original component are retained.
The kernel is not used as a replacement phase in the conclusion. -/
theorem exists_unique_small_shift_of_fixed_kernel
    (phase : C(Point, M) → ℝ) (u : C(Point, M))
    (K : Point × M → ℝ) (hK : ContMDiff (ModelWithCorners.prod IP I) 𝓘(ℝ) 1 K)
    {C : Set Point} (hC : IsCompact C)
    (hKs : ∀ z m, z ∉ C → K (z, m) = 0)
    {V : Set C(Point, M)} (hV : IsOpen V) (huV : u ∈ V)
    (hAgree : ∀ m ∈ V, phase m = stripShiftIntegral K (1, 0) m 0)
    (hZero : phase u = 0)
    (hSlope : (∫ z, fderiv ℝ (fun w ↦ K (w, u z)) z ((-1 : ℝ), 0)) = 1) :
    ∃ ε > (0 : ℝ), ∃ U : Set C(Point, M), IsOpen U ∧ u ∈ U ∧
      ∀ m ∈ U, ∀ a b : ℝ, |a| ≤ ε → |b| ≤ ε →
        phase (physicalShift a m) = 0 → phase (physicalShift b m) = 0 → a = b := by
  let F (a : ℝ) (m : C(Point, M)) := stripShiftIntegral K (1, 0) m a
  obtain ⟨hFC, hDC, hDeriv⟩ := manifoldShiftIntegral_hasDerivAt_continuous K hK hC hKs
    ((1, 0) : Point) (fun (m : C(Point, M)) z ↦ m z) continuous_eval
  have hF : Continuous (uncurry F) := hFC
  have hD : Continuous (fun p : ℝ × C(Point, M) ↦ deriv (fun a ↦ F a p.2) p.1) := by
    have hEq : (fun p : ℝ × C(Point, M) ↦ deriv (fun a ↦ F a p.2) p.1) =
        fun p ↦ ∫ z, fderiv ℝ (fun w ↦ K (w, p.2 z))
          (z - p.1 • ((1, 0) : Point)) (-((1, 0) : Point)) :=
      funext fun p ↦ (hDeriv p.1 p.2).deriv
    rw [hEq]
    exact hDC
  have hFZero : F 0 u = 0 := (hAgree u huV).symm.trans hZero
  have hDZero : HasDerivAt (fun a ↦ F a u) 1 0 := by
    have h := hDeriv 0 u
    have hValue : (∫ z, fderiv ℝ (fun w ↦ K (w, u z))
        (z - (0 : ℝ) • ((1, 0) : Point)) (-((1, 0) : Point))) = 1 := by
      simpa only [zero_smul, sub_zero, Prod.neg_mk, neg_zero] using hSlope
    rw [hValue] at h
    exact h
  obtain ⟨ε₀, hε₀, U₀, hU₀, huU₀, root, _, _, hRoot⟩ :=
    exists_continuous_unique_small_shift F hF hD hFZero
      (by rw [hDZero.deriv]; norm_num)
  have hOpen : IsOpen ((fun p : ℝ × C(Point, M) ↦ physicalShift p.1 p.2) ⁻¹' V) :=
    hV.preimage continuous_physicalShift
  have hMem : ((0 : ℝ), u) ∈
      (fun p : ℝ × C(Point, M) ↦ physicalShift p.1 p.2) ⁻¹' V := by
    simpa only [mem_preimage, physicalShift_zero] using huV
  obtain ⟨A, hA, W, hW, hAW⟩ := mem_nhds_prod_iff.1 (hOpen.mem_nhds hMem)
  obtain ⟨ρ, hρ, hρA⟩ := Metric.mem_nhds_iff.1 hA
  obtain ⟨W₀, hW₀W, hW₀, huW₀⟩ := mem_nhds_iff.1 hW
  let ε := min ε₀ (ρ / 2)
  have hε : 0 < ε := lt_min hε₀ (half_pos hρ)
  let U := U₀ ∩ W₀
  have hShiftV (m : C(Point, M)) (hm : m ∈ U) (a : ℝ) (ha : |a| ≤ ε) :
      physicalShift a m ∈ V := by
    have hPair : (a, m) ∈ A ×ˢ W := by
      refine ⟨hρA ?_, hW₀W hm.2⟩
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      exact ha.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hρ))
    exact hAW hPair
  have hIntegral (a : ℝ) (m : C(Point, M)) :
      stripShiftIntegral K (1, 0) (physicalShift a m) 0 = F (-a) m := by
    simp only [stripShiftIntegral, zero_smul, add_zero, physicalShift_apply, F]
    apply integral_congr_ae
    filter_upwards with z
    have he : z - (a, 0) = z + (-a) • ((1, 0) : Point) := by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    exact congrArg (fun w : Point ↦ K (z, m w)) he
  refine ⟨ε, hε, U, hU₀.inter hW₀, ⟨huU₀, huW₀⟩, ?_⟩
  intro m hm a b ha hb hpa hpb
  have hFa : F (-a) m = 0 := by
    rw [← hIntegral a m, ← hAgree _ (hShiftV m hm a ha)]
    exact hpa
  have hFb : F (-b) m = 0 := by
    rw [← hIntegral b m, ← hAgree _ (hShiftV m hm b hb)]
    exact hpb
  have hSmall (s : ℝ) (hs : |s| ≤ ε) : -s ∈ Icc (-ε₀) ε₀ := by
    apply abs_le.1
    simpa only [abs_neg] using hs.trans (min_le_left _ _)
  have haRoot := (hRoot m hm.1).2.2 (-a) (hSmall a ha) hFa
  have hbRoot := (hRoot m hm.1).2.2 (-b) (hSmall b hb) hFb
  linarith

end JainFirst.Unconditional.ContinuationInjectivity
