module

public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndAngularPatch
import all JainFirst.Native.StripAnalysis.FibrePartition
import all JainFirst.Native.StripAnalysis.Rellich
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Uniform angular localization for the genuine time-end family

A finite cover of the compact parameter-time rectangle selects actual
native angular patches. Each patch has a constant inverse and a plateau
where its multiplier is exactly the identity to first order. The full
completed jet norm is therefore bounded by the sum of these local
norms. No Fredholm or invertibility premise is imposed on the varying
operators themselves.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.Pairwise

open NativeInterface.V2
open Native.StripAnalysis
open Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6700000

variable {X V : Type} [MetricSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (V × V × V)
local notation "Endo" => (V →L[ℝ] V)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "Width" => Icc (0 : ℝ) 1
set_option quotPrecheck false in
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩



private structure FixedBoundaryTimeEndPatch (K : Set X) (J : X → ℝ → Endo) (P : Planes) where
  centre : X × ℝ
  radius : ℝ
  radiusPos : 0 < radius
  C : ℝ
  Cpos : 0 < C
  inverseBound : ∀ x : StripW1p 0 P 4,
    ‖x‖ ≤ C * ‖stripConstantPrincipal (J centre.1 centre.2) 0 P 4 x‖
  φ : ℝ → ℝ
  smooth : ContDiff ℝ ∞ φ
  ran : range φ ⊆ Icc (0 : ℝ) 1
  plateau : centre.2 ∈ interior (φ ⁻¹' {1})
  close : ∀ p ∈ K, p ∈ ball centre.1 radius → ∀ t ∈ tsupport φ, t ∈ Ioo (0 : ℝ) 1 →
    ‖J centre.1 centre.2 - J p t‖ ≤ (2 * C)⁻¹
  B : ℝ
  Bnonneg : 0 ≤ B
  dbound : ∀ t, ‖deriv φ t‖ ≤ B
  F : StripFibreMap P P
  raw : ∀ x : StripW1p 0 P 4, (F.sourceMap 0 4 x).val =ᵐ[ν]
    fun z ↦ (φ z.2 • (x.val z).1, φ z.2 • (x.val z).2.1,
      φ z.2 • (x.val z).2.2 + deriv φ z.2 • (x.val z).1)

private theorem exists_fixedBoundaryTimeEndPatch {K : Set X} {J : X → ℝ → Endo} {P : Planes}
    (hJc : ContinuousOn (fun q : X × ℝ ↦ J q.1 q.2) (K ×ˢ Width))
    {q : X × ℝ} (hq : q ∈ K ×ˢ Width)
    (hConst : ∃ C > (0 : ℝ), ∀ x : StripW1p 0 P 4,
      ‖x‖ ≤ C * ‖stripConstantPrincipal (J q.1 q.2) 0 P 4 x‖) :
    ∃ F : FixedBoundaryTimeEndPatch K J P, q ∈ ball F.centre.1 F.radius ×ˢ interior (F.φ ⁻¹' {1}) := by
  obtain ⟨C, hC, hCInv⟩ := hConst
  have hε : 0 < (2 * C)⁻¹ := by positivity
  obtain ⟨r, hr, hR⟩ := Metric.continuousWithinAt_iff.mp (hJc q hq) _ hε
  obtain ⟨φ, hφ, hφran, hPl, hφc, hφsupp⟩ :=
    (isCompact_singleton (x := q.2)).exists_contDiff_cutoff (isOpen_ball (x := q.2) (ε := r))
      (singleton_subset_iff.mpr (mem_ball_self hr))
  have hCentre : q.2 ∈ interior (φ ⁻¹' {1}) := hPl (mem_singleton _)
  obtain ⟨B, hB, F, hBφ, hF⟩ := exists_cobordismFixedBoundary_timeEndAngularMultiplier P φ hφ hφc hφran
  have hClose (p : X) (hp : p ∈ K) (hp' : p ∈ ball q.1 r) (t : ℝ) (ht : t ∈ tsupport φ)
      (ht' : t ∈ Ioo (0 : ℝ) 1) : ‖J q.1 q.2 - J p t‖ ≤ (2 * C)⁻¹ := by
    have hB : dist (p, t) q < r := by
      rw [Prod.dist_eq, sup_lt_iff]
      exact ⟨hp', hφsupp ht⟩
    have hD := hR (show (p, t) ∈ K ×ˢ Width from ⟨hp, Ioo_subset_Icc_self ht'⟩) hB
    rw [dist_eq_norm, norm_sub_rev] at hD
    exact hD.le
  exact ⟨⟨q, r, hr, C, hC, hCInv, φ, hφ, hφran, hCentre, hClose, B, hB, hBφ, F, hF 0⟩,
    ⟨mem_ball_self hr, hCentre⟩⟩

private theorem fixedBoundary_timeEnd_plateau {φ : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ interior (φ ⁻¹' {1})) : φ t = 1 ∧ deriv φ t = 0 := by
  have hE : φ =ᶠ[𝓝 t] (fun _ : ℝ ↦ 1) := by
    filter_upwards [((mem_interior_iff_mem_nhds).1 ht : φ ⁻¹' {1} ∈ 𝓝 t)] with w hw
    exact hw
  exact ⟨hE.self_of_nhds, hE.deriv_eq.trans (deriv_const t 1)⟩

/-- The nonautonomous homogeneous CR operator controls the full native
exponent-four norm modulo its own value norm, uniformly in the compact
parameter family. Only the pointwise constant transverse operators
are used as known invertible models. -/
theorem exists_cobordismFixedBoundary_timeEnd_completedDerivative
    {K : Set X} (hK : IsCompact K) (P : Planes) (J : X → ℝ → Endo)
    (hJc : ContinuousOn (fun q : X × ℝ ↦ J q.1 q.2) (K ×ˢ Width))
    (hConst : ∀ p ∈ K, ∀ t ∈ Width, ∃ C > (0 : ℝ), ∀ x : StripW1p 0 P 4,
      ‖x‖ ≤ C * ‖stripConstantPrincipal (J p t) 0 P 4 x‖)
    (M : X → Lp (Jet →L[ℝ] V) ∞ ν)
    (hM : ∀ p ∈ K, ∀ᵐ z ∂ν, ∀ q : Jet, M p z q = q.2.1 + J p z.2 q.2.2) :
    ∃ B > (0 : ℝ), ∀ p ∈ K, ∀ x : StripW1p 0 P 4,
      ‖x‖ ≤ B * (‖stripJetOperator 0 P 4 (M p) x‖ + ‖stripGrowingValueL 0 P 4 x‖) := by
  classical
  let U (i : FixedBoundaryTimeEndPatch K J P) := ball i.centre.1 i.radius ×ˢ interior (i.φ ⁻¹' {1})
  have hU (i : FixedBoundaryTimeEndPatch K J P) : IsOpen (U i) := isOpen_ball.prod isOpen_interior
  have hCover : K ×ˢ Width ⊆ ⋃ i, U i := by
    intro q hq
    obtain ⟨i, hi⟩ := exists_fixedBoundaryTimeEndPatch hJc hq (hConst q.1 hq.1 q.2 hq.2)
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨I, hI⟩ := (hK.prod isCompact_Icc).elim_finite_subcover U hU hCover
  let A (i : FixedBoundaryTimeEndPatch K J P) := (‖J i.centre.1 i.centre.2‖ + (2 * i.C)⁻¹) * i.B
  let c (i : I) := 2 * i.val.C * (1 + A i.val)
  have hA (i : FixedBoundaryTimeEndPatch K J P) : 0 ≤ A i := by
    dsimp [A]
    have := i.Cpos
    have := i.Bnonneg
    positivity
  have hc (i : I) : 0 ≤ c i := by
    dsimp [c]
    have := i.val.Cpos
    have := hA i.val
    positivity
  have hC : 0 ≤ ∑ i : I, c i := Finset.sum_nonneg (fun i _ ↦ hc i)
  refine ⟨1 + ∑ i : I, c i, by linarith, fun p hp x ↦ ?_⟩
  let D := stripJetOperator 0 P 4 (M p)
  let v := stripGrowingValueL 0 P 4 x
  let Y (i : I) : StripW1p 0 P 4 := if p ∈ ball i.val.centre.1 i.val.radius then i.val.F.sourceMap 0 4 x else 0
  let f (i : I) := Lp.normLp (Y i).val
  have hf (i : I) : f i =ᵐ[ν] fun z ↦ ‖(Y i).val z‖ := Lp.coeFn_normLp _
  have hEach (i : I) : ‖Y i‖ ≤ c i * (‖D x‖ + ‖v‖) := by
    by_cases h : p ∈ ball i.val.centre.1 i.val.radius
    · have hJ' (t : ℝ) (ht : t ∈ tsupport i.val.φ) (ht' : t ∈ Ioo (0 : ℝ) 1) :
          ‖J i.val.centre.1 i.val.centre.2 - J p t‖ ≤ (2 * i.val.C)⁻¹ :=
        i.val.close p hp h t ht ht'
      have hLoc := cobordismFixedBoundary_timeEndAngularPatch_norm_le P (J i.val.centre.1 i.val.centre.2)
        (J p) (M p) (hM p hp) i.val.Cpos i.val.inverseBound i.val.φ
        i.val.ran i.val.Bnonneg i.val.dbound hJ' i.val.F i.val.raw x
      rw [show Y i = i.val.F.sourceMap 0 4 x from ite_eq_left h]
      refine hLoc.trans ?_
      change 2 * i.val.C * (‖D x‖ + A i.val * ‖v‖) ≤ 2 * i.val.C * (1 + A i.val) * (‖D x‖ + ‖v‖)
      have hLocal : ‖D x‖ + A i.val * ‖v‖ ≤ (1 + A i.val) * (‖D x‖ + ‖v‖) := by
        nlinarith only [mul_nonneg (hA i.val) (norm_nonneg (D x)), norm_nonneg v]
      exact (mul_le_mul_of_nonneg_left hLocal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) i.val.Cpos.le)).trans_eq
        (by ring)
    · rw [show Y i = 0 from ite_eq_right h, norm_zero]
      exact mul_nonneg (hc i) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hCore : ‖x.val‖ ≤ ‖∑ i : I, f i‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_finsetSum Finset.univ f, ae_all_iff.2 hf,
      ae_all_iff.2 (fun i : I ↦ i.val.raw x), Floer.openStrip_ae]
      with z hSumm hFacts hRaw hz
    have hP : (p,z.2) ∈ K ×ˢ Width := ⟨hp, Ioo_subset_Icc_self hz⟩
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hI hP)
    let j : I := ⟨i, hi⟩
    have hY : (Y j).val z = x.val z := by
      have hLeft : p ∈ ball i.centre.1 i.radius := hzi.1
      have hRight : z.2 ∈ interior (i.φ ⁻¹' {1}) := hzi.2
      obtain ⟨hφ, hdφ⟩ := fixedBoundary_timeEnd_plateau hRight
      have hread := hRaw j
      change (i.F.sourceMap 0 4 x).val z = _ at hread
      change ((if p ∈ ball i.centre.1 i.radius then i.F.sourceMap 0 4 x else 0)).val z = _
      rw [ite_eq_left hLeft, hread, hφ, hdφ]
      simp
    rw [hSumm, Finset.sum_apply]
    simp_rw [hFacts]
    rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun i _ ↦ norm_nonneg ((Y i).val z))), ← hY]
    exact Finset.single_le_sum (fun i _ ↦ norm_nonneg ((Y i).val z)) (Finset.mem_univ j)
  have hNorm : ‖∑ i : I, f i‖ ≤ ∑ i : I, ‖Y i‖ := by
    refine (norm_sum_le _ _).trans_eq ?_
    exact Finset.sum_congr rfl (fun i _ ↦ Lp.norm_normLp _)
  have hSum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset I)) ↦ hEach i)
  rw [← Finset.sum_mul] at hSum
  exact hCore.trans (hNorm.trans (hSum.trans (mul_le_mul_of_nonneg_right (by linarith)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)))))

end JainFirst.Pairwise
