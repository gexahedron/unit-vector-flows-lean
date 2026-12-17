module

public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndCompletedValue
public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndAngularCover
public import JainFirst.Native.BlockF2CompatibleStripInverse
public import JainFirst.Native.StripAnalysis.StripSmallWeightInverse
import all JainFirst.Native.StripAnalysis.JetOperatorCore
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Normed.Operator.MethodOfContinuity

/-!
# Invertibility for the genuinely time-dependent transverse end

The homotopy is the actual compatible time path compressed by `t ↦ r*t`.
Every member retains the same literal transverse boundary planes. The
full uniform estimate in the unweighted completion combines the
longitudinal value estimate with the angular derivative estimate.
Method of continuity from the actual constant inverse then gives the
unweighted inverse; the exact growing-weight gauge gives both signs.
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
set_option maxHeartbeats 8500000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Jet" => (V × V × V)
local notation "Endo" => (V →L[ℝ] V)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
set_option quotPrecheck false in
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩



private theorem fixedBoundary_timeEndOperator_sub_le (P : Planes)
    (M₀ M₁ : Lp (Jet →L[ℝ] V) ∞ ν) (J₀ J₁ : ℝ → Endo)
    (h₀ : ∀ᵐ z ∂ν, ∀ q : Jet, M₀ z q = q.2.1 + J₀ z.2 q.2.2)
    (h₁ : ∀ᵐ z ∂ν, ∀ q : Jet, M₁ z q = q.2.1 + J₁ z.2 q.2.2)
    {B : ℝ} (hB : 0 ≤ B) (hClose : ∀ t ∈ Ioo (0 : ℝ) 1, ‖J₀ t - J₁ t‖ ≤ B) :
    ‖stripJetOperator 0 P 4 M₀ - stripJetOperator 0 P 4 M₁‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro x
  let D₀ := stripJetOperator 0 P 4 M₀
  let D₁ := stripJetOperator 0 P 4 M₁
  change ‖D₀ x - D₁ x‖ ≤ B * ‖x.val‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (D₀ x) (D₁ x), stripJetOperator_ae 0 P 4 M₀ x,
    stripJetOperator_ae 0 P 4 M₁ x, h₀, h₁, Floer.openStrip_ae]
    with z hSub hx₀ hx₁ hz₀ hz₁ hz
  change D₀ x z = _ at hx₀
  change D₁ x z = _ at hx₁
  rw [hSub, Pi.sub_apply, hx₀, hx₁, hz₀, hz₁, add_sub_add_left_eq_sub, ← sub_apply]
  exact (((J₀ z.2 - J₁ z.2).le_opNorm _).trans
    (mul_le_mul (hClose z.2 hz) ((norm_snd_le (x.val z).2).trans (norm_snd_le (x.val z))) (norm_nonneg _) hB))

private theorem fixedBoundary_timeEndOperator_continuousOn {X : Type} [MetricSpace X]
    {K : Set X} (hK : IsCompact K) (P : Planes) (J : X → ℝ → Endo)
    (hJc : ContinuousOn (fun q : X × ℝ ↦ J q.1 q.2) (K ×ˢ Width))
    (M : X → Lp (Jet →L[ℝ] V) ∞ ν)
    (hM : ∀ p ∈ K, ∀ᵐ z ∂ν, ∀ q : Jet, M p z q = q.2.1 + J p z.2 q.2.2) :
    ContinuousOn (fun p ↦ stripJetOperator 0 P 4 (M p)) K := by
  have hUni := (hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hJc
  refine (Metric.continuousOn_iff (f := fun p : X ↦ stripJetOperator 0 P 4 (M p)) (s := K)).mpr
    (fun p hp ε hε ↦ ?_)
  obtain ⟨r, hr, hR⟩ := Metric.uniformContinuousOn_iff.mp hUni (ε / 2) (by linarith)
  refine ⟨r, hr, fun q hq hq' ↦ ?_⟩
  have hClose (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : ‖J q t - J p t‖ ≤ ε / 2 := by
    have ht' : t ∈ Width := Ioo_subset_Icc_self ht
    have hD : dist (q, t) (p, t) < r := by simpa [Prod.dist_eq, hr] using hq'
    have h := hR (q,t) (show (q,t) ∈ K ×ˢ Width from ⟨hq, ht'⟩)
      (p,t) (show (p,t) ∈ K ×ˢ Width from ⟨hp, ht'⟩) hD
    exact (by simpa only [dist_eq_norm] using h.le)
  have hNorm : ‖stripJetOperator 0 P 4 (M q) - stripJetOperator 0 P 4 (M p)‖ < ε :=
    (fixedBoundary_timeEndOperator_sub_le P (M q) (M p) (J q) (J p) (hM q hq) (hM p hp)
      (by linarith) hClose).trans_lt (by linarith)
  exact (dist_eq_norm (stripJetOperator 0 P 4 (M q)) (stripJetOperator 0 P 4 (M p))).trans_lt hNorm

variable [FiniteDimensional ℝ V]

/-- The nonautonomous homogeneous CR operator on the literal completed
strip is invertible at sufficiently small weights of either sign. No
surjectivity or inverse for the varying structure is an input. -/
theorem exists_cobordismFixedBoundary_timeEndInvertible
    (σ : SymplecticForm V) (J : ℝ → AlmostComplexStructure V)
    (hJ : ∀ t ∈ Width, σ.Compatible (J t))
    (hJc : ContinuousOn (fun t ↦ (J t).toLinearMap.toContinuousLinearMap) Width)
    {L₀ L₁ : Submodule ℝ V} (hL₀ : σ.IsLagrangian L₀) (hL₁ : σ.IsLagrangian L₁)
    (hL : Disjoint L₀ L₁) :
    let P (side : Bool) (_ : ℝ) := if side = true then L₁ else L₀
    ∃ M : Lp (Jet →L[ℝ] V) ∞ ν,
      (∀ᵐ z ∂ν, ∀ q : Jet, M z q = q.2.1 + (J z.2).toLinearMap.toContinuousLinearMap q.2.2) ∧
      ∃ ε > (0 : ℝ), ∀ δ : ℝ, |δ| < ε → (stripJetOperator δ P 4 M).IsInvertible := by
  classical
  let P (side : Bool) (_ : ℝ) := if side = true then L₁ else L₀
  let H (p t : ℝ) := J (p * t)
  let A (p t : ℝ) := (H p t).toLinearMap.toContinuousLinearMap
  have hH (p : ℝ) (hp : p ∈ Width) (t : ℝ) (ht : t ∈ Width) : σ.Compatible (H p t) :=
    hJ (p * t) ⟨mul_nonneg hp.1 ht.1, (mul_le_of_le_one_left ht.1 hp.2).trans ht.2⟩
  have hAc : ContinuousOn (fun q : ℝ × ℝ ↦ A q.1 q.2) (Width ×ˢ Width) :=
    hJc.comp (continuous_fst.mul continuous_snd).continuousOn (fun q hq ↦
      ⟨mul_nonneg hq.1.1 hq.2.1, (mul_le_of_le_one_left hq.2.1 hq.1.2).trans hq.2.2⟩)
  obtain ⟨B, hB⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hAc.norm).bddAbove
  have hMexists (p : ℝ) (hp : p ∈ Width) :
      ∃ M : Lp (Jet →L[ℝ] V) ∞ ν,
        ∀ᵐ z ∂ν, ∀ q : Jet, M z q = q.2.1 + A p z.2 q.2.2 := by
    have hpc : ContinuousOn (fun z : Point ↦ A p z.2) Floer.openStrip :=
      hAc.comp (continuous_const.prodMk continuous_snd).continuousOn
        (fun z hz ↦ ⟨hp, Ioo_subset_Icc_self hz⟩)
    obtain ⟨M, hM⟩ := exists_stripCRJetCoefficient_lp (fun z ↦ A p z.2) (fun _ ↦ 0) hpc
      continuousOn_const (B := B) (C := 0)
      (fun z hz ↦ hB ⟨(p,z.2), ⟨hp, Ioo_subset_Icc_self hz⟩, rfl⟩) (by simp)
    exact ⟨M, hM.mono (fun z hz q ↦ by simpa only [zero_apply, add_zero] using hz q)⟩
  let M (p : ℝ) : Lp (Jet →L[ℝ] V) ∞ ν := if hp : p ∈ Width then (hMexists p hp).choose else 0
  have hM (p : ℝ) (hp : p ∈ Width) :
      ∀ᵐ z ∂ν, ∀ q : Jet, M p z q = q.2.1 + A p z.2 q.2.2 := by
    simpa only [M, dite_eq_left hp] using (hMexists p hp).choose_spec
  have hIv (p : ℝ) (hp : p ∈ Width) (t : ℝ) (ht : t ∈ Width) :
      (stripConstantPrincipal (A p t) 0 P 4).IsInvertible := by
    obtain ⟨ε, hε, hInv⟩ := exists_smallWeight_stripConstantPrincipal_isInvertible
      (hH p hp t ht) hL₀ hL₁ hL
    exact hInv 0 (by simpa using hε)
  have hConst (p : ℝ) (hp : p ∈ Width) (t : ℝ) (ht : t ∈ Width) :
      ∃ C > (0 : ℝ), ∀ x : StripW1p 0 P 4, ‖x‖ ≤ C * ‖stripConstantPrincipal (A p t) 0 P 4 x‖ := by
    obtain ⟨e, he⟩ := hIv p hp t ht
    refine ⟨max 1 ‖e.symm.toContinuousLinearMap‖, zero_lt_one.trans_le (le_max_left _ _), fun x ↦ ?_⟩
    rw [← he]
    have H : ‖x‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e x‖ := by
      simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using
        e.symm.toContinuousLinearMap.le_opNorm (e x)
    exact H.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  obtain ⟨C₀, hC₀, hDer⟩ := exists_cobordismFixedBoundary_timeEnd_completedDerivative
    isCompact_Icc P A hAc hConst M hM
  obtain ⟨C₁, hC₁, hVal⟩ := exists_cobordismFixedBoundary_uniform_timeEnd_completedValue
    isCompact_Icc σ H hH hAc hL₀.isIsotropic hL₁.isIsotropic hL M hM
  let D (p : ℝ) := stripJetOperator 0 P 4 (M p)
  have hD : ContinuousOn D Width := fixedBoundary_timeEndOperator_continuousOn isCompact_Icc P A hAc M hM
  have hBound (p : ℝ) (hp : p ∈ Width) (x : StripW1p 0 P 4) :
      ‖x‖ ≤ (C₀ * (1 + C₁)) * ‖D p x‖ :=
    (hDer p hp x).trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl (hVal p hp x)) hC₀.le).trans_eq
      (by dsimp only [D]; ring))
  have h0 : (0 : ℝ) ∈ Width := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Width := ⟨zero_le_one, le_rfl⟩
  have hStart : D 0 = stripConstantPrincipal (A 0 0) 0 P 4 := by
    apply ContinuousLinearMap.ext
    intro x
    apply Lp.ext
    filter_upwards [stripJetOperator_ae 0 P 4 (M 0) x, hM 0 h0,
      stripConstantPrincipal_ae (A 0 0) 0 P 4 x] with z hL hM' hR
    change D 0 x z = _ at hL
    rw [hL, hM', hR]
    simp [A, H]
  have hSur : Surjective (D 0) := hStart.symm ▸ (hIv 0 h0 0 h0).surjective
  let : CompleteSpace (StripW1p 0 P 4) := Submodule.topologicalClosure.completeSpace _
  have hFinal : (D 1).IsInvertible :=
    isPreconnected_Icc.isInvertible_of_forall_norm_le hD hBound h0 h1 hSur
  have hM₁ : ∀ᵐ z ∂ν, ∀ q : Jet, M 1 z q = q.2.1 + (J z.2).toLinearMap.toContinuousLinearMap q.2.2 :=
    (hM 1 h1).mono (fun z hz q ↦ by simpa [A, H] using hz q)
  have hS : ∀ᵐ z ∂ν, ∀ v : V, M 1 z (0, v, 0) = v :=
    hM₁.mono (fun z hz v ↦ by simpa only [map_zero, add_zero] using hz (0, v, 0))
  exact ⟨M 1, hM₁, exists_stripJetOperator_invertible_small_weights P 4 (M 1) hS hFinal⟩

end JainFirst.Pairwise
