module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Strip
public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.VaryingStructure
public import TauCeti.Analysis.Sobolev.Poincare.TransverseBoundary
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Uniform coercivity for a genuinely time-dependent transverse end

The test sections have exactly the two transverse Lagrangian boundary
conditions. The time-dependent compatible metrics have uniformly
equivalent norms, and the symplectic area vanishes independently of
the time path. No assumption of smallness or time autonomy is used.
-/

public noncomputable section

open Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff
open TauCeti.SymplecticForm (continuousOn_associatedBilinForm_apply_self)

namespace JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
set_option quotPrecheck false in
local notation "S" => ((univ : Set ℝ) ×ˢ Width)
local notation "ds" => stdComplexLineReal
local notation "dt" => stdComplexLineImag

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The actual homogeneous time-end expression on a smooth section. -/
def cobordismFixedBoundary_timeEndCR (J : ℝ → AlmostComplexStructure V)
    (u : Point → V) (z : Point) : V :=
  fderiv ℝ u z ds + J z.2 (fderiv ℝ u z dt)

/-- The full reference directional energy on a smooth section. -/
def cobordismFixedBoundary_timeEndDerivativeEnergy (u : Point → V) (z : Point) : ℝ :=
  ‖fderiv ℝ u z ds‖ ^ 2 + ‖fderiv ℝ u z dt‖ ^ 2

/-- Uniform compact parameter families of compatible time paths give
a full unweighted (L^2) a priori bound, with no error term in the value.
The estimate is on the physical infinite strip and its literal fixed
transverse boundary subspaces. -/
theorem exists_cobordismFixedBoundary_uniform_timeEnd_L2
    {X : Type} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    (σ : SymplecticForm V) (J : X → ℝ → AlmostComplexStructure V)
    (hJ : ∀ p ∈ K, ∀ t ∈ Width, σ.Compatible (J p t))
    (hJc : ContinuousOn (fun p : X × ℝ ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (K ×ˢ Width))
    {L₀ L₁ : Submodule ℝ V} (hL₀ : σ.IsIsotropic L₀) (hL₁ : σ.IsIsotropic L₁)
    (hL : Disjoint L₀ L₁) :
    ∃ C > (0 : ℝ), ∀ p ∈ K, ∀ u : Point → V, ContDiff ℝ 2 u → HasCompactSupport u →
      (∀ s, u (s, 0) ∈ L₀) → (∀ s, u (s, 1) ∈ L₁) →
      (∫ z in S, ‖u z‖ ^ 2 + cobordismFixedBoundary_timeEndDerivativeEnergy u z) ≤
        C * ∫ z in S, ‖cobordismFixedBoundary_timeEndCR (J p) u z‖ ^ 2 := by
  obtain ⟨a, ha, b, hb, hab⟩ := σ.exists_pos_forall_mul_norm_sq_le_associatedBilinForm
    (hK.prod isCompact_Icc) hJc (fun p hp ↦ (hJ p.1 hp.1 p.2 hp.2).tames)
  obtain ⟨D, hD, hP⟩ := L₀.exists_integral_norm_sq_le_mul_integral_norm_fderiv_sq_of_disjoint L₁ hL
  let c := (D + 1) * ((b + 1) / a)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, fun p hp u hu hcu hbottom htop ↦ ?_⟩
  let us (z : Point) := fderiv ℝ u z ds
  let ut (z : Point) := fderiv ℝ u z dt
  let F := cobordismFixedBoundary_timeEndCR (J p) u
  let G := cobordismFixedBoundary_timeEndDerivativeEnergy u
  obtain ⟨R, hR, hKR⟩ := hcu.isBounded.subset_ball_lt 0 (0 : Point)
  let W := Icc (-R) R ×ˢ Width
  have hW : IsCompact W := isCompact_Icc.prod isCompact_Icc
  have hWS : W ⊆ S := prod_mono (subset_univ _) Subset.rfl
  have hOut {z : Point} (hz : R ≤ |z.1|) : z ∉ tsupport u := by
    intro hzmem
    have hn : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hKR hzmem
    have hs : |z.1| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_fst_le z
    linarith
  have hOut' (z : Point) (hz : z ∈ S \ W) : z ∉ tsupport u := by
    apply hOut
    have hs : z.1 ∉ Icc (-R) R := fun h ↦ hz.2 ⟨h, hz.1.2⟩
    by_contra! h
    exact hs (abs_le.mp h.le)
  have hWJ : ContinuousOn (fun z : Point ↦ (J p z.2).toLinearMap.toContinuousLinearMap) W :=
    hJc.comp (continuous_const.prodMk continuous_snd).continuousOn (fun _ hz ↦ ⟨hp, hz.2⟩)
  have hu₁ : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hdu := hu₁.continuous_fderiv one_ne_zero
  have hs : Continuous us := hdu.clm_apply continuous_const
  have ht : Continuous ut := hdu.clm_apply continuous_const
  have hF : ContinuousOn F W := hs.continuousOn.add (hWJ.clm_apply ht.continuousOn)
  have hG : Continuous G := (hs.norm.pow 2).add (ht.norm.pow 2)
  have hZero : (∫ z in W, σ (us z) (ut z)) = 0 := by
    exact SymplecticForm.integral_symplecticForm_fderiv_prod_Icc_eq_zero («ω» := σ) (by linarith) zero_le_one
      (fun z _ ↦ hu.contDiffAt) hL₀ hL₁ (fun s _ ↦ hbottom s) (fun s _ ↦ htop s)
      (fun t _ ↦ image_eq_zero_of_notMem_tsupport (hOut (by simp [abs_of_pos hR])))
      (fun t _ ↦ image_eq_zero_of_notMem_tsupport (hOut (by simp [abs_of_pos hR])))
  have hEnergy :=
    SymplecticForm.setIntegral_stdComplexLineEnergyDensity_eq_of_setIntegral_symplecticForm_eq_zero («ω» := σ)
      (J := fun z : Point ↦ J p z.2) (μ := volume) hW
      (fun z hz ↦ (hJ p hp z.2 hz.2).invariant) hWJ hu₁ hZero
  simp only [SymplecticForm.stdComplexLineEnergyDensity_def, ContinuousLinearMap.coe_coe] at hEnergy
  have hLow : (∫ z in W, a * G z) ≤
      ∫ z in W, σ.associatedBilinForm (J p z.2) (us z) (us z) +
        σ.associatedBilinForm (J p z.2) (ut z) (ut z) :=
    setIntegral_mono_on (((continuous_const (y := a)).mul hG).continuousOn.integrableOn_compact hW)
      (((continuousOn_associatedBilinForm_apply_self hWJ hs.continuousOn).add
        (continuousOn_associatedBilinForm_apply_self hWJ ht.continuousOn)).integrableOn_compact hW)
      hW.measurableSet (fun z hz ↦ by
        change a * (‖us z‖ ^ 2 + ‖ut z‖ ^ 2) ≤ _
        linarith only [(hab (p, z.2) ⟨hp, hz.2⟩ (us z)).1, (hab (p, z.2) ⟨hp, hz.2⟩ (ut z)).1])
  have hHigh : (∫ z in W, σ.associatedBilinForm (J p z.2) (F z) (F z)) ≤
      ∫ z in W, (b + 1) * ‖F z‖ ^ 2 :=
    setIntegral_mono_on ((continuousOn_associatedBilinForm_apply_self hWJ hF).integrableOn_compact hW)
      ((continuousOn_const.mul (hF.norm.pow 2)).integrableOn_compact hW) hW.measurableSet
      (fun z hz ↦ ((hab (p, z.2) ⟨hp, hz.2⟩ (F z)).2).trans
        (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)))
  have heq : (∫ z in W, σ.associatedBilinForm (J p z.2) (us z) (us z) +
      σ.associatedBilinForm (J p z.2) (ut z) (ut z)) =
      ∫ z in W, σ.associatedBilinForm (J p z.2) (F z) (F z) := hEnergy
  rw [integral_const_mul, heq] at hLow
  rw [integral_const_mul] at hHigh
  have hGF : (∫ z in W, G z) ≤ ((b + 1) / a) * ∫ z in W, ‖F z‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm _ a]
    exact hLow.trans hHigh
  have hsG : (∫ z in S, G z) = ∫ z in W, G z := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (MeasurableSet.univ.prod measurableSet_Icc) hWS]
    intro z hz
    simp [G, cobordismFixedBoundary_timeEndDerivativeEnergy, fderiv_of_notMem_tsupport ℝ (hOut' z hz)]
  have hsF : (∫ z in S, ‖F z‖ ^ 2) = ∫ z in W, ‖F z‖ ^ 2 := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (MeasurableSet.univ.prod measurableSet_Icc) hWS]
    intro z hz
    simp [F, cobordismFixedBoundary_timeEndCR, fderiv_of_notMem_tsupport ℝ (hOut' z hz)]
  have hPG := hP u hu₁ hcu hbottom htop
  rw [← stdComplexLineImag_eq] at hPG
  have hti : IntegrableOn (fun z ↦ ‖ut z‖ ^ 2) S :=
    (ht.integrable_norm_sq_of_hasCompactSupport (hcu.fderiv_apply ℝ dt)).integrableOn
  have hGi : IntegrableOn G S :=
    ((hs.integrable_norm_sq_of_hasCompactSupport (hcu.fderiv_apply ℝ ds)).add
      (ht.integrable_norm_sq_of_hasCompactSupport (hcu.fderiv_apply ℝ dt))).integrableOn
  have hUi : IntegrableOn (fun z ↦ ‖u z‖ ^ 2) S :=
    (hu.continuous.integrable_norm_sq_of_hasCompactSupport hcu).integrableOn
  have hT : (∫ z in S, ‖ut z‖ ^ 2) ≤ ∫ z in S, G z :=
    integral_mono hti hGi (fun z ↦ le_add_of_nonneg_left (sq_nonneg _))
  change (∫ z in S, ‖u z‖ ^ 2 + G z) ≤ c * ∫ z in S, ‖F z‖ ^ 2
  rw [integral_add hUi hGi]
  have hVal : (∫ z in S, ‖u z‖ ^ 2) ≤ D * (∫ z in S, G z) :=
    hPG.trans (mul_le_mul_of_nonneg_left hT hD.le)
  calc
    _ ≤ D * (∫ z in S, G z) + (∫ z in S, G z) := add_le_add hVal le_rfl
    _ = (D + 1) * (∫ z in S, G z) := by ring
    _ ≤ c * (∫ z in S, ‖F z‖ ^ 2) := by
      rw [hsG, hsF]
      dsimp only [c]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hGF (by positivity)

end JainFirst.Pairwise
