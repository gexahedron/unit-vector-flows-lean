module

public import JainFirst.StripLevelsNeck
import all JainFirst.StripLevelsNeck
import all JainFirst.StripEndEnergy
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-! Stokes and the transverse slice bound suffice to evaluate the entire
strip area when the chart first jet has finite energy. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1850000

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "S₀" => Set.prod (univ : Set ℝ) (Ioo (0 : ℝ) 1)
local notation "Box" a:max b:max => Set.prod (Icc a b) T

private theorem volume_restrict_prod (s t : Set ℝ) :
    (volume : Measure (ℝ × ℝ)).restrict (Set.prod s t) =
      (volume.restrict s).prod (volume.restrict t) := by
  rw [Measure.volume_eq_prod]
  exact (Measure.prod_restrict s t).symm

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private theorem stripSlice_deriv_eq_global_within {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u S) (s : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    deriv (fun r ↦ u (s,r)) t = fderivWithin ℝ u S (s,t) (0,1) := by
  have hd := (hu.differentiableOn one_ne_zero (s,t)
    ⟨mem_univ _,Ioo_subset_Icc_self ht⟩).hasFDerivWithinAt
  have hp : HasDerivAt (fun r : ℝ ↦ (s,r)) (0,1) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  have hLine := hd.comp_hasDerivWithinAt t hp.hasDerivWithinAt (fun _ h ↦ ⟨mem_univ _,h⟩)
  exact (hLine.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv

omit [FiniteDimensional ℝ V] in
/-- A uniform squared first-derivative bound on exhausting rectangles gives
integrability of the genuine squared transverse speed of the vertical slices. -/
theorem integrable_stripSlice_speedSq_of_window_bound {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u S) {B : ℝ}
    (hbound : ∀ a b, a < b → (∫ z in Box a b, ‖fderivWithin ℝ u (Box a b) z‖ ^ 2) ≤ B) :
    Integrable (fun s : ℝ ↦ ∫ t in T, ‖deriv (fun r ↦ u (s,r)) t‖ ^ 2) := by
  let d := fderivWithin ℝ u S
  let e (z : ℝ × ℝ) := ‖d z (0,1)‖ ^ 2
  let q (s : ℝ) := ∫ t in T, e (s,t)
  have hd := hu.continuousOn_fderivWithin (uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one) le_rfl
  have he : ContinuousOn e S := (hd.clm_apply continuousOn_const).norm.pow 2
  have hf (a b : ℝ) (hab : a < b) :
      IntegrableOn q (Icc a b) ∧ (∫ s in Icc a b,q s) ≤ B := by
    have hsub : Box a b ⊆ S := fun _ hz ↦ ⟨mem_univ _,hz.2⟩
    have hInt : IntegrableOn e (Box a b) :=
      (he.mono hsub).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hProd := hInt
    rw [IntegrableOn,volume_restrict_prod] at hProd
    refine ⟨hProd.integral_prod_left,?_⟩
    have hEq : (∫ s in Icc a b,q s) = ∫ z in Box a b,e z := by
      rw [volume_restrict_prod]
      exact (integral_prod e hProd).symm
    rw [hEq]
    refine le_trans ?_ (hbound a b hab)
    have hU := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_Icc_zero_one
    have hJet : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u (Box a b) z‖ ^ 2) (Box a b) :=
      (((hu.mono hsub).continuousOn_fderivWithin hU le_rfl).norm.pow 2).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    apply setIntegral_mono_on hInt hJet (measurableSet_Icc.prod measurableSet_Icc)
    intro z hz
    have hD := fderivWithin_subset hsub (hU _ hz) (hu.differentiableOn one_ne_zero _ (hsub hz))
    change ‖fderivWithin ℝ u S z (0,1)‖ ^ 2 ≤ _
    rw [← hD]
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa [Prod.norm_def] using (fderivWithin ℝ u (Box a b) z).le_opNorm ((0,1) : ℝ × ℝ)
  let b (n : ℕ) : ℝ := (n : ℝ) + 1
  let a (n : ℕ) : ℝ := -b n
  have hb : Tendsto b atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have ha : Tendsto a atTop atBot := tendsto_neg_atTop_atBot.comp hb
  have hab (n : ℕ) : a n < b n := neg_lt_self (by dsimp [b]; positivity)
  have hq : Integrable q := (aecover_Icc ha hb).integrable_of_integral_bounded_of_nonneg_ae B
    (fun n ↦ (hf _ _ (hab n)).1)
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (Eventually.of_forall fun n ↦ (hf _ _ (hab n)).2)
  refine hq.congr (ae_of_all _ fun s ↦ ?_)
  simp only [q,integral_Icc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
    rw [stripSlice_deriv_eq_global_within hu s ht]

private theorem monotone_eq_zero_of_abs_le_integrable {A q : ℝ → ℝ} (hA : Monotone A)
    (hq : Integrable q) (h : ∀ s, |A s| ≤ q s) (s : ℝ) : A s = 0 := by
  rcases lt_trichotomy (A s) 0 with hneg | hz | hpos
  · have hInt : IntegrableOn (fun _ : ℝ ↦ -A s) (Iic s) := by
      refine hq.integrableOn.mono' aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
      rw [Real.norm_of_nonneg (neg_nonneg.mpr hneg.le)]
      exact (neg_le_neg (hA ht)).trans ((neg_le_abs _).trans (h t))
    have hbad := (integrableOn_const_iff (C := -A s)).1 hInt
    simp [Real.volume_Iic,hneg.ne] at hbad
  · exact hz
  · have hInt : IntegrableOn (fun _ : ℝ ↦ A s) (Ici s) := by
      refine hq.integrableOn.mono' aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      rw [Real.norm_of_nonneg hpos.le]
      exact (hA ht).trans ((le_abs_self _).trans (h t))
    have hbad := (integrableOn_const_iff (C := A s)).1 hInt
    simp [Real.volume_Ici,hpos.ne'] at hbad

/-- On an entire confined strip, Stokes makes the slice action monotone.
The transverse action bound and its finite integral force that action,
and hence the total symplectic area, to vanish. -/
theorem integral_stripAreaDensity_eq_zero_of_finite_chart_jet
    {σ : SymplecticForm V} {J₀ : V →L[ℝ] V} {L₀ L₁ : Submodule ℝ V} {γ : ℝ}
    {u : ℝ × ℝ → V}
    (hJ₀ : ∀ v, ‖J₀ v‖ = ‖v‖) (hσ : ∀ v w, σ v w = -inner ℝ v (J₀ w))
    (hgap : IsStripSpectralGap J₀ L₀ L₁ γ)
    (hu : ContDiffOn ℝ 2 u S)
    (hL₀ : σ.IsIsotropic L₀) (hL₁ : σ.IsIsotropic L₁)
    (hu₀ : ∀ s, u (s,0) ∈ L₀) (hu₁ : ∀ s, u (s,1) ∈ L₁)
    (he : IntegrableOn (stripAreaDensity σ u) S₀)
    (hen : ∀ z ∈ S₀, 0 ≤ stripAreaDensity σ u z)
    {B : ℝ} (hbound : ∀ a b, a < b → (∫ z in Box a b, ‖fderivWithin ℝ u (Box a b) z‖ ^ 2) ≤ B) :
    (∫ z in S₀, stripAreaDensity σ u z) = 0 := by
  let e := stripAreaDensity σ u
  let A (s : ℝ) := stripSliceAction σ (fun t ↦ u (s,t))
  have hμ : (volume : Measure (ℝ × ℝ)).restrict S = volume.restrict S₀ := by
    rw [volume_restrict_prod,volume_restrict_prod,restrict_Ioo_eq_restrict_Icc]
  have heS : IntegrableOn e S := by rw [IntegrableOn,hμ]; exact he
  have hWin (a b : ℝ) (hab : a < b) : (∫ z in Box a b,e z) = A b - A a := by
    have hSub : Box a b ⊆ S := fun _ hz ↦ ⟨mem_univ _,hz.2⟩
    have hEq (z : ℝ × ℝ) (hz : z ∈ Ioo a b ×ˢ Ioo (0 : ℝ) 1) :
        e z = neckAreaWithin σ u a b z := by
      have hn := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz
      have hBox : Icc a b ×ˢ T ∈ 𝓝 z :=
        mem_of_superset hn (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      rw [neckAreaWithin,fderivWithin_of_mem_nhds hBox]
      rfl
    calc
      _ = ∫ z in Box a b,neckAreaWithin σ u a b z := by
        rw [show (volume : Measure (ℝ × ℝ)).restrict (Box a b) =
          volume.restrict (Set.prod (Ioo a b) (Ioo (0 : ℝ) 1)) by
            rw [volume_restrict_prod,volume_restrict_prod,restrict_Ioo_eq_restrict_Icc,
              restrict_Ioo_eq_restrict_Icc]]
        exact setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hEq
      _ = _ := integral_neckAreaWithin_eq_sliceAction_sub hab (hu.mono hSub) hL₀ hL₁
        (fun s _ ↦ hu₀ s) (fun s _ ↦ hu₁ s)
  have hMon : Monotone A := by
    intro a b hab
    rcases hab.eq_or_lt with rfl | hab
    · rfl
    · apply sub_nonneg.mp
      rw [← hWin a b hab]
      have hμ' : (volume : Measure (ℝ × ℝ)).restrict (Box a b) =
          volume.restrict (Set.prod (Icc a b) (Ioo (0 : ℝ) 1)) := by
        rw [volume_restrict_prod,volume_restrict_prod,restrict_Ioo_eq_restrict_Icc]
      rw [hμ']
      exact setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Ioo)
        (fun z hz ↦ hen z ⟨mem_univ _,hz.2⟩)
  have hInt := integrable_stripSlice_speedSq_of_window_bound (hu.of_le (by norm_num)) hbound
  have hAz (s : ℝ) : A s = 0 :=
    monotone_eq_zero_of_abs_le_integrable hMon (hInt.const_mul (2 * γ)⁻¹)
      (fun s ↦ abs_stripSliceAction_le_of_spectralGap hJ₀ hσ hgap
        ((hu.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).comp
          (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ ht ↦ ⟨mem_univ _,ht⟩))
        (hu₀ s) (hu₁ s)) s
  let b (n : ℕ) : ℝ := (n : ℝ) + 1
  let K (n : ℕ) := Box (-b n) (b n)
  have hK (n : ℕ) : IsCompact (K n) := isCompact_Icc.prod isCompact_Icc
  have hMono : Monotone K := by
    intro m n hmn
    have h : b m ≤ b n := add_le_add_left (Nat.cast_le.2 hmn) 1
    exact prod_mono (Icc_subset_Icc (neg_le_neg h) h) Subset.rfl
  have hUnion : ⋃ n,K n = S := by
    ext z
    constructor
    · rintro hz
      obtain ⟨n,hn⟩ := mem_iUnion.1 hz
      exact ⟨mem_univ _,hn.2⟩
    · intro hz
      obtain ⟨n,hn⟩ := exists_nat_gt |z.1|
      have h : |z.1| ≤ b n := hn.le.trans (le_add_of_nonneg_right zero_le_one)
      exact mem_iUnion.2 ⟨n,abs_le.1 h,hz.2⟩
  have hlim := tendsto_setIntegral_of_monotone (fun n ↦ (hK n).measurableSet) hMono
    (show IntegrableOn e (⋃ n,K n) by rw [hUnion]; exact heS)
  have h0 : Tendsto (fun n ↦ ∫ z in K n,e z) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hb : 0 < b n := by dsimp [b]; positivity
    change 0 = ∫ z in Box (-b n) (b n),e z
    rw [hWin _ _ (neg_lt_self hb),hAz,hAz,sub_self]
  rw [hUnion,hμ] at hlim
  exact tendsto_nhds_unique hlim h0

end JainFirst.StripCompactness
