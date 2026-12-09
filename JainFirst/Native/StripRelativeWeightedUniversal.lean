module

public import JainFirst.Native.StripRelativeVariationDetection
public import JainFirst.Native.BlockF3WeightedCokernel
public import JainFirst.StripUniversalRegularity

/-! The weighted universal operator is onto once the actual parameter action realizes
the localized compatible directions in its range closure. -/

public noncomputable section

open Bundle Filter Function MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Manifold

namespace JainFirst.Native.Slice.Block.F3

open JainFirst.UREG

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E H M V S P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Ω : Opens ℂ} {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]

local notation "ν" => (Measure.restrict (volume : Measure ℂ) (Ω : Set ℂ))
local notation "JType" => ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ) ℝ ⊤
local notation "Field" => Cₛ^∞⟮ModelWithCorners.prod (𝓘(ℝ)) I; E →L[ℝ] E,
  fun r : ℝ × M ↦ verticalTangentBundle I M 𝓘(ℝ) ℝ r →L[ℝ]
    verticalTangentBundle I M 𝓘(ℝ) ℝ r⟯

/-- Interior CR tests and genuine target-bundle variations kill every continuous weighted
annihilator. The only parameter premise is approximation of the actual framed action by the
chosen differentiable parameter space. -/
theorem surjective_stripRelativeWeightedUniversal_of_variationRangeOn
    (A : S →L[ℝ] Lp V p ν) (B : P →L[ℝ] Lp V p ν) (hA : A.IsFredholm)
    {Jcr Scr : ℂ → V →L[ℝ] V} (hΩc : IsPreconnected (Ω : Set ℂ))
    (hJcr : ContDiffOn ℝ 3 Jcr Ω) (hScr : ContDiffOn ℝ 2 Scr Ω)
    (hJcr2 : ∀ z ∈ Ω, Jcr z * Jcr z = -1)
    {κ : ℂ → ℝ} (hκ : ContinuousOn κ Ω) (hκne : ∀ z ∈ Ω, κ z ≠ 0)
    (hp : 1 < p) (hpt : p ≠ ⊤) (hq : 1 < q) (hqt : q ≠ ⊤)
    (htest : ∀ φ : 𝓓(Ω, V), ∃ x : S, A x =ᵐ[ν] fun z ↦ κ z •
      (fderiv ℝ (φ : ℂ → V) z 1 + Jcr z (fderiv ℝ (φ : ℂ → V) z Complex.I) + Scr z (φ z)))
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (J : JType)
    (hJ : ∀ r : ℝ × M, (hσ.symplecticFormAt r.2).Compatible (J.almostComplexStructureAt r))
    (O : Set (ℝ × M)) (hO : IsOpen O) (u : ℂ → M) (w : (z : ℂ) → TangentSpace I (u z))
    (frame : (z : ℂ) → TangentSpace I (u z) ≃L[ℝ] V)
    (hw : ContinuousOn (fun z ↦ (⟨u z, w z⟩ : TangentBundle I M)) Ω)
    (hframe : ∀ η : ℂ → V →L[ℝ] ℝ, ContinuousOn η Ω →
      ContinuousOn (fun z ↦ (⟨u z, (η z).comp (frame z).toContinuousLinearMap⟩ :
        CotangentBundle I M)) Ω)
    {W : Set ℂ} (hW : IsOpen W) (hWne : W.Nonempty) (hWΩ : W ⊆ Ω)
    (hfree : ∀ z ∈ W, (z.im, u z) ∈ O)
    (hwne : ∀ z ∈ W, w z ≠ 0)
    (hinj : ∀ z ∈ W, (𝓝 (z.im, u z)).comap (fun y ↦ (y.im, u y)) ≤ 𝓝 z)
    (hApprox : ∀ Y : Field, IsCompact Y.tsupport → Y.tsupport ⊆ O →
      (∀ r : ℝ × M, (Y r).toLinearMap ∈
        (hσ.symplecticFormAt r.2).compatibleTangentSpace (J.almostComplexStructureAt r)) →
      ∃ y : Lp V p ν, y ∈ closure (range B) ∧
        y =ᵐ[ν] fun z ↦ κ z • frame z (Y (z.im, u z) (w z))) :
    Surjective (A.coprod B) := by
  apply surjective_coprod_of_annihilator hA
  intro ℓ hℓA hℓB
  obtain ⟨η, hη, hηLp, hrep, hweak⟩ := exists_continuousOn_weighted_cokernel A
    (hJcr.of_le (by norm_num)) (hScr.of_le (by norm_num)) hJcr2 hκ hκne hp hpt hq hqt htest ℓ hℓA
  have hclosed : closure (range B) ⊆ {y | ℓ y = 0} :=
    closure_minimal (by rintro _ ⟨a, rfl⟩; exact hℓB a)
      (isClosed_eq ℓ.continuous continuous_const)
  let ηphys (z : ℂ) : TangentSpace I (u z) →L[ℝ] ℝ :=
    (κ z • η z).comp (frame z).toContinuousLinearMap
  have hηphys := hframe (fun z ↦ κ z • η z) (hκ.smul hη)
  have hzero : EqOn η 0 W := by
    intro z hz
    by_contra hn
    have hzΩ := Ω.isOpen.mem_nhds (hWΩ hz)
    have hpne : ηphys z ≠ 0 := by
      intro he
      apply hn
      ext a
      have ha := DFunLike.congr_fun he ((frame z).symm a)
      change κ z * η z (frame z ((frame z).symm a)) = (0 : ℝ) at ha
      rw [(frame z).apply_symm_apply] at ha
      exact (mul_eq_zero.mp ha).resolve_left (hκne z (hWΩ hz))
    obtain ⟨W₀, hW₀, hW₀Ω⟩ := mem_comap.1 (hinj z hz hzΩ)
    let Q := W₀ ∩ (O)
    have hQ : Q ∈ 𝓝 (z.im, u z) := inter_mem hW₀
      (hO.mem_nhds (hfree z hz))
    have hv' : ∀ᶠ y in 𝓝 z, ContinuousAt
        (fun y ↦ (⟨u y, w y⟩ : TangentBundle I M)) y :=
      eventually_of_mem hzΩ fun y hy ↦ hw.continuousAt (Ω.isOpen.mem_nhds hy)
    have he' : ∀ᶠ y in 𝓝 z, ContinuousAt
        (fun y ↦ (⟨u y, ηphys y⟩ : CotangentBundle I M)) y :=
      eventually_of_mem hzΩ fun y hy ↦ hηphys.continuousAt (Ω.isOpen.mem_nhds hy)
    obtain ⟨Y, hY, hYQ, hYJ, hpos⟩ := exists_stripVariation_integral_pos
      (μ := volume) hσ J hJ Complex.continuous_im hv' he' (hinj z hz) (hwne z hz) hpne hQ
    obtain ⟨y, hyB, hy⟩ := hApprox Y hY (hYQ.trans inter_subset_right) hYJ
    have hpair : (∫ x in Ω, ηphys x (Y (x.im, u x) (w x))) = 0 := by
      calc
        _ = ∫ x in Ω, η x (y x) := by
          apply integral_congr_ae
          filter_upwards [hy] with x hx
          change (κ x • η x) (frame x (Y (x.im, u x) (w x))) = η x (y x)
          rw [hx, map_smul]
          rfl
        _ = ℓ y := (hrep y).symm
        _ = 0 := hclosed hyB
    have hfull : (∫ x, ηphys x (Y (x.im, u x) (w x))) = 0 := by
      rw [← hpair]
      apply (setIntegral_eq_integral_of_forall_compl_eq_zero _).symm
      intro x hx
      have hYzero := Y.eq_zero_of_notMem_tsupport
        (fun h ↦ hx (hW₀Ω (hYQ h).1))
      rw [hYzero, zero_apply, map_zero]
    exact hpos.ne' hfull
  have hηloc := hηLp.memLpLoc.continuousOn_smul hκ
  have hzero' : (fun z ↦ κ z • η z) =ᵐ[volume.restrict W] 0 :=
    ae_restrict_of_forall_mem hW.measurableSet (fun z hz ↦ by simp [hzero hz])
  have hvanish := ae_zero_of_covector_annihilator_on_open hΩc hJcr hScr hJcr2 hq hqt
    hηloc hweak hW hWne hWΩ hzero'
  have hηzero : η =ᵐ[ν] 0 := by
    filter_upwards [hvanish, ae_restrict_mem Ω.isOpen.measurableSet] with z hz hzΩ
    exact (smul_eq_zero.1 hz).resolve_left (hκne z hzΩ)
  ext y
  rw [hrep]
  have hz : (fun z ↦ η z (y z)) =ᵐ[ν] 0 :=
    hηzero.mono fun z hz ↦ by simp only [hz, Pi.zero_apply, zero_apply]
  rw [integral_congr_ae hz]
  simp

/-- Specialization to a fixed frozen target set in straightened strip coordinates. -/
theorem surjective_stripRelativeWeightedUniversal_of_variationRange
    (A : S →L[ℝ] Lp V p ν) (B : P →L[ℝ] Lp V p ν) (hA : A.IsFredholm)
    {Jcr Scr : ℂ → V →L[ℝ] V} (hΩc : IsPreconnected (Ω : Set ℂ))
    (hJcr : ContDiffOn ℝ 3 Jcr Ω) (hScr : ContDiffOn ℝ 2 Scr Ω)
    (hJcr2 : ∀ z ∈ Ω, Jcr z * Jcr z = -1)
    {κ : ℂ → ℝ} (hκ : ContinuousOn κ Ω) (hκne : ∀ z ∈ Ω, κ z ≠ 0)
    (hp : 1 < p) (hpt : p ≠ ⊤) (hq : 1 < q) (hqt : q ≠ ⊤)
    (htest : ∀ φ : 𝓓(Ω, V), ∃ x : S, A x =ᵐ[ν] fun z ↦ κ z •
      (fderiv ℝ (φ : ℂ → V) z 1 + Jcr z (fderiv ℝ (φ : ℂ → V) z Complex.I) + Scr z (φ z)))
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (J : JType)
    (hJ : ∀ r : ℝ × M, (hσ.symplecticFormAt r.2).Compatible (J.almostComplexStructureAt r))
    (U : Set M) (hU : IsClosed U) (u : ℂ → M) (w : (z : ℂ) → TangentSpace I (u z))
    (frame : (z : ℂ) → TangentSpace I (u z) ≃L[ℝ] V)
    (hw : ContinuousOn (fun z ↦ (⟨u z, w z⟩ : TangentBundle I M)) Ω)
    (hframe : ∀ η : ℂ → V →L[ℝ] ℝ, ContinuousOn η Ω →
      ContinuousOn (fun z ↦ (⟨u z, (η z).comp (frame z).toContinuousLinearMap⟩ :
        CotangentBundle I M)) Ω)
    {W : Set ℂ} (hW : IsOpen W) (hWne : W.Nonempty) (hWΩ : W ⊆ Ω)
    (hfree : ∀ z ∈ W, (z.im, u z) ∈ Ioo (0 : ℝ) 1 ×ˢ Uᶜ)
    (hwne : ∀ z ∈ W, w z ≠ 0)
    (hinj : ∀ z ∈ W, (𝓝 (z.im, u z)).comap (fun y ↦ (y.im, u y)) ≤ 𝓝 z)
    (hApprox : ∀ Y : Field, IsCompact Y.tsupport → Y.tsupport ⊆ Ioo (0 : ℝ) 1 ×ˢ Uᶜ →
      (∀ r : ℝ × M, (Y r).toLinearMap ∈
        (hσ.symplecticFormAt r.2).compatibleTangentSpace (J.almostComplexStructureAt r)) →
      ∃ y : Lp V p ν, y ∈ closure (range B) ∧
        y =ᵐ[ν] fun z ↦ κ z • frame z (Y (z.im, u z) (w z))) :
    Surjective (A.coprod B) := by
  exact surjective_stripRelativeWeightedUniversal_of_variationRangeOn A B hA hΩc hJcr hScr hJcr2
    hκ hκne hp hpt hq hqt htest hσ J hJ _ (isOpen_Ioo.prod hU.isOpen_compl)
    u w frame hw hframe hW hWne hWΩ hfree hwne hinj hApprox

end JainFirst.Native.Slice.Block.F3
