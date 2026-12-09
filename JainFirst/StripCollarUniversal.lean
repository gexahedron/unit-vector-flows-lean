module

public import JainFirst.StripLpCokernel
public import JainFirst.StripParameterApproximation
public import JainFirst.StripUniversalRegularity

/-!
# Universal surjectivity with a fixed boundary collar

The parameter space is the actual supported compatible `Cᵏ` Banach space, chosen
once using a compact spatial image. Integral representation, exact parameter lifts
and the common-annihilator conclusion are proved here. A free interior open region
suffices: adjoint unique continuation propagates vanishing to the whole connected
strip domain. The geometric inputs are the explicitly stated test-section lift
and regular-point localization/density in that free region. No Fredholmness or
index of a strip realization is constructed in this module.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped Distributions ENNReal

namespace JainFirst.UREG

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : Opens ℂ} {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]

/-- Universal surjectivity for a constructed Banach parameter family supported away
from prescribed time collars. The `Lᵖ/Lᑫ` representative, approximation, and common
annihilator premises are conclusions. The Fredholm state operator, its interior
test formula, and geometric regular points on a nonempty free region are explicit inputs. -/
theorem exists_surjective_collarUniversal
    (A : E →L[ℝ] Lp V p ((volume : Measure ℂ).restrict (Ω : Set ℂ))) (hA : A.IsFredholm)
    {Jcr Scr : ℂ → V →L[ℝ] V} (hΩc : IsPreconnected (Ω : Set ℂ))
    (hJcr : ContDiffOn ℝ 3 Jcr Ω) (hScr : ContDiffOn ℝ 2 Scr Ω)
    (hJcr2 : ∀ z ∈ Ω, Jcr z * Jcr z = -1)
    (hp : 1 < p) (hpt : p ≠ (∞ : ℝ≥0∞)) (hq : 1 < q) (hqt : q ≠ (∞ : ℝ≥0∞))
    (htest : ∀ φ : 𝓓(Ω, V), ∃ x : E,
      A x =ᵐ[volume.restrict Ω] fun z ↦ fderiv ℝ (φ : ℂ → V) z 1 +
        Jcr z (fderiv ℝ (φ : ℂ → V) z Complex.I) + Scr z (φ z))
    (σ : SymplecticForm V) (J : ℝ × V → AlmostComplexStructure V) {k : ℕ}
    (hJ : ContDiff ℝ k fun x ↦ LinearMap.toContinuousLinearMap (J x).toLinearMap)
    (hJc : ∀ x, σ.Compatible (J x)) {v : ℂ → ℝ × V} (hv : Continuous v)
    {w : ℂ → V} (hw : MemLp w p ((volume : Measure ℂ).restrict (Ω : Set ℂ)))
    (hwc : ContinuousOn w Ω)
    (a b : ℝ) {C : Set V} (hC : IsCompact C) (hvC : ∀ z, (v z).2 ∈ C)
    {G U : Set ℂ} (hGΩ : G ⊆ Ω) (hU : IsOpen U) (hUne : U.Nonempty)
    (hUΩ : U ⊆ Ω) (hUG : U ⊆ closure G)
    (hGt : ∀ z ∈ G, (v z).1 ∈ Ioo a b)
    (hwne : ∀ z ∈ G, w z ≠ 0)
    (hinj : ∀ z ∈ G, (𝓝 (v z)).comap v ≤ 𝓝 z) :
    ∃ L : Compacts V,
      (∀ ℓ : Lp V p ((volume : Measure ℂ).restrict (Ω : Set ℂ)) →L[ℝ] ℝ,
        (∀ x, ℓ (A x) = 0) →
        (∀ Y, ℓ (compatibleParameterAction (k := k)
          (K := timeParameterSupport a b L) hv hw σ J Y) = 0) → ℓ = 0) ∧
      Surjective (A.coprod (compatibleParameterAction (k := k)
        (K := timeParameterSupport a b L) hv hw σ J)) := by
  obtain ⟨L, happrox⟩ := exists_timeSupported_parameterApproximation (k := k)
    hw hv σ J a b hC hvC
  have hann : ∀ ℓ : Lp V p ((volume : Measure ℂ).restrict (Ω : Set ℂ)) →L[ℝ] ℝ,
      (∀ x, ℓ (A x) = 0) →
      (∀ Y, ℓ (compatibleParameterAction (k := k)
        (K := timeParameterSupport a b L) hv hw σ J Y) = 0) → ℓ = 0 := by
    intro ℓ hℓA hℓB
    obtain ⟨η, hη, hηq, hrep⟩ := exists_continuousOn_Lp_cokernel A
      (hJcr.of_le (by norm_num)) (hScr.of_le (by norm_num)) hJcr2 hp hpt hq hqt htest ℓ hℓA
    have hclosed : closure (range (compatibleParameterAction (k := k)
        (K := timeParameterSupport a b L) hv hw σ J)) ⊆ {y | ℓ y = 0} :=
      closure_minimal (by rintro _ ⟨Y, rfl⟩; exact hℓB Y)
        (isClosed_eq ℓ.continuous continuous_const)
    have hηG : EqOn η 0 G := by
      intro z hz
      by_contra hηne
      have hzΩ := hGΩ hz
      obtain ⟨W₀, hW₀, hW₀Ω⟩ := mem_comap.1 (hinj z hz (Ω.isOpen.mem_nhds hzΩ))
      let W := W₀ ∩ (Ioo a b ×ˢ (univ : Set V))
      have hW : W ∈ 𝓝 (v z) := inter_mem hW₀
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hGt z hz, mem_univ _⟩)
      have hηc : ∀ᶠ y in 𝓝 z, ContinuousAt η y :=
        eventually_of_mem (Ω.isOpen.mem_nhds hzΩ) fun y hy ↦
          hη.continuousAt (Ω.isOpen.mem_nhds hy)
      have hwc' : ∀ᶠ y in 𝓝 z, ContinuousAt w y :=
        eventually_of_mem (Ω.isOpen.mem_nhds hzΩ) fun y hy ↦
          hwc.continuousAt (Ω.isOpen.mem_nhds hy)
      obtain ⟨Y, hY, -, hYW, hYJ, hpos⟩ :=
        exists_contDiff_mem_compatibleTangentSpace_integral_pos
          (μ := volume) (n := (k : ℕ∞)) hJ
          (fun x ↦ (hJc x).invariant) (hJc (v z)).tames
          (Eventually.of_forall fun y ↦ hv.continuousAt) hwc' hηc
          (hinj z hz) (hwne z hz) hηne hW
      have hYtime : tsupport Y ⊆ Icc a b ×ˢ (univ : Set V) := by
        intro x hx
        exact ⟨⟨(hYW hx).2.1.1.le, (hYW hx).2.1.2.le⟩, mem_univ _⟩
      obtain ⟨y, hy, hyB⟩ := happrox Y hY hYtime hYJ
      have hpair : (∫ z in Ω, η z (Y (v z) (w z))) = 0 := by
        calc
          (∫ z in Ω, η z (Y (v z) (w z))) = ∫ z in Ω, η z (y z) :=
            integral_congr_ae (hy.mono fun z hz ↦ congrArg (η z) hz.symm)
          _ = ℓ y := (hrep y).symm
          _ = 0 := hclosed hyB
      have hfull : (∫ z, η z (Y (v z) (w z))) = 0 := by
        rw [← hpair]
        apply (setIntegral_eq_integral_of_forall_compl_eq_zero _).symm
        intro z hz
        have hzero : Y (v z) = 0 := image_eq_zero_of_notMem_tsupport
          (fun h ↦ hz (hW₀Ω (hYW h).1))
        simp [hzero]
      exact hpos.ne' hfull
    have hηU : EqOn η 0 U :=
      (hηG.mono inter_subset_left).of_subset_closure (hη.mono hUΩ)
        continuousOn_const inter_subset_right (fun z hz ↦ hU.closure_inter ⟨hUG hz, hz⟩)
    have hweak := integral_apply_CR_eq_zero_of_Lp_cokernel A htest ℓ hℓA hrep
    have hzero := ae_zero_of_covector_annihilator_on_open hΩc hJcr hScr hJcr2 hq hqt
      hηq.memLpLoc hweak hU hUne hUΩ (ae_restrict_of_forall_mem hU.measurableSet hηU)
    ext y
    rw [hrep]
    have hpairzero : (fun z ↦ η z (y z)) =ᵐ[volume.restrict Ω] 0 :=
      hzero.mono fun z hz ↦ by simp [hz]
    rw [integral_congr_ae hpairzero]
    simp
  exact ⟨L, hann, surjective_coprod_of_annihilator hA hann⟩

end JainFirst.UREG
