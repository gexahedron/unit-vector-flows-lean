module

public import JainFirst.Native.BlockF3Parameters
public import JainFirst.StripLpCokernel
public import JainFirst.StripUniversalRegularity
import all JainFirst.StripSectionCayleyLp

/-!
# The relative supported cokernel argument

Compatible variations supported away from both entire endpoint slices and a
closed corner neighbourhood kill the cokernel on a nonempty free region.
Adjoint unique continuation propagates this vanishing to the connected strip.
The parameter space is an actual complete second-countable relative Cayley
space, and all local tests have exact lifts in that space.

The hypotheses state the remaining geometric and operator realizations:
Fredholmness, the interior test formula, and regular injective points in a
nonempty region outside the frozen neighbourhood. Neither Fredholmness nor
existence of those points is inferred merely from this annihilator argument.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal

namespace JainFirst.Native.Slice.Block.F3

open JainFirst.UREG

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : Opens ℂ} {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]

/-- Relative universal surjectivity with actual supported Banach parameters.
All cokernel representation and parameter-lift conclusions are proved here.
The displayed Fredholm, test-section and free regular-point hypotheses remain explicit. -/
theorem exists_surjective_relativeUniversal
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
    (hJc : ∀ x, σ.Compatible (J x))
    (U : Set V) (hU : IsClosed U)
    {v : ℂ → ℝ × V} (hv : Continuous v)
    {w : ℂ → V} (hw : MemLp w p ((volume : Measure ℂ).restrict (Ω : Set ℂ)))
    (hwc : ContinuousOn w Ω)
    {D : Set V} (hD : IsCompact D) (hvD : ∀ z, (v z).2 ∈ D)
    {G O : Set ℂ} (hGΩ : G ⊆ Ω) (hO : IsOpen O) (hOne : O.Nonempty)
    (hOΩ : O ⊆ Ω) (hOG : O ⊆ closure G)
    (hGfree : ∀ z ∈ G, v z ∈ Ioo (0 : ℝ) 1 ×ˢ Uᶜ)
    (hwne : ∀ z ∈ G, w z ≠ 0)
    (hinj : ∀ z ∈ G, (𝓝 (v z)).comap v ≤ 𝓝 z) :
    ∃ L : Compacts V,
      Surjective (A.coprod (cayleyParameterAction
        (K := timeParameterSupport 0 1 L) (fun _ ↦ σ) J (frozenSet U)
        hJ hv hw (fun x ↦ (hJc x).invariant))) := by
  obtain ⟨L, hlift⟩ := exists_uniform_relativeParameter_lifts (S := ℂ)
    (μ := (volume : Measure ℂ).restrict (Ω : Set ℂ)) (p := p) (k := k)
    (fun _ ↦ σ) J U hJ (fun x ↦ (hJc x).invariant) hD
  let B := cayleyParameterAction (K := timeParameterSupport 0 1 L)
    (fun _ ↦ σ) J (frozenSet U) hJ hv hw (fun x ↦ (hJc x).invariant)
  refine ⟨L, surjective_coprod_of_annihilator hA ?_⟩
  intro ℓ hℓA hℓB
  obtain ⟨η, hη, hηq, hrep⟩ := exists_continuousOn_Lp_cokernel A
    (hJcr.of_le (by norm_num)) (hScr.of_le (by norm_num)) hJcr2
    hp hpt hq hqt htest ℓ hℓA
  have hηG : EqOn η 0 G := by
    intro z hz
    by_contra hηne
    have hzΩ := hGΩ hz
    obtain ⟨W₀, hW₀, hW₀Ω⟩ := mem_comap.1 (hinj z hz (Ω.isOpen.mem_nhds hzΩ))
    let W := W₀ ∩ (Ioo (0 : ℝ) 1 ×ˢ Uᶜ)
    have hW : W ∈ 𝓝 (v z) := inter_mem hW₀
      ((isOpen_Ioo.prod hU.isOpen_compl).mem_nhds (hGfree z hz))
    have hηc : ∀ᶠ y in 𝓝 z, ContinuousAt η y :=
      eventually_of_mem (Ω.isOpen.mem_nhds hzΩ) fun y hy ↦
        hη.continuousAt (Ω.isOpen.mem_nhds hy)
    have hwc' : ∀ᶠ y in 𝓝 z, ContinuousAt w y :=
      eventually_of_mem (Ω.isOpen.mem_nhds hzΩ) fun y hy ↦
        hwc.continuousAt (Ω.isOpen.mem_nhds hy)
    obtain ⟨Y, hY, _, hYW, hYJ, hpos⟩ :=
      exists_contDiff_mem_compatibleTangentSpace_integral_pos
        (μ := volume) (n := (k : ℕ∞)) hJ
        (fun x ↦ (hJc x).invariant) (hJc (v z)).tames
        (Eventually.of_forall fun y ↦ hv.continuousAt) hwc' hηc
        (hinj z hz) (hwne z hz) hηne hW
    obtain ⟨C, hC⟩ := hlift v hv hvD w hw Y hY (hYW.trans inter_subset_right) hYJ
    have hpair : (∫ z in Ω, η z (Y (v z) (w z))) = 0 := by
      calc
        (∫ z in Ω, η z (Y (v z) (w z))) = ∫ z in Ω, η z (B C z) :=
          integral_congr_ae (hC.mono fun z hz ↦ congrArg (η z) hz.symm)
        _ = ℓ (B C) := (hrep _).symm
        _ = 0 := hℓB C
    have hfull : (∫ z, η z (Y (v z) (w z))) = 0 := by
      rw [← hpair]
      apply (setIntegral_eq_integral_of_forall_compl_eq_zero _).symm
      intro z hz
      have hzero : Y (v z) = 0 := image_eq_zero_of_notMem_tsupport
        (fun h ↦ hz (hW₀Ω (hYW h).1))
      simp [hzero]
    exact hpos.ne' hfull
  have hηO : EqOn η 0 O :=
    (hηG.mono inter_subset_left).of_subset_closure (hη.mono hOΩ)
      continuousOn_const inter_subset_right (fun z hz ↦ hO.closure_inter ⟨hOG hz, hz⟩)
  have hweak := integral_apply_CR_eq_zero_of_Lp_cokernel A htest ℓ hℓA hrep
  have hzero := ae_zero_of_covector_annihilator_on_open hΩc hJcr hScr hJcr2
    hq hqt hηq.memLpLoc hweak hO hOne hOΩ
      (ae_restrict_of_forall_mem hO.measurableSet hηO)
  ext y
  rw [hrep]
  have hpairzero : (fun z ↦ η z (y z)) =ᵐ[volume.restrict Ω] 0 :=
    hzero.mono fun z hz ↦ by simp [hz]
  rw [integral_congr_ae hpairzero]
  simp

end JainFirst.Native.Slice.Block.F3
