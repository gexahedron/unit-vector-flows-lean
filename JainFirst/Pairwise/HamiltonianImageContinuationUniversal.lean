module

public import JainFirst.Pairwise.HamiltonianImageContinuationVariation
public import JainFirst.Floer.ContinuationEnergy
public import JainFirst.Native.BlockF3WeightedCokernel
public import JainFirst.StripUniversalRegularity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.Ring

/-!
# Weighted universal surjectivity from actual continuation perturbations

An arbitrary native continuation solution, including a stationary solution,
admits the same local Hamiltonian test. A bump depends on the full source point,
so no simplicity or injectivity of the curve is needed. The theorem leaves the
analytic Banach chart realization explicit, but proves surjectivity rather than
assuming it: a weighted cokernel covector is detected in the source window and
then vanishes on the whole connected strip by adjoint unique continuation.
-/

@[expose] public noncomputable section

open Bundle Filter Function MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Manifold

namespace JainFirst.Floer

open JainFirst.UREG JainFirst.Native.Slice.Block.F3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local notation "S" => 𝓘(ℝ, ℝ × ℝ)
local notation "ρ" => Complex.equivRealProdCLM

variable {E H M V X P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E] [T2Space M] {form : SmoothTwoForm I M}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Ω : Opens ℂ} {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]

/-- Every realized Fredholm state linearization whose weighted interior tests
are the actual Cauchy--Riemann tests is universally onto if the parameter
linearization realizes the actual smooth source-supported Hamiltonian
directions (even just in its range closure). These directions are constructed
locally, not assumed onto. No regularity or finiteness of any individual
continuation moduli space is presumed. -/
theorem surjective_continuationWeightedUniversal_of_hamiltonianDirections
    (L : X →L[ℝ] Lp V p (volume.restrict Ω)) (B : P →L[ℝ] Lp V p (volume.restrict Ω))
    (hL : L.IsFredholm)
    {Jcr Scr : ℂ → V →L[ℝ] V} (hΩ : IsPreconnected (Ω : Set ℂ))
    (hJcr : ContDiffOn ℝ 3 Jcr Ω) (hScr : ContDiffOn ℝ 2 Scr Ω)
    (hJsq : ∀ z ∈ Ω, Jcr z * Jcr z = -1)
    {κ : ℂ → ℝ} (hκ : ContinuousOn κ Ω) (hκne : ∀ z ∈ Ω, κ z ≠ 0)
    (hp : 1 < p) (hpt : p ≠ ⊤) (hq : 1 < q) (hqt : q ≠ ⊤)
    (htest : ∀ φ : 𝓓(Ω, V), ∃ x : X, L x =ᵐ[volume.restrict Ω] fun z ↦ κ z •
      (fderiv ℝ (φ : ℂ → V) z 1 + Jcr z (fderiv ℝ (φ : ℂ → V) z Complex.I) + Scr z (φ z)))
    (hω : form.IsNondegenerate) {D : ContinuationData form}
    {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
    (u : ContinuationStrip D lower upper input output)
    (frame : ∀ z : ℂ, TangentSpace I (stripMap u.map (ρ z)) ≃L[ℝ] V)
    (hframe : ∀ v : (z : ℂ) → TangentSpace I (stripMap u.map (ρ z)),
      ContinuousOn (fun z ↦ (⟨stripMap u.map (ρ z), v z⟩ : TangentBundle I M)) Ω →
      ContinuousOn (fun z ↦ frame z (v z)) Ω)
    {W : Set ℂ} (hW : IsOpen W) (hWne : W.Nonempty) (hWΩ : W ⊆ Ω)
    (hApprox : ∀ K : ContinuationHamiltonian I M,
      HasCompactSupport (K : (ℝ × ℝ) × M → ℝ) →
      tsupport (K : (ℝ × ℝ) × M → ℝ) ⊆ (ρ '' W) ×ˢ univ →
      ∃ y : Lp V p (volume.restrict Ω), y ∈ closure (range B) ∧
        y =ᵐ[volume.restrict Ω] fun z ↦
          κ z • frame z (continuationHamiltonianDirection D u.map K (ρ z))) :
    Surjective (L.coprod B) := by
  apply surjective_coprod_of_annihilator hL
  intro ℓ hℓL hℓB
  obtain ⟨η, hη, hηLp, hrep, hweak⟩ := exists_continuousOn_weighted_cokernel L
    (hJcr.of_le (by norm_num)) (hScr.of_le (by norm_num)) hJsq hκ hκne hp hpt hq hqt htest ℓ hℓL
  have hClosed : closure (range B) ⊆ {y | ℓ y = 0} :=
    closure_minimal (by rintro _ ⟨b, rfl⟩; exact hℓB b)
      (isClosed_eq ℓ.continuous continuous_const)
  have hzero : EqOn η 0 W := by
    intro z hz
    by_contra hn
    have hΩz := Ω.isOpen.mem_nhds (hWΩ hz)
    have hηne : η z ≠ 0 := hn
    obtain ⟨v, hv⟩ : ∃ v : V, η z v ≠ 0 := by
      by_contra! h
      exact hηne (ContinuousLinearMap.ext (fun w ↦ h w))
    have hκz := hκne z (hWΩ hz)
    have hWindow : (ρ '' W) ×ˢ (univ : Set M) ∈ 𝓝 (ρ z, stripMap u.map (ρ z)) :=
      (((ρ).toHomeomorph.isOpenMap W hW).prod isOpen_univ).mem_nhds ⟨mem_image_of_mem _ hz, mem_univ _⟩
    obtain ⟨K, hKc, hKW, hK⟩ := exists_continuationHamiltonianDirection_eq hω D u.map (ρ z)
      ((frame z).symm ((κ z * η z v)⁻¹ • v)) hWindow
    let scalar (w : ℂ) := κ w * η w (frame w (continuationHamiltonianDirection D u.map K (ρ w)))
    have hu := u.continuous_stripMap
    have hDir := (continuous_continuationHamiltonianDirection hω D u.map K hu).comp (ρ).continuous
    have hSc : ContinuousOn scalar Ω :=
      hκ.mul (hη.clm_apply (hframe _ hDir.continuousOn))
    have hScz : scalar z = 1 := by
      unfold scalar
      rw [hK, ContinuousLinearEquiv.apply_symm_apply, map_smul, smul_eq_mul, ← mul_left_comm,
        inv_mul_cancel₀ (mul_ne_zero hκz hv)]
    let U := W ∩ {y | 0 < scalar y}
    have hU : U ∈ 𝓝 z := inter_mem (hW.mem_nhds hz)
      ((hSc.continuousAt hΩz).preimage_mem_nhds
        (isOpen_Ioi.mem_nhds (show 0 < scalar z by rw [hScz]; exact zero_lt_one)))
    obtain ⟨ψ, hψS, _, hψ, hψr, hψ₁⟩ :=
      exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) hU
    let b : C^∞⟮S, ℝ × ℝ; 𝓘(ℝ), ℝ⟯ :=
      ⟨fun a ↦ ψ ((ρ).symm a), (hψ.comp (ρ).symm.contDiff).contMDiff⟩
    let K' := continuationHamiltonianCutoff b K
    have hSub : tsupport (K' : (ℝ × ℝ) × M → ℝ) ⊆ tsupport (K : (ℝ × ℝ) × M → ℝ) :=
      continuationHamiltonianCutoff_tsupport_subset b K
    have hc' : HasCompactSupport (K' : (ℝ × ℝ) × M → ℝ) :=
      hKc.of_isClosed_subset (isClosed_tsupport _) hSub
    obtain ⟨y, hy, hyeq⟩ := hApprox K' hc' (hSub.trans hKW)
    let f (w : ℂ) := ψ w * scalar w
    have hf : (fun w ↦ η w (y w)) =ᵐ[volume.restrict Ω] f := by
      filter_upwards [hyeq] with w hw
      rw [hw]
      change η w (κ w • frame w (continuationHamiltonianDirection D u.map
        (continuationHamiltonianCutoff b K) (ρ w))) = f w
      rw [continuationHamiltonianDirection_cutoff]
      have hb : b (ρ w) = ψ w := congrArg ψ ((ρ).symm_apply_apply w)
      rw [hb]
      simp only [map_smul, smul_eq_mul, f, scalar]
      ring
    have hfc : ContinuousOn f Ω := hψ.continuous.continuousOn.mul hSc
    have hNonneg (w : ℂ) : 0 ≤ f w := by
      by_cases hw : w ∈ tsupport ψ
      · exact mul_nonneg (hψr (mem_range_self w)).1 (hψS hw).2.le
      · simp only [f, image_eq_zero_of_notMem_tsupport hw, zero_mul, le_refl]
    have hInt : Integrable f (volume.restrict Ω) := by
      have hi : MemLp (fun w ↦ η w (y w)) 1 ((volume : Measure ℂ).restrict Ω) :=
        (ContinuousLinearMap.id ℝ (V →L[ℝ] ℝ)).memLp_of_bilin 1 hηLp (Lp.memLp y)
      exact (memLp_one_iff_integrable.1 hi).congr hf
    have hInt₀ : ∫ w in Ω, f w = 0 := by
      rw [← integral_congr_ae hf, ← hrep y]
      exact hClosed hy
    have hAe := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hNonneg) hInt).1 hInt₀
    have hzEq := Measure.eqOn_open_of_ae_eq hAe Ω.isOpen hfc continuousOn_const (hWΩ hz)
    change ψ z * scalar z = 0 at hzEq
    rw [hψ₁, hScz, one_mul] at hzEq
    exact one_ne_zero hzEq
  have hηloc := hηLp.memLpLoc.continuousOn_smul hκ
  have hzero' : (fun z ↦ κ z • η z) =ᵐ[volume.restrict W] 0 :=
    ae_restrict_of_forall_mem hW.measurableSet (fun z hz ↦ by simp [hzero hz])
  have hvanish := ae_zero_of_covector_annihilator_on_open hΩ hJcr hScr hJsq hq hqt
    hηloc hweak hW hWne hWΩ hzero'
  have hηzero : η =ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [hvanish, ae_restrict_mem Ω.isOpen.measurableSet] with z hz hzo
    exact (smul_eq_zero.1 hz).resolve_left (hκne z hzo)
  ext y
  rw [hrep]
  have hAe : (fun z ↦ η z (y z)) =ᵐ[volume.restrict Ω] 0 :=
    hηzero.mono (fun z hz ↦ by simp only [hz, Pi.zero_apply, zero_apply])
  rw [integral_congr_ae hAe]
  simp

end JainFirst.Floer
