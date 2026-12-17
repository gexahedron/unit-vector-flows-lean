module

public import JainFirst.Native.BlockF3WeightedCokernel
public import JainFirst.Native.WeightedAmbientHilbertAction
public import JainFirst.StripUniversalRegularity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.Holder

/-! Actual ambient-supported Hilbert variations detect every interior cokernel. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal

namespace JainFirst.Native.Slice.Block.F3

open JainFirst.UREG

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {A V S P : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Ω : Opens ℂ} {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]

/-- It suffices that the ambient-supported parameter directions have their actual
weighted action in the range closure, and that the fibre action is onto on the
free regular region. The proof tests a single smooth ambient bump at each such
point, before using weighted unique continuation. -/
theorem surjective_stripWeightedUniversal_of_ambientAction
    (L : S →L[ℝ] Lp V p (volume.restrict Ω)) (B : P →L[ℝ] Lp V p (volume.restrict Ω))
    (hL : L.IsFredholm)
    {Jcr Scr : ℂ → V →L[ℝ] V} (hΩ : IsPreconnected (Ω : Set ℂ))
    (hJcr : ContDiffOn ℝ 3 Jcr Ω) (hScr : ContDiffOn ℝ 2 Scr Ω)
    (hJsq : ∀ z ∈ Ω, Jcr z * Jcr z = -1)
    {κ : ℂ → ℝ} (hκ : ContinuousOn κ Ω) (hκne : ∀ z ∈ Ω, κ z ≠ 0)
    (hp : 1 < p) (hpt : p ≠ ⊤) (hq : 1 < q) (hqt : q ≠ ⊤)
    (htest : ∀ φ : 𝓓(Ω, V), ∃ x : S, L x =ᵐ[volume.restrict Ω] fun z ↦ κ z •
      (fderiv ℝ (φ : ℂ → V) z 1 + Jcr z (fderiv ℝ (φ : ℂ → V) z Complex.I) + Scr z (φ z)))
    (K : Compacts (ℝ × A)) (u : ℂ → ℝ × A) (hu : ContinuousOn u Ω)
    (a : ℂ → ℝ) (ha : ContinuousOn a Ω)
    (R : ℂ → (A →L[ℝ] A) →L[ℝ] V) (hR : ContinuousOn R Ω)
    {W : Set ℂ} (hW : IsOpen W) (hWne : W.Nonempty) (hWΩ : W ⊆ Ω)
    (hFree : ∀ z ∈ W, u z ∈ interior (K : Set (ℝ × A)) ∧ a z ≠ 0 ∧ Surjective (R z))
    (hInj : ∀ z ∈ W, (𝓝 (u z)).comap u ≤ 𝓝 z)
    (hApprox : ∀ F : SmoothFields K, ∃ y : Lp V p (volume.restrict Ω),
      y ∈ closure (range B) ∧ y =ᵐ[volume.restrict Ω] fun z ↦ a z • R z (F (u z))) :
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
    obtain ⟨hKz, haz, hOnto⟩ := hFree z hz
    obtain ⟨b, hb⟩ := hOnto ((a z * η z v)⁻¹ • v)
    let scalar (y : ℂ) := a y * η y (R y b)
    have hSc : ContinuousOn scalar Ω :=
      ha.mul (hη.clm_apply (hR.clm_apply continuousOn_const))
    have hScz : scalar z = 1 := by
      change a z * η z (R z b) = 1
      rw [hb, map_smul, smul_eq_mul, ← mul_left_comm, inv_mul_cancel₀ (mul_ne_zero haz hv)]
    let U := (Ω : Set ℂ) ∩ {y | 0 < scalar y}
    have hU : U ∈ 𝓝 z := inter_mem hΩz
      ((hSc.continuousAt hΩz).preimage_mem_nhds
        (isOpen_Ioi.mem_nhds (show 0 < scalar z by rw [hScz]; exact zero_lt_one)))
    obtain ⟨Q, hQ, hQU⟩ := mem_comap.1 (hInj z hz hU)
    have hQK : Q ∩ interior (K : Set (ℝ × A)) ∈ 𝓝 (u z) :=
      inter_mem hQ (isOpen_interior.mem_nhds hKz)
    obtain ⟨ψ, hψS, _, hψ, hψr, hψ₁⟩ :=
      exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) hQK
    let F : SmoothFields K := ⟨fun x ↦ ψ x • b, hψ.smul contDiff_const, fun x hx ↦ by
      have hp : x ∉ tsupport ψ := fun h ↦ hx (interior_subset (hψS h).2)
      change ψ x • b = 0
      rw [image_eq_zero_of_notMem_tsupport hp, zero_smul]⟩
    obtain ⟨y, hy, hyeq⟩ := hApprox F
    let f (w : ℂ) := ψ (u w) * scalar w
    have hf : (fun w ↦ η w (y w)) =ᵐ[volume.restrict Ω] f := by
      filter_upwards [hyeq] with w hw
      rw [hw]
      change η w (a w • R w (ψ (u w) • b)) = ψ (u w) * (a w * η w (R w b))
      simp only [map_smul, smul_eq_mul]
      ring
    have hfc : ContinuousOn f Ω := (hψ.continuous.comp_continuousOn hu).mul hSc
    have hNonneg (w : ℂ) : 0 ≤ f w := by
      by_cases hw : u w ∈ tsupport ψ
      · have hwU := hQU (hψS hw).1
        exact mul_nonneg (hψr (mem_range_self (u w))).1 hwU.2.le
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
    change ψ (u z) * scalar z = 0 at hzEq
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

end JainFirst.Native.Slice.Block.F3
