module

public import JainFirst.Unconditional.ContinuationEndWindowPassage.Estimate
public import JainFirst.Unconditional.ContinuationEndWindowPassage.ExactWindow
public import JainFirst.Floer.StripDensityBeforeEnergy
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! Compact-local first derivative bounds on escaping exact endpoint windows. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationEndWindowPassage

open Floer Extraction.SmallEnergy

set_option autoImplicit false

variable {E H M Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M} {P : StripData form}

local notation "R2" => (ℝ × ℝ)
local notation "Mapp" => C(ChordInterval × ChordInterval, M)
/-- A relative ball in the original closed strip. -/
def relativeBall (z : R2) (r : ℝ) : Set R2 := ball z r ∩ closedStrip

local notation "W" => relativeBall

/-- All the local hypotheses used by the confined strip estimate, on the
given exact endpoint data and the original brane labels. -/
def LocalGradientEstimate (P : StripData form) (i : M → Y) (L₀ L₁ K : Set M)
    (δ C : ℝ) : Prop :=
  ∀ (m : Mapp) ⦃z : R2⦄ ⦃r : ℝ⦄,
    z ∈ closedStrip → 0 < r → r ≤ 1 / 4 →
    ContMDiffOn 𝓘(ℝ, R2) I ∞ (stripMap m) closedStrip →
    (∀ q ∈ ball z r ∩ openStrip,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (P.domainStructure q (stripMap m q))
        (form.perturbedMFDeriv (fun _ _ ↦ 0)
          (fun w x ↦ P.hamiltonian (w.2, x)) (stripMap m) q).toLinearMap) →
    (∀ q ∈ ball z r, q.2 = 0 → stripMap m q ∈ L₀) →
    (∀ q ∈ ball z r, q.2 = 1 → stripMap m q ∈ L₁) →
    MapsTo (stripMap m) (W z r) K → IntegrableOn (stripDensity P m) (W z r) →
    0 ≤ r ^ 2 + ∫ y in W z r, stripDensity P m y →
    r ^ 2 + ∫ y in W z r, stripDensity P m y < δ →
    r ^ 2 * ‖fderivWithin ℝ (i ∘ stripMap m) closedStrip z‖ ^ 2 ≤
      C * (r ^ 2 + ∫ y in W z r, stripDensity P m y)

/-- The selected endpoint supplies the gradient estimates using just its own
frozen structures at the two edges, even when they differ. -/
theorem exists_localGradientEstimate
    [FiniteDimensional ℝ E] [I.Boundaryless]
    {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
    [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
    [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
    [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
    (hform : form.IsNondegenerate) {ι : M → Y} (hι : ContMDiff I 𝓘(ℝ, Y) 1 ι)
    (hιe : Topology.IsEmbedding ι) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hform.IsLagrangianEmbedding I₀ j₀) (hj₁ : hform.IsLagrangianEmbedding I₁ j₁)
    (hclosed₀ : IsClosed (range j₀)) (hclosed₁ : IsClosed (range j₁))
    {K : Set M} (hK : IsCompact K) :
    ∃ δ > 0, ∃ C ≥ 0, LocalGradientEstimate P ι (range j₀) (range j₁) K δ C := by
  let J (t : ℝ) := P.complexStructure.freezeSmooth t
  have hJ (t : ℝ) : form.Tames (J t) := by
    rw [SmoothTwoForm.tames_iff]
    intro x v hv
    change 0 < form.eval₂ x v ((J t).toEndomorphism x v)
    simpa only [J, ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply, ContMDiffAlmostComplexStructureFamily.tangentEndomorphism] using P.tame t x v hv
  obtain ⟨δ, hδ, C, hC, hev⟩ := exists_confined_local_strip_gradient
    hform hι hιe (hJ 0) (hJ 1) hj₀ hj₁ hclosed₀ hclosed₁ hK
    (P := fun _ ↦ P) (fun _ x ↦ by
      simp only [J, ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
        ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply, ContMDiffAlmostComplexStructureFamily.tangentEndomorphism]
      exact ⟨rfl, rfl⟩)
    (stripLower_halfChartDataConvergeWithin_const hform P _)
    (stripUpper_halfChartDataConvergeWithin_const hform P _)
  obtain ⟨p, hp⟩ := hev.exists
  exact ⟨δ, hδ, C, hC, hp⟩

/-- One slightly larger relative ball with exact data and small energy
controls derivatives at all points of its concentric smaller relative ball. -/
theorem shifted_gradient_bound_near {i : M → Y} {L₀ L₁ K : Set M} {δ C : ℝ}
    (hEstimate : LocalGradientEstimate P i L₀ L₁ K δ C) (hδ : 0 < δ) (hC : 0 ≤ C)
    {D : ℕ → ContinuationData form} {lower upper : ℕ → ChordInterval → Set M}
    {input output : ℕ → C(ChordInterval, M)}
    (u : ∀ n, ContinuationStrip (D n) (lower n) (upper n) (input n) (output n))
    (a : ℕ → ℝ) (A : ℕ → Set ℝ)
    (hExact : ∀ n, (D n).ExactOnStripData P (A n))
    (hL₀ : ∀ n s, s ∈ A n → lower n (stripParameter s) = L₀)
    (hL₁ : ∀ n s, s ∈ A n → upper n (stripParameter s) = L₁)
    (hConf : ∀ n, MapsTo (stripMap (compactStripShift (a n) (u n).map)) closedStrip K)
    {z₀ : R2} {r : ℝ} (hr : 0 < r)
    (hEn : ∀ᶠ n in atTop,
      (∀ q ∈ W z₀ r, q.1 + a n ∈ A n) ∧
      (∫ q in W z₀ r, stripDensity P (compactStripShift (a n) (u n).map) q) < δ / 2) :
    ∃ B ≥ 0, ∀ᶠ n in atTop, ∀ z ∈ W z₀ (r / 2),
      ‖fderivWithin ℝ (i ∘ stripMap (compactStripShift (a n) (u n).map)) closedStrip z‖ ≤ B := by
  let ρ := min (r / 4) (min (1 / 4) (δ / 4))
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hρ4 : ρ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hρδ : ρ ≤ δ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hρr : ρ ≤ r / 4 := min_le_left _ _
  have hρsq : ρ ^ 2 < δ / 2 := by
    have : ρ ^ 2 ≤ (1 / 4) * (δ / 4) := by
      rw [sq]; exact mul_le_mul hρ4 hρδ hρ.le (by norm_num)
    linarith
  refine ⟨C * δ / ρ ^ 2 + 1, by positivity, ?_⟩
  filter_upwards [hEn] with n hn z hz
  let m := compactStripShift (a n) (u n).map
  let e := stripDensity P m
  have hSub : ball z ρ ⊆ ball z₀ r := by
    intro q hq
    have hq' := mem_ball.1 hq
    have hz' := mem_ball.1 hz.1
    exact mem_ball.2 ((dist_triangle q z z₀).trans_lt (by linarith))
  have hWSub : W z ρ ⊆ W z₀ r := inter_subset_inter_left _ hSub
  have hS_closed : IsClosed (closedStrip : Set R2) := isClosed_Icc.preimage continuous_snd
  have hMeas (x : R2) (R : ℝ) : MeasurableSet (W x R) :=
    measurableSet_ball.inter hS_closed.measurableSet
  have hInt : IntegrableOn e (W z₀ r) :=
    shifted_density_integrable (u n) (hExact n) (a n) (hMeas z₀ r) inter_subset_right hn.1
  have hPos : 0 ≤ᵐ[volume.restrict (W z₀ r)] e := by
    apply (ae_restrict_iff' (hMeas z₀ r)).2
    filter_upwards [closedStrip_ae_le_openStrip (S := W z₀ r) inter_subset_right] with q hq hqW
    exact stripDensity_nonneg_of_equation P m q
      ((u n).compactStripShift_equation_onEnd (hExact n) (a n) q (hq hqW) (hn.1 q hqW))
  have hSmallPos : 0 ≤ᵐ[volume.restrict (W z ρ)] e :=
    ae_mono (Measure.restrict_mono hWSub le_rfl) hPos
  have hE0 := integral_nonneg_of_ae hSmallPos
  have hEle : (∫ q in W z ρ, e q) ≤ ∫ q in W z₀ r, e q :=
    setIntegral_mono_set hInt hPos (Eventually.of_forall hWSub)
  have hEδ : ρ ^ 2 + ∫ q in W z ρ, e q < δ := by linarith [hn.2]
  have h := hEstimate m hz.2 hρ hρ4 ((u n).compactStripShift_smooth (a n))
    (fun q hq ↦ shifted_intrinsic_equation (u n) (hExact n) (a n) hq.2
      (hn.1 q ⟨hSub hq.1, Ioo_subset_Icc_self hq.2⟩))
    (fun q hq hq0 ↦ shifted_at_lower (u n) (hL₀ n) (a n) hq0
      (hn.1 q ⟨hSub hq, by simp [closedStrip, hq0]⟩))
    (fun q hq hq1 ↦ shifted_at_upper (u n) (hL₁ n) (a n) hq1
      (hn.1 q ⟨hSub hq, by simp [closedStrip, hq1]⟩))
    (fun q hq ↦ hConf n hq.2) (hInt.mono_set hWSub) (by positivity) hEδ
  set d := ‖fderivWithin ℝ (i ∘ stripMap m) closedStrip z‖
  have hCm := mul_le_mul_of_nonneg_left hEδ.le hC
  have hd : d ^ 2 ≤ C * δ / ρ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hd' : d ≤ d ^ 2 + 1 := by nlinarith [sq_nonneg (d - 1 / 2)]
  linarith

end JainFirst.Unconditional.ContinuationEndWindowPassage

/-- info: 'JainFirst.Unconditional.ContinuationEndWindowPassage.shifted_gradient_bound_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndWindowPassage.shifted_gradient_bound_near

/-- info: 'JainFirst.Unconditional.ContinuationEndWindowPassage.exists_localGradientEstimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndWindowPassage.exists_localGradientEstimate
