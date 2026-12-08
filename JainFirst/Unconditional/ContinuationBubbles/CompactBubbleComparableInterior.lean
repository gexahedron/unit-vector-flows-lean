module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentResidualReadback
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckComparableBifurcation
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingTrimmed
import all JainFirst.Floer.Strip

/-! On the exact selected compact physical sequence the punctured
comparable scale is either a true sphere or a smaller native charge. -/

@[expose] public noncomputable section

open Bornology Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable ContinuationCentralEquationPassage ContinuationCentralSmallEnergy StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "I" => sphereProductModel (Dart E)
local notation "Ω" => sphereProductForm (Dart E)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IG" => ModelWithCorners.prod IR I
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "P" => ({0} : Set ℂ)ᶜ
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)
local notation "aff" => StableExtraction.planeRescale

variable {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval, Dart E → UnitSphere)}

/-- Comparable affine maps send every fixed compact source into the exact
physical neighbourhood as the centre and the raw dilation converge. -/
theorem compact_comparable_affine_eventually_maps
    {c : ℕ → ℂ} {d : ℕ → ℝ} {q : ℂ} {O : Set ℂ}
    (hO : O ∈ 𝓝 q) (hc : Tendsto c atTop (𝓝 q)) (hd : ∀ n, 0 < d n)
    (hd₀ : Tendsto d atTop (𝓝 0)) {T : Set ℂ} (hT : IsCompact T) :
    ∀ᶠ n in atTop, MapsTo (aff (c n) (d n)) T O := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨C,hC⟩ := hT.isBounded.subset_closedBall (0 : ℂ)
  have hD : Tendsto (fun n ↦ d n * (|C|+1)) atTop (𝓝 0) :=
    by simpa only [zero_mul] using hd₀.mul_const (|C|+1)
  filter_upwards [hc.eventually (ball_mem_nhds q (half_pos hr)),
    hD.eventually (Iio_mem_nhds (half_pos hr))] with n hc' hd' z hz
  apply hsub
  apply mem_ball.2
  have hzC : ‖z‖ ≤ |C|+1 := by
    have hz' := mem_closedBall.1 (hC hz)
    rw [dist_zero_right] at hz'
    linarith [le_abs_self C]
  have hzQ : dist (aff (c n) (d n) z) (c n) ≤ d n*(|C|+1) := by
    rw [dist_eq_norm,StableExtraction.planeRescale,add_sub_cancel_left,norm_smul,
      Real.norm_eq_abs,abs_of_pos (hd n)]
    exact mul_le_mul_of_nonneg_left hzC (hd n).le
  exact (dist_triangle _ (c n) q).trans_lt (by linarith [mem_ball.1 hc'])

/-- The compact comparable-plane input applies to the retained central
or exact autonomous collar maps. B is total mass, not residual mass. -/
theorem compact_selected_comparable_sphere_or_smaller_charge
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (s : ℕ → ℝ) (D' : ContinuationData Ω)
    {p : R2} (hp : p ∈ openStrip) (hData : CompactBubbleLocalDatum u σ s D' p)
    {c x : ℕ → ℂ} {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hRad : ∀ n, ‖x n-c n‖ = d n)
    (hc : Tendsto c atTop (𝓝 (LInv p))) (hd₀ : Tendsto d atTop (𝓝 0))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (σ n)).energy ≤ B)
    {δ : ℝ} (hδ : 0 < δ)
    (hCharge : ∀ᶠ n in atTop, δ ≤ ∫ z in ball (x n) (d n/4),
      selectedShiftedBubbleDensity u σ s n z) :
    let v := selectedBubbleWindowMap u σ s
    let g := selectedShiftedBubbleDensity u σ s
    let e := compactNeckEuclideanReadback (E := E)
    (∃ δ' > 0, ∃ (κ : ℕ → ℕ) (q : ℂ) (y : ℕ → ℂ) (r : ℕ → ℝ),
      StrictMono κ ∧ q ≠ 0 ∧ (∀ n, y n ≠ 0) ∧ Tendsto y atTop (𝓝 q) ∧
      (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ n,
        δ' ≤ ∫ z in ball (aff (c (κ n)) (d (κ n)) (y n)) (d (κ n)*r n), g (κ n) z)) ∨
    (∃ (κ : ℕ → ℕ) (w : ℂ → R2 × X) (S : HolomorphicSphere (D'.complexStructure.freezeSmooth p)),
      StrictMono κ ∧ ContMDiffOn IC IG ∞ w P ∧
      (∀ z ∈ P, S.val (z : OnePoint ℂ) = (w z).2) ∧ (∃ z y, S.val z ≠ S.val y) ∧
      δ ≤ S.area Ω ∧ S.area Ω ≤ B ∧
      Tendsto (Prod.snd ∘ w) (𝓝[≠] (0 : ℂ)) (𝓝 (S.val (0 : ℂ))) ∧
      Tendsto (Prod.snd ∘ w) (cocompact ℂ) (𝓝 (S.val OnePoint.infty)) ∧
      (∀ z, S.val z ∈ (univ : Set X)) ∧
      TendstoLocallyUniformlyOn
        (fun n ↦ e ∘ (fixedPhysicalGraph (v (κ n)) ∘ L) ∘ aff (c (κ n)) (d (κ n)))
        (e ∘ w) atTop P ∧
      (∀ q k, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDeriv ℝ k
          (extChartAt IG q ∘ (fixedPhysicalGraph (v (κ n)) ∘ L) ∘ aff (c (κ n)) (d (κ n))))
        (iteratedFDeriv ℝ k (extChartAt IG q ∘ w)) atTop (P ∩ w ⁻¹' (extChartAt IG q).source)) ∧
      TendstoLocallyUniformlyOn (fun n z ↦ (d (κ n))^2 * g (κ n) (aff (c (κ n)) (d (κ n)) z))
        (boundaryAreaDensity Ω (Prod.snd ∘ w) univ) atTop P)
    := by
  classical
  let v := selectedBubbleWindowMap u σ s
  let g := selectedShiftedBubbleDensity u σ s
  let q := LInv p
  let O := OpenC ∩ ball q 1
  let V₀ := L '' O
  let A := L '' closedBall q 1
  let V (n : ℕ) := if
    ∀ z ∈ O, LocalContinuationEquation D' (v n) (L z) ∧
      g n z = localContinuationDensity D' (v n) (L z) then V₀ else ∅
  have hO : IsOpen O := (isOpen_Ioo.preimage Complex.continuous_im).inter isOpen_ball
  have hq : q ∈ O := by
    refine ⟨?_,mem_ball_self one_pos⟩
    change (L (LInv p)).2 ∈ Ioo (0 : ℝ) 1
    rw [Complex.equivRealProdCLM.apply_symm_apply]
    exact hp
  have hA : IsCompact A := (isCompact_closedBall _ _).image Complex.equivRealProdCLM.continuous
  have hV (n : ℕ) : IsOpen (V n) := by
    dsimp only [V]
    split
    · exact Complex.equivRealProdCLM.toHomeomorph.isOpenMap _ hO
    · exact isOpen_empty
  have hV₀ (n : ℕ) : V n ⊆ V₀ := by
    dsimp only [V]
    split
    · exact Subset.rfl
    · exact empty_subset _
  have hVA (n : ℕ) : V n ⊆ A :=
    (hV₀ n).trans (image_mono fun _ hz ↦ ball_subset_closedBall hz.2)
  have hVS (n : ℕ) : V n ⊆ closedStrip := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := hV₀ n hz
    exact Ioo_subset_Icc_self hw.1
  have hLocal (n : ℕ) (z : ℂ) (hz : L z ∈ V n) :
      LocalContinuationEquation D' (v n) (L z) ∧
        g n z = localContinuationDensity D' (v n) (L z) := by
    dsimp only [V] at hz
    split at hz
    next h =>
      obtain ⟨w,hw,heq⟩ := hz
      rw [Complex.equivRealProdCLM.injective heq] at hw
      exact h z hw
    next => exact (notMem_empty _ hz).elim
  have hEq (n : ℕ) (z : R2) (hz : z ∈ V n) : LocalContinuationEquation D' (v n) z := by
    simpa only [Complex.equivRealProdCLM.apply_symm_apply] using
      (hLocal n (LInv z) (by rwa [Complex.equivRealProdCLM.apply_symm_apply])).1
  have hE (T : Set ℂ) (hT : IsCompact T) (_ : T ⊆ P) :
      ∀ᶠ n in atTop, MapsTo (L ∘ aff (c n) (d n)) T (V n) := by
    filter_upwards [compact_comparable_affine_eventually_maps (hO.mem_nhds hq) hc hd hd₀ hT,
      hData] with n hn hData'
    have hData'' : ∀ z ∈ O, LocalContinuationEquation D' (v n) (L z) ∧
        g n z = localContinuationDensity D' (v n) (L z) := hData'
    intro z hz
    change L (aff (c n) (d n) z) ∈ V n
    rw [show V n = V₀ from ite_eq_left hData'']
    exact mem_image_of_mem _ (hn hz)
  have hBudget : ∀ᶠ n in atTop, ∫ z, g n z ≤ B := hB.mono fun n hn ↦
    (by simpa only [setIntegral_univ] using
      (selected_shifted_bubble_density_control u σ s n).2.2 univ |>.trans hn)
  let hEmb := compact_bubble_native_embedding (E := E)
  let he := compact_neck_euclidean_smoothEmbedding (E := E)
  exact exists_native_comparable_sphere_or_smaller_charge hΩ D' hEmb.isEmbedding hEmb.contMDiff
    he.isEmbedding he.isImmersion hA (isCompact_univ : IsCompact (univ : Set X))
    hV hVA (fun n ↦ (compact_bubble_window_smooth u σ s n).mono (hVS n))
    (fun _ ↦ mapsTo_univ _ _) hEq hd hRad hc hd₀ hE
    (fun n ↦ (selected_shifted_bubble_density_control u σ s n).1)
    (fun n ↦ (selected_shifted_bubble_density_control u σ s n).2.1)
    (fun n z hz ↦ (hLocal n z hz).2) hBudget hδ hCharge

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_comparable_affine_eventually_maps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_comparable_affine_eventually_maps

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_selected_comparable_sphere_or_smaller_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_selected_comparable_sphere_or_smaller_charge
