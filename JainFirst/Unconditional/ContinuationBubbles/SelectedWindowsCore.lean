module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.SelectedOrderedEnergyBudget
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.ConcentrationToPaperDiscs
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.AutonomousWindowMassConvergence
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.SeparatedWindowEnergy
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.NativeLevelDensityBudget

/-! Actual concentrating continuation windows on the existing ordered sequence.
Both closed-strip boundary lines are null for the original mass, whereas the
entire closed strip remains the differentiation domain for all chart jets. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationCentralEquationPassage ContinuationEndWindowPassage
  Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)
local notation "L" => Complex.equivRealProdCLM

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form} {P : StripData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

def selectedBubbleWindowMass (u : ℕ → ContinuationStrip D lower upper input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (n : ℕ) (q : R2) (r : ℝ) : ℝ :=
  ∫ x in ball q r ∩ openStrip, continuationDensity D (u (σ n)).map (x + (a n,0))

def selectedBubbleWindowMap (u : ℕ → ContinuationStrip D lower upper input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (n : ℕ) : R2 → M :=
  stripMap (compactStripShift (a n) (u (σ n)).map)

theorem selectedBubbleWindowMap_eq (u : ℕ → ContinuationStrip D lower upper input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (n : ℕ) (x : R2) :
    selectedBubbleWindowMap u σ a n x =
      stripMap (u (σ n)).map (x + (a n,0)) := by
  simp [selectedBubbleWindowMap, Prod.add_def]

@[simp] theorem selectedBubbleWindowMap_zero
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ) (n : ℕ) :
    selectedBubbleWindowMap u σ (fun _ ↦ 0) n = stripMap (u (σ n)).map := by
  funext x
  simp only [selectedBubbleWindowMap_eq,Prod.mk_zero_zero,add_zero]

private theorem shifted_native_density_integrableOn
    (u : ContinuationStrip D lower upper input output) (a : ℝ) {A : Set R2}
    (hA : A ⊆ closedStrip) :
    IntegrableOn (fun x ↦ continuationDensity D u.map (x + (a,0))) A :=
  ((continuationShift_measurePreserving a).integrableOn_image
    (Homeomorph.addRight (a,0)).measurableEmbedding).1
    ((continuationDensity_integrable_closed u).mono_set
      (shiftedContinuationWindow_subset_closedStrip a hA))

/-- Removing the two null edges neither lowers nor raises the original mass,
even if the centre is on an edge or has been shifted to an autonomous end. -/
theorem selectedBubbleWindowMass_eq_relativeBall
    (u : ℕ → ContinuationStrip D lower upper input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (n : ℕ) (q : R2) (r : ℝ) :
    selectedBubbleWindowMass u σ a n q r =
      ∫ x in relativeBall q r, continuationDensity D (u (σ n)).map (x + (a n,0)) := by
  apply setIntegral_congr_set
  filter_upwards [closedStrip_ae_le_openStrip (S := relativeBall q r) inter_subset_right]
    with x hx
  exact ⟨fun h ↦ ⟨h.1,Ioo_subset_Icc_self h.2⟩, fun h ↦ ⟨h.1,hx h⟩⟩

/-- The local translated coordinates count exactly the original physical
window energy. This is an equality for every index, not merely a limit. -/
theorem selectedBubbleWindowMass_eq_original_window
    (u : ℕ → ContinuationStrip D lower upper input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (n : ℕ) (q : R2) (r : ℝ) :
    selectedBubbleWindowMass u σ a n q r =
      continuationNativeWindowMass u (ball q r ∩ openStrip) (σ n) (a n) := by
  let T : R2 ≃ₜ R2 := Homeomorph.addRight (a n,0)
  change _ = ∫ x in T '' (ball q r ∩ openStrip), continuationDensity D (u (σ n)).map x
  exact ((continuationShift_measurePreserving (a n)).setIntegral_image_emb
    T.measurableEmbedding (continuationDensity D (u (σ n)).map) (ball q r ∩ openStrip)).symm

/-- The fixed-coordinate open window is exactly the ball whose centre is
translated in the original strip, even when the ball touches an edge. -/
theorem shiftedContinuation_openBall (a : ℝ) (q : R2) (r : ℝ) :
    shiftedContinuationWindow a (ball q r ∩ openStrip) =
      ball (q + (a,0)) r ∩ openStrip := by
  have hO (x : R2) : x + (a,0) ∈ openStrip ↔ x ∈ openStrip := by
    simp [openStrip, Prod.add_def]
  have hd (x : R2) : dist (x + (a,0)) (q + (a,0)) = dist x q := by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    abel
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨mem_ball.2 (hd y ▸ mem_ball.1 hy.1), (hO y).2 hy.2⟩
  · intro hx
    let y := x - (a,0)
    have hy : y + (a,0) = x := sub_add_cancel _ _
    refine ⟨y,⟨?_,(hO y).1 (hy.symm ▸ hx.2)⟩,hy⟩
    exact mem_ball.2 ((hd y).symm ▸ mem_ball.1 (hy.symm ▸ hx.1))

theorem selectedBubbleWindowMass_eq_physical_ball
    (u : ℕ → ContinuationStrip D lower upper input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (n : ℕ) (q : R2) (r : ℝ) :
    selectedBubbleWindowMass u σ a n q r =
      ∫ x in ball (q + (a n,0)) r ∩ openStrip, continuationDensity D (u (σ n)).map x := by
  rw [selectedBubbleWindowMass_eq_original_window,continuationNativeWindowMass,
    shiftedContinuation_openBall]

/-- The original sequence and target confinement are kept, no point is
added to the selected finite set, and every chart jet is taken within the
same whole closed strip. The smallness outside that set works for every
positive tolerance, not merely the selected concentration threshold. -/
structure NativeSelectedBubbleWindows
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ) (a : ℕ → ℝ)
    (δ : ℝ) (K : Set M) (Z : Finset R2) (v : R2 → M) : Prop where
  strict : StrictMono σ
  threshold_pos : 0 < δ
  compact : IsCompact K
  confined : ∀ n, MapsTo (selectedBubbleWindowMap u σ a n) closedStrip K
  punctures_in_strip : (Z : Set R2) ⊆ closedStrip
  persistent_mass : ∀ q ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
    δ ≤ selectedBubbleWindowMass u σ a n q r
  no_other_concentration : ∀ q ∈ closedStrip \ (Z : Set R2), ∀ ε > 0,
    ∃ r > 0, ∀ᶠ n in atTop, selectedBubbleWindowMass u σ a n q r < ε
  smooth_off : ContMDiffOn IR I ∞ v (closedStrip \ (Z : Set R2))
  values_off : TendstoLocallyUniformlyOn (selectedBubbleWindowMap u σ a) v atTop
    (closedStrip \ (Z : Set R2))
  jets_off : ∀ p k, TendstoLocallyUniformlyOn
    (fun n ↦ iteratedFDerivWithin ℝ k
      (extChartAt I p ∘ selectedBubbleWindowMap u σ a n) closedStrip)
    (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) closedStrip) atTop
    ((closedStrip \ (Z : Set R2)) ∩ v ⁻¹' (extChartAt I p).source)

/-- A supplied refinement retains the same finite set, limit, actual
confinement and genuine concentration, and cannot introduce a new point. -/
theorem NativeSelectedBubbleWindows.refine
    {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ} {a : ℕ → ℝ}
    {δ : ℝ} {K : Set M} {Z : Finset R2} {v : R2 → M}
    (h : NativeSelectedBubbleWindows u σ a δ K Z v) {τ : ℕ → ℕ} (hτ : StrictMono τ) :
    NativeSelectedBubbleWindows u (σ ∘ τ) (a ∘ τ) δ K Z v := by
  refine ⟨h.strict.comp hτ,h.threshold_pos,h.compact,fun n ↦ h.confined (τ n),
    h.punctures_in_strip,fun q hq r hr ↦ hτ.tendsto_atTop.eventually (h.persistent_mass q hq r hr),
    ?_,h.smooth_off,level_window_convergence_subsequence h.values_off hτ,
    fun p k ↦ level_window_convergence_subsequence (h.jets_off p k) hτ⟩
  intro q hq ε hε
  obtain ⟨r,hr,hm⟩ := h.no_other_concentration q hq ε hε
  exact ⟨r,hr,hτ.tendsto_atTop.eventually hm⟩

/-- A fixed point belongs to the original concentration set iff it carries
the selected physical lower bound on every fixed small open-strip window. -/
theorem NativeSelectedBubbleWindows.mem_iff_persistent
    {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ} {a : ℕ → ℝ}
    {δ : ℝ} {K : Set M} {Z : Finset R2} {v : R2 → M}
    (h : NativeSelectedBubbleWindows u σ a δ K Z v) {q : R2} (hq : q ∈ closedStrip) :
    q ∈ Z ↔ ∀ r > 0, ∀ᶠ n in atTop, δ ≤ selectedBubbleWindowMass u σ a n q r := by
  refine ⟨h.persistent_mass q, fun hMass ↦ ?_⟩
  by_contra hn
  obtain ⟨r,hr,hm⟩ := h.no_other_concentration q ⟨hq,hn⟩ δ h.threshold_pos
  obtain ⟨n,hle,hlt⟩ := ((hMass r hr).and hm).exists
  exact (not_lt_of_ge hle) hlt

private theorem selectedBubbleWindow_confined
    {u : ℕ → ContinuationStrip D lower upper input output} {K : Set M}
    (hK : ∀ n, MapsTo (stripMap (u n).map) closedStrip K) (σ : ℕ → ℕ) (a : ℕ → ℝ) :
    ∀ n, MapsTo (selectedBubbleWindowMap u σ a n) closedStrip K := by
  intro n q hq
  rw [selectedBubbleWindowMap_eq]
  exact hK (σ n) (by simpa [Floer.closedStrip, Prod.add_def] using hq)

/-- Both true labels of the approximants are read in the exact signed
endpoint window. This does not assert that a prelimit strip is globally
autonomous, or that its moving boundary becomes fixed elsewhere. -/
theorem ordered_escaping_bubble_window_traces
    {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ} {a : ℕ → ℝ}
    {positive : Bool} {δ B χ R : ℝ} {Q : Set R2} {Z : Finset R2}
    {v : ℂ → M} {L₀ L₁ K : Set M}
    (h : NativeEscapingProfile P L₀ L₁ K u σ a positive δ B χ Z v Q R)
    {A : Set R2} (hA : IsCompact A) (hAS : A ⊆ closedStrip) :
    ∀ᶠ n in atTop, ∀ x ∈ A,
      (x.2 = 0 → selectedBubbleWindowMap u σ a n x ∈ L₀) ∧
      (x.2 = 1 → selectedBubbleWindowMap u σ a n x ∈ L₁) := by
  filter_upwards [h.exact_windows A hA hAS] with n hn x hx
  exact ⟨fun ht ↦ shifted_at_lower (u (σ n))
      (A := exactEndpointLocus D P lower upper L₀ L₁) (fun _ h' ↦ h'.2.2.1) (a n) ht (hn x hx),
    fun ht ↦ shifted_at_upper (u (σ n))
      (A := exactEndpointLocus D P lower upper L₀ L₁) (fun _ h' ↦ h'.2.2.2) (a n) ht (hn x hx)⟩

section Density

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- First within-chart jets imply a local uniform bound for the actual energy
density off the punctures, including at windows touching a true source edge.
On signed windows the replacement data agree exactly in each fixed window. -/
private theorem no_new_selected_concentration
    (hf : form.IsNondegenerate)
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ) (a : ℕ → ℝ)
    (D' : ContinuationData form) (Z : Finset R2) (v : R2 → M)
    (hs : ContMDiffOn IR I ∞ v (closedStrip \ (Z : Set R2)))
    (hv : TendstoLocallyUniformlyOn (selectedBubbleWindowMap u σ a) v atTop
      (closedStrip \ (Z : Set R2)))
    (hj : ∀ p k, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k
        (extChartAt I p ∘ selectedBubbleWindowMap u σ a n) closedStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) closedStrip) atTop
      ((closedStrip \ (Z : Set R2)) ∩ v ⁻¹' (extChartAt I p).source))
    (hExact : ∀ A : Set R2, IsCompact A → A ⊆ closedStrip →
      ∀ᶠ n in atTop, ∀ x ∈ A ∩ openStrip,
        continuationLimitDensity D' (selectedBubbleWindowMap u σ a n) x =
          continuationDensity D (u (σ n)).map (x + (a n,0))) :
    ∀ q ∈ closedStrip \ (Z : Set R2), ∀ ε > 0,
      ∃ r > 0, ∀ᶠ n in atTop, selectedBubbleWindowMass u σ a n q r < ε := by
  intro q hq ε hε
  let V : Set R2 := (Z : Set R2)ᶜ
  have hV : IsOpen V := Z.finite_toSet.isClosed.isOpen_compl
  have hqV : q ∈ V := hq.2
  have hj₁ (p : M) := real_fderivWithin_of_first_jets
    (D := closedStrip) (U := (closedStrip \ (Z : Set R2)) ∩ v ⁻¹' (extChartAt I p).source)
    (fun _ hz ↦ uniqueDiffOn_closedStrip _ hz.1.1) (hj p 1)
  obtain ⟨B,hB,_⟩ := window_density_joint (D := D') hf hV
    (fun n ↦ ((u (σ n)).compactStripShift_smooth (a n)).of_le (by simp))
    (hs.of_le (by simp)) hv hj₁ hq
  obtain ⟨N,hN,T,hT,ht⟩ := eventually_prod_iff.1
    (hB.eventually (ball_mem_nhds B zero_lt_one))
  obtain ⟨r,hr,hrT⟩ := Metric.mem_nhdsWithin_iff.1 hT
  obtain ⟨r',hr',hrV⟩ := Metric.mem_nhds_iff.1 (hV.mem_nhds hqV)
  let C := 1 + |B|
  have hC : 0 < C := by dsimp [C]; positivity
  let ρ := min (min 1 r) (min r' (ε / (8 * C)))
  have hρ : 0 < ρ := lt_min (lt_min one_pos hr) (lt_min hr' (by positivity))
  have hρ₁ : ρ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hρr : ρ ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have hρr' : ρ ≤ r' := (min_le_right _ _).trans (min_le_left _ _)
  have hρε : ρ ≤ ε / (8 * C) := (min_le_right _ _).trans (min_le_right _ _)
  let A := closedBall q 1 ∩ closedStrip
  let U := ball q ρ ∩ openStrip
  have hA : IsCompact A := (isCompact_closedBall q 1).inter_right
    (isClosed_Icc.preimage continuous_snd)
  have hUS : U ⊆ closedStrip := fun _ h ↦ Ioo_subset_Icc_self h.2
  let c (n : ℕ) (x : R2) := continuationDensity D (u (σ n)).map (x + (a n,0))
  have hM : MeasurableSet U := measurableSet_ball.inter
    (isOpen_Ioo.preimage continuous_snd).measurableSet
  have hμ : (volume : Measure R2).real U ≤ (2 * ρ) * (2 * ρ) := by
    have hbd : (volume : Measure R2).real U ≤ volume.real (ball q ρ) :=
      measureReal_mono inter_subset_left measure_ball_lt_top.ne
    apply hbd.trans_eq
    rcases q with ⟨x,y⟩
    rw [measureReal_def, ← ball_prod_same, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_ball, Real.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hN,hExact A hA inter_subset_right] with n hn hnExact
  have hBound : ∀ x ∈ U, c n x ≤ C := by
    intro x hx
    have hxA : x ∈ A := ⟨ball_subset_closedBall (ball_subset_ball hρ₁ hx.1),hUS hx⟩
    have hxT : T x := hrT
      ⟨ball_subset_ball hρr hx.1,⟨⟨hUS hx,hrV (ball_subset_ball hρr' hx.1)⟩,hx.2⟩⟩
    have hclose := mem_ball.1 (ht hn hxT)
    change dist (continuationLimitDensity D' (selectedBubbleWindowMap u σ a n) x) B < 1 at hclose
    rw [hnExact x ⟨hxA,hx.2⟩, Real.dist_eq] at hclose
    have hh := (abs_lt.1 hclose).2
    have hB' := le_abs_self B
    dsimp [C,c]
    linarith
  let _ : IsFiniteMeasure ((volume : Measure R2).restrict U) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (measure_mono (show U ⊆ ball q ρ from inter_subset_left)).trans_lt measure_ball_lt_top⟩
  change (∫ x in U, c n x) < ε
  have hI := shifted_native_density_integrableOn (u (σ n)) (a n) hUS
  calc
    (∫ x in U, c n x) ≤ ∫ _x in U, C := integral_mono_ae hI (integrable_const _)
      (ae_restrict_of_forall_mem hM hBound)
    _ = (volume : Measure R2).real U * C := by rw [setIntegral_const,smul_eq_mul]
    _ ≤ (2 * ρ) * (2 * ρ) * C := mul_le_mul_of_nonneg_right hμ hC.le
    _ ≤ (4 * ρ) * C := by
      apply mul_le_mul_of_nonneg_right _ hC.le
      nlinarith [mul_nonneg hρ.le (sub_nonneg.2 hρ₁)]
    _ ≤ ε / 2 := by
      have hh := (le_div_iff₀ (show 0 < 8 * C by positivity)).1 hρε
      linarith
    _ < ε := by linarith

/-- Exact zero-shift central windows, with the original member, real
puncture coordinates and actual moving lower boundary. -/
theorem ordered_central_bubble_windows
    (hf : form.IsNondegenerate)
    (u : ℕ → ContinuationStrip D lower upper input output) {σ : ℕ → ℕ}
    (hσ : StrictMono σ) {δ B : ℝ} (hδ : 0 < δ)
    {Z : Finset ℂ} {v : R2 → M} {K : Set M} (hK : IsCompact K)
    (hConf : ∀ n, MapsTo (stripMap (u n).map) closedStrip K)
    (h : OrderedCentralLevelOn u σ δ B Z v) :
    NativeSelectedBubbleWindows u σ (fun _ ↦ 0) δ K (physicalPunctures Z) v := by
  obtain ⟨hZ,_,hMass,_,hVals,hs,_,_,_,hj⟩ := h
  have hp : (physicalPunctures Z : Set R2) ⊆ closedStrip := by
    intro q hq
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.1 hq
    exact hZ hz
  have hV : TendstoLocallyUniformlyOn (fun n ↦ selectedBubbleWindowMap u σ (fun _ ↦ 0) n) v atTop
      (closedStrip \ (physicalPunctures Z : Set R2)) := by
    simpa only [Set.sdiff_eq,selectedBubbleWindowMap_zero] using hVals
  have hj' : ∀ p k, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k
        (extChartAt I p ∘ selectedBubbleWindowMap u σ (fun _ ↦ 0) n) closedStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) closedStrip) atTop
      ((closedStrip \ (physicalPunctures Z : Set R2)) ∩ v ⁻¹' (extChartAt I p).source) := by
    simpa only [Set.sdiff_eq,selectedBubbleWindowMap_zero] using hj
  refine ⟨hσ,hδ,hK,selectedBubbleWindow_confined hConf σ _,hp,?_,
    no_new_selected_concentration hf u σ _ D (physicalPunctures Z) v hs hV hj' ?_,hs,hV,hj'⟩
  · intro q hq r hr
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.1 hq
    filter_upwards [hMass z hz r hr] with n hn
    rw [selectedBubbleWindowMass_eq_relativeBall]
    simpa only [Prod.mk_zero_zero,add_zero] using
      hn.trans (continuation_disk_mass_le_ball_mass (u (σ n)) z r)
  · intro A _ _
    apply Eventually.of_forall
    intro n x _
    rw [selectedBubbleWindowMap_zero, show x + (0,0) = x from add_zero x,
      continuationLimitDensity_eq_native,continuationDensity,continuationTimeDerivative]

/-- Exact signed autonomous windows. The approximants are literally the
horizontally shifted original strips, not newly chosen ordinary strips. -/
theorem ordered_escaping_bubble_windows
    (hf : form.IsNondegenerate)
    (u : ℕ → ContinuationStrip D lower upper input output) {σ : ℕ → ℕ} {a : ℕ → ℝ}
    {positive : Bool} {δ B χ R : ℝ} {Q : Set R2} {Z : Finset R2}
    {v : ℂ → M} {L₀ L₁ K K' : Set M} (hδ : 0 < δ) (hK' : IsCompact K')
    (hConf : ∀ n, MapsTo (stripMap (u n).map) closedStrip K')
    (h : NativeEscapingProfile P L₀ L₁ K u σ a positive δ B χ Z v Q R) :
    NativeSelectedBubbleWindows u σ a δ K' Z (v ∘ Complex.equivRealProdCLM.symm) := by
  obtain ⟨hs,hV,hj⟩ := native_escaping_real_readout (u ∘ σ) a h.limit
  refine ⟨h.strict_subsequence,hδ,hK',selectedBubbleWindow_confined hConf σ a,
    h.concentration_in_strip,?_,no_new_selected_concentration hf u σ a
      (ContinuationData.ofStripData P) Z _ hs hV hj ?_,hs,hV,hj⟩
  · intro q hq r hr
    filter_upwards [h.concentration_mass q hq r hr] with n hn
    rwa [selectedBubbleWindowMass_eq_relativeBall]
  · intro A hA hAS
    filter_upwards [h.exact_windows A hA hAS] with n hn x hx
    exact (continuationLimitDensity_ofStripData_eq P _ _).trans
      ((u (σ n)).compactStripShift_density_onEnd
        (exactEndpointLocus_coefficients D P lower upper L₀ L₁) (a n) x hx.2 (hn x hx.1))

end Density

end JainFirst.Unconditional.ContinuationBubbles


/-- info: 'JainFirst.Unconditional.ContinuationBubbles.selectedBubbleWindowMass_eq_relativeBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.selectedBubbleWindowMass_eq_relativeBall

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.selectedBubbleWindowMass_eq_physical_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.selectedBubbleWindowMass_eq_physical_ball

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.refine

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.mem_iff_persistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.mem_iff_persistent

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.ordered_escaping_bubble_window_traces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.ordered_escaping_bubble_window_traces

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.ordered_central_bubble_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.ordered_central_bubble_windows

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.ordered_escaping_bubble_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.ordered_escaping_bubble_windows
