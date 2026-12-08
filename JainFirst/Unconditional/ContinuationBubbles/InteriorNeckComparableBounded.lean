module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckComparableLimit
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckComparableConcentration
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentEstimate

/-! Bounded-derivative compactness on the actual punctured plane need
not assume a globally tame graph form. This permits literal original
physical graph coordinates throughout the bounded branch. -/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

local notation "IC" => 𝓘(ℝ,ℂ)
local notation "P" => ({0} : Set ℂ)ᶜ

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The C-infinity compact-containment graph branch on the actual
punctured plane. The original graph complex structure is kept fixed,
while no globally tame product form is required for the compactness. -/
theorem exists_smooth_punctured_graph_limit_of_local_derivative_bounds
    (J : SmoothAlmostComplexStructure I M)
    {e : M → W} (he : IsEmbedding e) (hei : IsImmersion I 𝓘(ℝ,W) ∞ e)
    {K : Set M} (hK : IsCompact K)
    {u : ℕ → ℂ → M} {O : ℕ → Set ℂ}
    (hExhaust : ∀ T : Set ℂ, IsCompact T → T ⊆ P → ∀ᶠ n in atTop, T ⊆ O n)
    (hSmooth : ∀ n, ContMDiffOn IC I ∞ (u n) (O n))
    (hConf : ∀ n, MapsTo (u n) (O n) K)
    (hCR : ∀ n z, z ∈ O n →
      mfderiv IC I (u n) z Complex.I = J (u n z) (mfderiv IC I (u n) z (1 : ℂ)))
    (hBound : ∀ T : Set ℂ, IsCompact T → T ⊆ P →
        ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ T, ‖fderiv ℝ (e ∘ u n) z‖ ≤ C) :
    ∃ (σ : ℕ → ℕ) (v : ℂ → M), StrictMono σ ∧ ContMDiffOn IC I ∞ v P ∧
      (∀ z ∈ P, mfderiv IC I v z Complex.I = J (v z) (mfderiv IC I v z (1 : ℂ))) ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (σ n)) (e ∘ v) atTop P ∧
      (∀ z ∈ P, ∀ a, Tendsto (fun n ↦
        (⟨u (σ n) z, mfderiv IC I (u (σ n)) z a⟩ : TangentBundle I M)) atTop
        (𝓝 ⟨v z,mfderiv IC I v z a⟩)) ∧
      (∀ p k, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDeriv ℝ k (extChartAt I p ∘ u (σ n)))
        (iteratedFDeriv ℝ k (extChartAt I p ∘ v)) atTop
        (P ∩ v ⁻¹' (extChartAt I p).source)) ∧ MapsTo v P K := by
  have hP : IsOpen P := isClosed_singleton.isOpen_compl
  let R (m : ℕ) : ℝ := (m : ℝ)+2
  have hR (m : ℕ) : 0 < R m := by dsimp [R]; positivity
  let Q (m : ℕ) := interiorNeckAnnulus 0 (1/R m) (R m)
  let V (m : ℕ) := (fun z : ℂ ↦ ‖z‖) ⁻¹' Ioo (1/(R m + 1)) (R m + 1)
  have hQ (m : ℕ) : IsCompact (Q m) := isCompact_setOf_le_norm_sub_le _ _ _
  have hV (m : ℕ) : IsOpen (V m) := isOpen_Ioo.preimage continuous_norm
  have hQP (m : ℕ) : Q m ⊆ P := by
    intro z hz
    change z ≠ 0
    intro h
    have h0 := hz.1
    simp only [h,sub_self,norm_zero] at h0
    exact (one_div_pos.mpr (hR m)).not_ge h0
  have hQV (m : ℕ) : Q m ⊆ V m := by
    intro z hz
    change 1/R m ≤ ‖z-0‖ ∧ ‖z-0‖ ≤ R m at hz
    rw [sub_zero] at hz
    have h : 1/(R m+1) < 1/R m := one_div_lt_one_div_of_lt (hR m) (lt_add_one _)
    exact ⟨h.trans_le hz.1,hz.2.trans_lt (lt_add_one _)⟩
  have hVQ (m : ℕ) : V m ⊆ Q (m+1) := by
    have h : R (m+1) = R m+1 := by simp [R,Nat.cast_add]; ring
    intro z hz
    change 1/(R m+1) < ‖z‖ ∧ ‖z‖ < R m+1 at hz
    change 1/R (m+1) ≤ ‖z-0‖ ∧ ‖z-0‖ ≤ R (m+1)
    rw [h,sub_zero]
    exact ⟨hz.1.le,hz.2.le⟩
  have hScover (x : ℂ) (hx : x ∈ P) : ∃ m, x ∈ Q m ∧ Q m ∈ 𝓝 x := by
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    obtain ⟨m,hm⟩ := exists_nat_gt (max ‖x‖ (1/‖x‖))
    have hm1 : ‖x‖ < R m := (lt_of_le_of_lt (le_max_left _ _) hm).trans (by dsimp [R]; linarith)
    have hm2 : 1/‖x‖ < R m := (lt_of_le_of_lt (le_max_right _ _) hm).trans (by dsimp [R]; linarith)
    have hL : 1/R m < ‖x‖ := by
      apply (div_lt_iff₀ (hR m)).2
      rw [mul_comm]
      exact (div_lt_iff₀ hx0).1 hm2
    refine ⟨m,⟨by simpa using hL.le,by simpa using hm1.le⟩,?_⟩
    exact Filter.mem_of_superset
      ((isOpen_Ioo.preimage continuous_norm).mem_nhds (show ‖x‖ ∈ Ioo (1/R m) (R m) from ⟨hL,hm1⟩))
      fun z hz ↦ ⟨by simpa using hz.1.le,by simpa using hz.2.le⟩
  apply exists_smooth_interior_neck_graph_limit_of_local_bounds he hei hK J hP hQ hV hQV
    (fun m ↦ (hVQ m).trans (hQP (m+1))) hScover
  intro m
  obtain ⟨C,hC⟩ := hBound (Q (m+1)) (hQ (m+1)) (hQP (m+1))
  refine ⟨C,?_⟩
  filter_upwards [hC,hExhaust (Q (m+1)) (hQ (m+1)) (hQP (m+1))] with n hn hOn
  have hSub := (hVQ m).trans hOn
  exact ⟨(hSmooth n).mono hSub,(hConf n).mono_left hSub,
    fun z hz ↦ ⟨hCR n z (hSub hz), hn z (hVQ m hz)⟩⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_smooth_punctured_graph_limit_of_local_derivative_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_smooth_punctured_graph_limit_of_local_derivative_bounds
