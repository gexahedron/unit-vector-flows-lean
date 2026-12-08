module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckComparableBounded

/-! Bounded-derivative compactness on the actual open source need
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

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The C-infinity compact-containment graph branch on the actual
open source. The original graph complex structure is kept fixed,
while no globally tame product form is required for the compactness. -/
theorem exists_smooth_open_graph_limit_of_local_derivative_bounds
    (J : SmoothAlmostComplexStructure I M) {P : Set ℂ} (hP : IsOpen P)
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
  let _ : LocallyCompactSpace P := hP.isLocallyClosed.locallyCompactSpace
  let E := CompactExhaustion.choice P
  let Q (m : ℕ) := (Subtype.val : P → ℂ) '' E m
  let V (m : ℕ) := (Subtype.val : P → ℂ) '' interior (E (m+1))
  have hQP (m : ℕ) : Q m ⊆ P := by rintro _ ⟨z,_,rfl⟩; exact z.2
  have hQ (m : ℕ) : IsCompact (Q m) := (E.isCompact m).image continuous_subtype_val
  have hV (m : ℕ) : IsOpen (V m) := hP.isOpenMap_subtype_val _ isOpen_interior
  have hQV (m : ℕ) : Q m ⊆ V m := image_mono (E.subset_interior_succ m)
  have hVQ (m : ℕ) : V m ⊆ Q (m+1) := image_mono interior_subset
  have hCover (x : ℂ) (hx : x ∈ P) : ∃ m, x ∈ Q m ∧ Q m ∈ 𝓝 x := by
    obtain ⟨m,hm⟩ := E.exists_mem ⟨x,hx⟩
    have hxV : x ∈ V m := hQV m (mem_image_of_mem Subtype.val hm)
    exact ⟨m+1,hVQ m hxV,mem_of_superset ((hV m).mem_nhds hxV) (hVQ m)⟩
  apply exists_smooth_interior_neck_graph_limit_of_local_bounds he hei hK J hP hQ hV hQV
    (fun m ↦ (hVQ m).trans (hQP (m+1))) hCover
  intro m
  obtain ⟨C,hC⟩ := hBound (Q (m+1)) (hQ (m+1)) (hQP (m+1))
  refine ⟨C,?_⟩
  filter_upwards [hC,hExhaust (Q (m+1)) (hQ (m+1)) (hQP (m+1))] with n hn hOn
  have hSub := (hVQ m).trans hOn
  exact ⟨(hSmooth n).mono hSub,(hConf n).mono_left hSub,
    fun z hz ↦ ⟨hCR n z (hSub hz), hn z (hVQ m hz)⟩⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_smooth_open_graph_limit_of_local_derivative_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_smooth_open_graph_limit_of_local_derivative_bounds
