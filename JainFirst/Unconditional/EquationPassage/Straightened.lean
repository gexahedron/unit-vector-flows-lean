module

public import JainFirst.Unconditional.EquationPassage.Transfer
public import JainFirst.HomogeneousStripClosedLimit
public import JainFirst.HomogeneousStripInteriorJets
public import JainFirst.HigherConvergenceLocal
public import JainFirst.HigherJetFixedTransport
public import JainFirst.StripBubbleChartJetBounds
public import JainFirst.Pairwise.TrineHeightProfileSmoothConvergenceHomogeneous
import all JainFirst.Pairwise.TrineHeightProfileSmoothConvergenceHomogeneous
import all JainFirst.StripCompactnessRescaling
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Every jet of a homogeneous strip sequence on a window with a finite exceptional set

For a sequence of strips of a zero-Hamiltonian datum with compact Lagrangian embedding branes,
locally uniform convergence and compact first-derivative bounds on `complexStrip \ Z` give
locally uniform convergence of every chart derivative within the closed strip on the window (up to
both boundary lines). This is the base elliptic bootstrap (`higher_convergence_native_interior_timeDependent`,
`higher_convergence_homogeneous_closed_edge`) with the local-bound argument of
`TrineHeightProfileSmoothConvergenceHomogeneous.lean`, whose two private jet-bound lemmas are written
there for `Z = ∅` and a limit that is already a strip; here they are restated for a finite `Z` and a
limit map that is only continuous on the window.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.EquationPassage

open JainFirst.Floer JainFirst.StripCompactness JainFirst.Pairwise.TrineAmbient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem complexStrip_subset_closure_interior :
    complexStrip ⊆ closure (interior complexStrip) := by
  let Ω : Set ℂ := {z | z.im ∈ Ioo (0 : ℝ) 1}
  have hΩ : IsOpen Ω := isOpen_Ioo.preimage continuous_im
  have hΩS : Ω ⊆ complexStrip := fun _ hz ↦ Ioo_subset_Icc_self hz
  have hClosure : closure Ω = complexStrip := by
    rw [show Ω = Complex.im ⁻¹' Ioo (0 : ℝ) 1 from rfl,
      Complex.closure_preimage_im, closure_Ioo zero_ne_one]
    rfl
  calc
    complexStrip = closure Ω := hClosure.symm
    _ ⊆ closure (interior complexStrip) := closure_mono (interior_maximal hΩS hΩ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {W F H' N : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- Edge jet bounds (`TrineHeightProfileSmoothConvergenceHomogeneous.lean`,
`homogeneous_edge_original_jet_bounds`) with a finite exceptional set `Z` and a limit map that is
only continuous on `complexStrip \ Z`. -/
theorem homogeneous_edge_jet_bounds_off
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    {hω : form.IsNondegenerate} {j : N → M}
    (hL : hω.IsLagrangianEmbedding I' j)
    (u : ℕ → Strip D input output) (hH : ∀ t y, D.hamiltonian (t, y) = 0)
    (Z : Finset ℂ) (v : ℂ → M) (hv : ContinuousOn v (complexStrip \ ↑Z))
    (hval : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap) v atTop (complexStrip \ ↑Z))
    (hgrad : ∀ K, IsCompact K → K ⊆ complexStrip \ ↑Z → ∃ C, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip z‖ ≤ C)
    (upper : Bool) (hlabel : (if upper then L₁ else L₀) = range j)
    {z : ℂ} (hz : z ∈ complexStrip \ ↑Z) (hzEdge : z.im = if upper then 1 else 0)
    (p : M) (hp : v z ∈ (extChartAt I p).source) :
    ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ w ∈ complexStrip ∩ closedBall z r,
      ‖iteratedFDerivWithin ℝ k (extChartAt I p ∘ (u n).complexMap) complexStrip w‖ ≤ B := by
  let g := boundaryAffine upper 0 1
  let x := g z
  have hgi (w : ℂ) : boundaryAffine upper 0 1 (boundaryAffine upper 0 1 w) = w :=
    profile_edge_involutive upper w
  have hg := profile_edge_contDiff upper
  have hx₀ : x.im = 0 := by
    dsimp [x, g]
    rw [profile_edge_im, hzEdge]
    cases upper <;> simp
  have hxS : g x ∈ complexStrip \ ↑Z := by simpa only [x, g, hgi] using hz
  obtain ⟨r, hr, hvs, hjets⟩ := higher_convergence_homogeneous_closed_edge he he' hL u hH
    Z v hv hval hgrad upper hlabel x hx₀ hxS p (by simpa only [x, g, hgi z] using hp)
  have hxHP : x ∈ boundaryHalfPlane := by change 0 ≤ x.im; rw [hx₀]
  have hbd := chart_jet_bounds_of_convergence_window
    (isClosed_le continuous_const continuous_im) (uniqueDiffOn_setOfPred_le_im 0)
    hxHP hr hvs (by simpa only [Function.comp_def, x, g, hgi z] using hp) hjets
  let Ω : Set ℂ := {w | w.im < 1 / 2} ∩ g ⁻¹' (↑Z : Set ℂ)ᶜ
  have hΩ : IsOpen Ω := (isOpen_lt continuous_im continuous_const).inter
    (Z.finite_toSet.isClosed.isOpen_compl.preimage hg.continuous)
  have hxΩ : x ∈ Ω := ⟨by change x.im < 1 / 2; rw [hx₀]; norm_num, hxS.2⟩
  have hm : MapsTo g (boundaryHalfPlane ∩ Ω) (complexStrip \ ↑Z) := by
    intro w hw
    refine ⟨?_, hw.2.2⟩
    change (g w).im ∈ Icc (0 : ℝ) 1
    rw [profile_edge_im]
    have h₀ : 0 ≤ w.im := hw.1
    have h₁ : w.im < 1 / 2 := hw.2.1
    cases upper <;> constructor <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  have hve : ContinuousOn (v ∘ g) (boundaryHalfPlane ∩ Ω) :=
    hv.comp hg.continuous.continuousOn hm
  have hvale : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap ∘ g)
      (v ∘ g) atTop (boundaryHalfPlane ∩ Ω) :=
    hval.comp g hm hg.continuous.continuousOn
  have hjoint := HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn
    (S := boundaryHalfPlane ∩ Ω)
    ⟨hxHP, hxΩ⟩ hvale (hve x ⟨hxHP, hxΩ⟩)
  rw [nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (hΩ.mem_nhds hxΩ))] at hjoint
  obtain ⟨r₀, hr₀, hr₀Ω⟩ := Metric.isOpen_iff.1 hΩ x hxΩ
  have hsm : ∃ R > 0, ∀ᶠ n in atTop,
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ ((u n).complexMap ∘ g)
        (boundaryHalfPlane ∩ ball x R) :=
    ⟨r₀, hr₀, Eventually.of_forall fun n ↦
      (u n).complexMap_smooth.comp hg.contMDiff.contMDiffOn
        (fun w hw ↦ (hm ⟨hw.1, hr₀Ω hw.2⟩).1)⟩
  obtain ⟨R, hR, hChart⟩ := exists_eventual_local_smooth_chart_window
    (p := p) (by simpa only [Function.comp_def, x, g, hgi z] using hp) hsm hjoint
  have hTransport := HigherConvergence.exists_local_jets_comp_source
    JainFirst.Unconditional.Extraction.uniqueDiffOn_complexStrip isClosed_complexStrip
    (uniqueDiffOn_setOfPred_le_im 0)
    isOpen_univ (mem_univ z) hg.contDiffOn rfl (profile_edge_maps upper)
    ⟨R, hR, hChart.mono fun _ hn ↦ hn.2⟩ hbd
  simpa only [Function.comp_def, g, hgi] using hTransport

/-- Interior jet bounds (`homogeneous_interior_original_jet_bounds`) with a finite exceptional set. -/
theorem homogeneous_interior_jet_bounds_off
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (u : ℕ → Strip D input output) (hH : ∀ t y, D.hamiltonian (t, y) = 0)
    (Z : Finset ℂ) (v : ℂ → M) (hv : ContinuousOn v (complexStrip \ ↑Z))
    (hval : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap) v atTop (complexStrip \ ↑Z))
    (hgrad : ∀ K, IsCompact K → K ⊆ complexStrip \ ↑Z → ∃ C, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip z‖ ≤ C)
    {z : ℂ} (hz : z.im ∈ Ioo (0 : ℝ) 1) (hzZ : z ∉ (↑Z : Set ℂ))
    (p : M) (hp : v z ∈ (extChartAt I p).source) :
    ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ w ∈ complexStrip ∩ closedBall z r,
      ‖iteratedFDerivWithin ℝ k (extChartAt I p ∘ (u n).complexMap) complexStrip w‖ ≤ B := by
  let Ω : Set ℂ := {w | w.im ∈ Ioo (0 : ℝ) 1} \ (↑Z : Set ℂ)
  have hΩ : IsOpen Ω := (isOpen_Ioo.preimage continuous_im).sdiff Z.finite_toSet.isClosed
  have hΩS : Ω ⊆ complexStrip \ ↑Z := fun _ h ↦ ⟨Ioo_subset_Icc_self h.1, h.2⟩
  have hΩS' : Ω ⊆ complexStrip := fun _ h ↦ Ioo_subset_Icc_self h.1
  have hb (K : Set ℂ) (hK : IsCompact K) (hKS : K ⊆ Ω) :
      ∃ C, ∀ n, ∀ w ∈ K, ‖fderiv ℝ (e ∘ (u n).complexMap) w‖ ≤ C := by
    obtain ⟨C, hC⟩ := hgrad K hK (hKS.trans hΩS)
    refine ⟨C, fun n w hw ↦ ?_⟩
    simpa only [fderivWithin_of_mem_nhds
      (mem_of_superset (hΩ.mem_nhds (hKS hw)) hΩS')] using hC n w hw
  obtain ⟨hvs, hjets⟩ := higher_convergence_native_interior_timeDependent
    he.isEmbedding he' u hH hΩ (fun _ hw ↦ hw.1)
    (hv.mono hΩS) (hval.mono hΩS) hb
  let O := Ω ∩ v ⁻¹' (extChartAt I p).source
  have hO : IsOpen O := (hv.mono hΩS).isOpen_inter_preimage
    hΩ (isOpen_extChartAt_source p)
  obtain ⟨R, hR, hRO⟩ := Metric.isOpen_iff.1 hO z ⟨⟨hz, hzZ⟩, hp⟩
  have hconv : ∀ k : ℕ, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ (u n).complexMap) univ)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) univ) atTop
      (univ ∩ ball z R) := by
    intro k
    simpa only [iteratedFDerivWithin_univ] using
      (hjets p k).mono (show univ ∩ ball z R ⊆ O from fun w hw ↦ hRO hw.2)
  obtain ⟨r, hr, hbd⟩ := chart_jet_bounds_of_convergence_window isClosed_univ
    uniqueDiffOn_univ (mem_univ z) hR
    (hvs.mono (fun w hw ↦ (hRO hw.2).1)) hp hconv
  refine ⟨min r (R / 2), lt_min hr (half_pos hR), fun k ↦ ?_⟩
  obtain ⟨B, hB⟩ := hbd k
  refine ⟨B, hB.mono fun n hn w hw ↦ ?_⟩
  have hwR : w ∈ ball z R := closedBall_subset_ball
    ((min_le_right r (R / 2)).trans_lt (half_lt_self hR)) hw.2
  have hwΩ := (hRO hwR).1
  have hΩo : IsOpen {w : ℂ | w.im ∈ Ioo (0 : ℝ) 1} := isOpen_Ioo.preimage continuous_im
  have hset : complexStrip ∩ {w : ℂ | w.im ∈ Ioo (0 : ℝ) 1} = {w : ℂ | w.im ∈ Ioo (0 : ℝ) 1} :=
    inter_eq_right.mpr fun _ h ↦ Ioo_subset_Icc_self h
  rw [← iteratedFDerivWithin_inter (hΩo.mem_nhds hwΩ.1), hset,
    iteratedFDerivWithin_of_isOpen k hΩo hwΩ.1]
  simpa only [iteratedFDerivWithin_univ] using
    hn w ⟨mem_univ _, closedBall_subset_closedBall (min_le_left _ _) hw.2⟩

variable {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]

omit [FiniteDimensional ℝ F] [I'.Boundaryless] [IsManifold I' ∞ N] [CompactSpace N] in
/-- **All jets of a homogeneous sequence on the window.** Locally uniform convergence and compact
first-derivative bounds on `complexStrip \ Z` give locally uniform convergence of every chart
derivative within the closed strip on the part of the window that the limit sends into the chart. -/
theorem homogeneous_jets_off
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsNondegenerate) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.IsLagrangianEmbedding I₀ j₀) (hj₁ : hω.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (u : ℕ → Strip D input output) (hH : ∀ t y, D.hamiltonian (t, y) = 0)
    (Z : Finset ℂ) (v : ℂ → M) (hv : ContinuousOn v (complexStrip \ ↑Z))
    (hval : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap) v atTop (complexStrip \ ↑Z))
    (hgrad : ∀ K, IsCompact K → K ⊆ complexStrip \ ↑Z → ∃ C, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip z‖ ≤ C)
    (p : M) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ (u n).complexMap) complexStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) complexStrip) atTop
      ((complexStrip \ ↑Z) ∩ v ⁻¹' (extChartAt I p).source) := by
  obtain ⟨Ωp, hΩp, hΩpeq⟩ := (_root_.continuousOn_iff'.1 hv) _ (isOpen_extChartAt_source (I := I) p)
  let U : Set ℂ := (↑Z : Set ℂ)ᶜ ∩ Ωp
  have hU : IsOpen U := Z.finite_toSet.isClosed.isOpen_compl.inter hΩp
  have hDU : complexStrip ∩ U = (complexStrip \ ↑Z) ∩ v ⁻¹' (extChartAt I p).source := by
    ext z
    constructor
    · rintro ⟨hz, hzZ, hzΩ⟩
      have h : z ∈ Ωp ∩ (complexStrip \ ↑Z) := ⟨hzΩ, hz, hzZ⟩
      rw [← hΩpeq] at h
      exact ⟨h.2, h.1⟩
    · rintro ⟨hzS, hzs⟩
      have h : z ∈ v ⁻¹' (extChartAt I p).source ∩ (complexStrip \ ↑Z) := ⟨hzs, hzS⟩
      rw [hΩpeq] at h
      exact ⟨hzS.1, hzS.2, h.1⟩
  have hmem : ∀ z ∈ complexStrip ∩ U, z ∈ complexStrip \ ↑Z ∧ v z ∈ (extChartAt I p).source :=
    fun z hz ↦ by rw [hDU] at hz; exact hz
  have hnhds : ∀ z ∈ complexStrip \ ↑Z, 𝓝[complexStrip \ ↑Z] z = 𝓝[complexStrip] z := by
    intro z hz
    rw [sdiff_eq]
    exact nhdsWithin_inter_of_mem'
      (mem_nhdsWithin_of_mem_nhds (Z.finite_toSet.isClosed.isOpen_compl.mem_nhds hz.2))
  have h := HigherConvergence.tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_local_bounds
    (u := fun n ↦ extChartAt I p ∘ (u n).complexMap) (v := extChartAt I p ∘ v)
    isClosed_complexStrip convex_complexStrip'
    JainFirst.Unconditional.Extraction.uniqueDiffOn_complexStrip
    complexStrip_subset_closure_interior hU ?_ ?_ ?_ k
  · rwa [hDU] at h
  · intro z hz
    obtain ⟨hzS, hzs⟩ := hmem z hz
    exact ((continuousAt_extChartAt' hzs).tendsto).comp
      (hval.tendsto_at hzS)
  · intro x hx
    obtain ⟨hxS, hxs⟩ := hmem x hx
    have hjoint := HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn
      hxS hval (hv x hxS)
    rw [hnhds x hxS] at hjoint
    obtain ⟨r, hr, hr'⟩ := exists_eventual_local_smooth_chart_window (p := p) hxs
      ⟨1, one_pos, Eventually.of_forall fun n ↦ (u n).complexMap_smooth.mono inter_subset_left⟩
      hjoint
    exact ⟨r, hr, hr'.mono fun n hn ↦ hn.2⟩
  · intro x hx
    obtain ⟨hxS, hxs⟩ := hmem x hx
    have hxim : x.im ∈ Icc (0 : ℝ) 1 := hxS.1
    by_cases hx₀ : x.im = 0
    · exact homogeneous_edge_jet_bounds_off he he' hj₀ u hH Z v hv hval hgrad false
        (by simpa using hL₀) hxS (by simpa using hx₀) p hxs
    by_cases hx₁ : x.im = 1
    · exact homogeneous_edge_jet_bounds_off he he' hj₁ u hH Z v hv hval hgrad true
        (by simpa using hL₁) hxS (by simpa using hx₁) p hxs
    exact homogeneous_interior_jet_bounds_off he he' u hH Z v hv hval hgrad
      ⟨lt_of_le_of_ne hxim.1 (Ne.symm hx₀), lt_of_le_of_ne hxim.2 hx₁⟩ hxS.2 p hxs

end JainFirst.Unconditional.EquationPassage
