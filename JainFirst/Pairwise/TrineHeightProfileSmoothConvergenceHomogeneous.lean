module

public import JainFirst.HomogeneousStripClosedLimit
public import JainFirst.StripBubbleChartJetBounds
public import JainFirst.HigherJetFixedTransport
import TauCeti.Analysis.Calculus.TangentCone.Basic
import all JainFirst.StripBubble2Higher
import all JainFirst.StripCompactnessRescaling
import all JainFirst.HigherConvergenceLocal

/-!
# All closed-strip jets for the straightened selected profiles

The interior and two closed-edge estimates give bounds on every canonical
jet on one source window. Fixed affine source changes return the edge
estimates to the original closed strip. The higher convergence theorem
then applies to the same sequence, without another subsequence.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem chart_jet_bounds_of_convergence_window
    {S : Set ℂ} (hS : IsClosed S) (hd : UniqueDiffOn ℝ S)
    {x : ℂ} (hx : x ∈ S) {R : ℝ} (hR : 0 < R)
    {p : M} {u : ℕ → ℂ → M} {v : ℂ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ v (S ∩ ball x R))
    (hp : v x ∈ (extChartAt I p).source)
    (hjets : ∀ k : ℕ, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ u n) S)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) S) atTop (S ∩ ball x R)) :
    ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop,
      ∀ z ∈ S ∩ closedBall x r,
        ‖iteratedFDerivWithin ℝ k (extChartAt I p ∘ u n) S z‖ ≤ B := by
  let χ := extChartAt I p
  have hvc : ContinuousWithinAt v S x :=
    (hv.continuousOn x ⟨hx, mem_ball_self hR⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds x hR)))
  have hnear : v ⁻¹' χ.source ∈ 𝓝[S] x :=
    hvc.tendsto.eventually ((isOpen_extChartAt_source p).mem_nhds hp)
  obtain ⟨t, ht, htNear⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  let ρ := min R t
  have hρ : 0 < ρ := lt_min hR ht
  let D := S ∩ ball x ρ
  let K := S ∩ closedBall x (ρ / 2)
  have hKD : K ⊆ D := fun z hz ↦
    ⟨hz.1, closedBall_subset_ball (half_lt_self hρ) hz.2⟩
  have hDR : D ⊆ S ∩ ball x R :=
    inter_subset_inter_right _ (ball_subset_ball (min_le_left _ _))
  have hm : MapsTo v D χ.source := fun z hz ↦
    htNear ⟨ball_subset_ball (min_le_right _ _) hz.2, hz.1⟩
  have hχ : ContMDiffOn I 𝓘(ℝ, E) ∞ χ χ.source := by
    simpa only [χ, extChartAt_source] using (contMDiffOn_extChartAt (I := I) (x := p))
  have hf : ContDiffOn ℝ ∞ (χ ∘ v) D := contMDiffOn_iff_contDiffOn.1
    (hχ.comp (hv.mono hDR) hm)
  have hD : UniqueDiffOn ℝ D := hd.inter isOpen_ball
  have hK : IsCompact K := (isCompact_closedBall x (ρ / 2)).of_isClosed_subset
    (hS.inter isClosed_closedBall) inter_subset_right
  refine ⟨ρ / 2, half_pos hρ, fun k ↦ ?_⟩
  have hc : ContinuousOn (iteratedFDerivWithin ℝ k (χ ∘ v) S) K := by
    apply ((hf.continuousOn_iteratedFDerivWithin (by simp) hD).mono hKD).congr
    intro z hz
    rw [iteratedFDerivWithin_inter_open isOpen_ball (hKD hz).2]
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
  have hU := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
    ((hjets k).mono (hKD.trans hDR))
  refine ⟨B + 1, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hU 1 zero_lt_one] with n hn z hz
  have ht := norm_le_norm_add_norm_sub
    (iteratedFDerivWithin ℝ k (χ ∘ v) S z)
    (iteratedFDerivWithin ℝ k (χ ∘ u n) S z)
  rw [← dist_eq_norm] at ht
  exact ht.trans (add_le_add (hB z hz) (hn z hz).le)

private theorem profile_edge_contDiff (upper : Bool) :
    ContDiff ℝ ∞ (boundaryAffine upper 0 1) := by
  cases upper
  · change ContDiff ℝ ∞ (fun z : ℂ ↦ (0 : ℂ) + (1 : ℂ) * z)
    fun_prop
  · change ContDiff ℝ ∞ (fun z : ℂ ↦ (0 : ℂ) + Complex.I - (1 : ℂ) * z)
    fun_prop

private theorem profile_edge_involutive (upper : Bool) :
    Involutive (boundaryAffine upper 0 1) := by
  intro z
  cases upper <;> simp [boundaryAffine]

private theorem profile_edge_im (upper : Bool) (z : ℂ) :
    (boundaryAffine upper 0 1 z).im = (if upper then 1 - z.im else z.im) := by
  cases upper <;> simp [boundaryAffine]

private theorem profile_edge_maps (upper : Bool) :
    MapsTo (boundaryAffine upper 0 1) complexStrip boundaryHalfPlane := by
  intro z hz
  change 0 ≤ (boundaryAffine upper 0 1 z).im
  rw [profile_edge_im]
  cases upper
  · exact hz.1
  · exact sub_nonneg.2 hz.2

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  {W F H' N : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output input' output' : HamiltonianChord D L₀ L₁}

private theorem homogeneous_edge_original_jet_bounds
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    {hω : form.IsNondegenerate} {j : N → M}
    (hL : hω.IsLagrangianEmbedding I' j)
    (u : ℕ → Strip D input output) (hH : ∀ t y, D.hamiltonian (t, y) = 0)
    (v : Strip D input' output')
    (hval : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap) v.complexMap atTop complexStrip)
    (hgrad : ∀ K, IsCompact K → K ⊆ complexStrip → ∃ C, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip z‖ ≤ C)
    (upper : Bool) (hlabel : (if upper then L₁ else L₀) = range j)
    {z : ℂ} (hz : z ∈ complexStrip) (hzEdge : z.im = if upper then 1 else 0)
    (p : M) (hp : v.complexMap z ∈ (extChartAt I p).source) :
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
  have hxS : g x ∈ complexStrip := by simpa only [x, g, hgi] using hz
  have hv := v.complexMap_smooth.continuousOn
  obtain ⟨r, hr, hvs, hjets⟩ := higher_convergence_homogeneous_closed_edge he he' hL u hH
    ∅ v.complexMap (by simpa only [Finset.coe_empty, sdiff_empty] using hv)
    (by simpa only [Finset.coe_empty, sdiff_empty] using hval)
    (by simpa only [Finset.coe_empty, sdiff_empty] using hgrad)
    upper hlabel x hx₀ (by simpa only [Finset.coe_empty, sdiff_empty] using hxS)
    p (by simpa only [x, g, hgi z] using hp)
  have hxHP : x ∈ boundaryHalfPlane := by change 0 ≤ x.im; rw [hx₀]
  have hbd := chart_jet_bounds_of_convergence_window
    (isClosed_le continuous_const continuous_im) (uniqueDiffOn_setOfPred_le_im 0)
    hxHP hr hvs (by simpa only [Function.comp_def, x, g, hgi z] using hp) hjets
  let Ω : Set ℂ := {w | w.im < 1 / 2}
  have hΩ : IsOpen Ω := isOpen_lt continuous_im continuous_const
  have hxΩ : x ∈ Ω := by change x.im < 1 / 2; rw [hx₀]; norm_num
  have hm : MapsTo g (boundaryHalfPlane ∩ Ω) complexStrip := by
    intro w hw
    change (g w).im ∈ Icc (0 : ℝ) 1
    rw [profile_edge_im]
    have h₀ : 0 ≤ w.im := hw.1
    have h₁ : w.im < 1 / 2 := hw.2
    cases upper <;> constructor <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  have hve : ContinuousOn (v.complexMap ∘ g) (boundaryHalfPlane ∩ Ω) :=
    hv.comp hg.continuous.continuousOn hm
  have hvale : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap ∘ g)
      (v.complexMap ∘ g) atTop (boundaryHalfPlane ∩ Ω) :=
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
        (fun w hw ↦ hm ⟨hw.1, hr₀Ω hw.2⟩)⟩
  obtain ⟨R, hR, hChart⟩ := exists_eventual_local_smooth_chart_window
    (p := p) (by simpa only [Function.comp_def, x, g, hgi z] using hp) hsm hjoint
  have hTransport := HigherConvergence.exists_local_jets_comp_source
    uniqueDiffOn_strip isClosed_complexStrip (uniqueDiffOn_setOfPred_le_im 0)
    isOpen_univ (mem_univ z) hg.contDiffOn rfl (profile_edge_maps upper)
    ⟨R, hR, hChart.mono fun _ hn ↦ hn.2⟩ hbd
  simpa only [Function.comp_def, g, hgi] using hTransport

private theorem homogeneous_interior_original_jet_bounds
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (u : ℕ → Strip D input output) (hH : ∀ t y, D.hamiltonian (t, y) = 0)
    (v : Strip D input' output')
    (hval : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap) v.complexMap atTop complexStrip)
    (hgrad : ∀ K, IsCompact K → K ⊆ complexStrip → ∃ C, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip z‖ ≤ C)
    {z : ℂ} (hz : z.im ∈ Ioo (0 : ℝ) 1)
    (p : M) (hp : v.complexMap z ∈ (extChartAt I p).source) :
    ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ w ∈ complexStrip ∩ closedBall z r,
      ‖iteratedFDerivWithin ℝ k (extChartAt I p ∘ (u n).complexMap) complexStrip w‖ ≤ B := by
  let Ω : Set ℂ := {w | w.im ∈ Ioo (0 : ℝ) 1}
  have hΩ : IsOpen Ω := isOpen_Ioo.preimage continuous_im
  have hΩS : Ω ⊆ complexStrip := fun _ h ↦ Ioo_subset_Icc_self h
  have hb (K : Set ℂ) (hK : IsCompact K) (hKS : K ⊆ Ω) :
      ∃ C, ∀ n, ∀ w ∈ K, ‖fderiv ℝ (e ∘ (u n).complexMap) w‖ ≤ C := by
    obtain ⟨C, hC⟩ := hgrad K hK (hKS.trans hΩS)
    refine ⟨C, fun n w hw ↦ ?_⟩
    simpa only [fderivWithin_of_mem_nhds
      (mem_of_superset (hΩ.mem_nhds (hKS hw)) hΩS)] using hC n w hw
  obtain ⟨hvs, hjets⟩ := higher_convergence_native_interior_timeDependent
    he.isEmbedding he' u hH hΩ (fun _ hw ↦ hw)
    (v.complexMap_smooth.continuousOn.mono hΩS) (hval.mono hΩS) hb
  let O := Ω ∩ v.complexMap ⁻¹' (extChartAt I p).source
  have hO : IsOpen O := (v.complexMap_smooth.continuousOn.mono hΩS).isOpen_inter_preimage
    hΩ (isOpen_extChartAt_source p)
  obtain ⟨R, hR, hRO⟩ := Metric.isOpen_iff.1 hO z ⟨hz, hp⟩
  have hconv : ∀ k : ℕ, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ (u n).complexMap) univ)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v.complexMap) univ) atTop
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
  have hset : complexStrip ∩ Ω = Ω := inter_eq_right.mpr hΩS
  rw [← iteratedFDerivWithin_inter (hΩ.mem_nhds hwΩ), hset,
    iteratedFDerivWithin_of_isOpen k hΩ hwΩ]
  simpa only [iteratedFDerivWithin_univ] using
    hn w ⟨mem_univ _, closedBall_subset_closedBall (min_le_left _ _) hw.2⟩

variable {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]

/-- Compact first-derivative bounds and actual value convergence imply
local bounds for every chart derivative on the original closed strip.
The source window is chosen before the derivative order. -/
theorem trineProfile_homogeneous_original_local_jets
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsNondegenerate) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.IsLagrangianEmbedding I₀ j₀) (hj₁ : hω.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (u : ℕ → Strip D input output) (hH : ∀ t y, D.hamiltonian (t, y) = 0)
    (v : Strip D input' output')
    (hval : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap) v.complexMap atTop complexStrip)
    (hgrad : ∀ K, IsCompact K → K ⊆ complexStrip → ∃ C, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip z‖ ≤ C) :
    ∀ p x, x ∈ complexStrip → v.complexMap x ∈ (extChartAt I p).source →
      ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ z ∈ complexStrip ∩ closedBall x r,
        ‖iteratedFDerivWithin ℝ k (extChartAt I p ∘ (u n).complexMap) complexStrip z‖ ≤ B := by
  intro p x hx hp
  by_cases hx₀ : x.im = 0
  · exact homogeneous_edge_original_jet_bounds he he' hj₀ u hH v hval hgrad
      false hL₀ hx hx₀ p hp
  by_cases hx₁ : x.im = 1
  · exact homogeneous_edge_original_jet_bounds he he' hj₁ u hH v hval hgrad
      true hL₁ hx hx₁ p hp
  exact homogeneous_interior_original_jet_bounds he he' u hH v hval hgrad
    ⟨lt_of_le_of_ne hx.1 (Ne.symm hx₀), lt_of_le_of_ne hx.2 hx₁⟩ p hp

end JainFirst.Pairwise.TrineAmbient
