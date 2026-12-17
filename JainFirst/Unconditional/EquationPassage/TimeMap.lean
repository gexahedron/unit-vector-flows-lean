module

public import JainFirst.Unconditional.EquationPassage.Straightened
public import JainFirst.Unconditional.DiscWindowData.Jets
import all JainFirst.StripCompactnessRescaling

/-!
# Jets through a fixed time map

If maps `u n` converge to `v` on the window `complexStrip \ Z` with every chart jet within the closed
strip, then so do the maps `z ↦ Ψ (Im z, u n z)` for a fixed smooth `Ψ : ℝ × M → M`: near a point,
read `u n` in the chart at the limit value; the transformed maps are a fixed smooth function of the
time and that chart reading, and post-composition with a smooth map preserves smooth compact
convergence (`DiscWindowData/Jets.lean`).
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.EquationPassage

open JainFirst.StripCompactness JainFirst.Unconditional.DiscWindowData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Jets through a time map.** All chart jets within the closed strip pass from `u n → v` to
`Ψ (Im, u n) → Ψ (Im, v)` on the window. -/
theorem jets_comp_timeMap {Ψ : ℝ × M → M} (hΨ : ContMDiff (𝓘(ℝ).prod I) I ∞ Ψ)
    {u : ℕ → ℂ → M} (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (u n) complexStrip)
    (Z : Finset ℂ) {v : ℂ → M} (hv : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ v (complexStrip \ ↑Z))
    (hval : TendstoLocallyUniformlyOn u v atTop (complexStrip \ ↑Z))
    (hjets : ∀ (q : M) (i : ℕ), TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ i (extChartAt I q ∘ u n) complexStrip)
      (iteratedFDerivWithin ℝ i (extChartAt I q ∘ v) complexStrip) atTop
      ((complexStrip \ ↑Z) ∩ v ⁻¹' (extChartAt I q).source))
    (p : M) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ fun z ↦ Ψ (z.im, u n z)) complexStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ fun z ↦ Ψ (z.im, v z)) complexStrip) atTop
      ((complexStrip \ ↑Z) ∩ (fun z ↦ Ψ (z.im, v z)) ⁻¹' (extChartAt I p).source) := by
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx ↦ ?_
  obtain ⟨hxS, hxp⟩ := hx
  set S := complexStrip \ (↑Z : Set ℂ)
  set q := v x
  set φq := extChartAt I q
  set φp := extChartAt I p
  -- the chart transformation and its open domain
  set G : ℝ × E → M := fun r ↦ Ψ (r.1, φq.symm r.2)
  have hGs : ContMDiffOn 𝓘(ℝ, ℝ × E) I ∞ G ((univ : Set ℝ) ×ˢ φq.target) := by
    have hfst : ContMDiff 𝓘(ℝ, ℝ × E) 𝓘(ℝ) ∞ (Prod.fst : ℝ × E → ℝ) := contDiff_fst.contMDiff
    have hsnd : ContMDiffOn 𝓘(ℝ, ℝ × E) I ∞ (fun r : ℝ × E ↦ φq.symm r.2)
        ((univ : Set ℝ) ×ˢ φq.target) :=
      (contMDiffOn_extChartAt_symm q).comp contDiff_snd.contMDiff.contMDiffOn (fun r hr ↦ hr.2)
    exact hΨ.comp_contMDiffOn (hfst.contMDiffOn.prodMk hsnd)
  set T : Set (ℝ × E) := ((univ : Set ℝ) ×ˢ φq.target) ∩ G ⁻¹' φp.source
  have hTo : IsOpen T := hGs.continuousOn.isOpen_inter_preimage
    (isOpen_univ.prod (isOpen_extChartAt_target q)) (isOpen_extChartAt_source p)
  set Hf : ℝ × E → E := φp ∘ G
  have hHf : ContDiffOn ℝ ∞ Hf T := by
    have hφ : ContMDiffOn I 𝓘(ℝ, E) ∞ φp φp.source := by
      simpa only [φp, extChartAt_source] using (contMDiffOn_extChartAt (I := I) (x := p))
    exact contMDiffOn_iff_contDiffOn.1
      (hφ.comp (hGs.mono inter_subset_left) (fun r hr ↦ hr.2))
  have hqsrc : q ∈ φq.source := mem_extChartAt_source q
  have hr₀ : (x.im, φq q) ∈ T := by
    refine ⟨⟨mem_univ _, mem_extChartAt_target q⟩, ?_⟩
    change Ψ (x.im, φq.symm (φq q)) ∈ φp.source
    rw [φq.left_inv hqsrc]
    exact hxp
  obtain ⟨ε, hε, hεT⟩ := Metric.isOpen_iff.1 hTo _ hr₀
  set O := φq.source ∩ φq ⁻¹' ball (φq q) ε
  have hO : IsOpen O := (continuousOn_extChartAt q).isOpen_inter_preimage
    (isOpen_extChartAt_source q) isOpen_ball
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 hO q ⟨hqsrc, mem_ball_self hε⟩
  obtain ⟨ρ₂, hρ₂, hρ₂b⟩ := Metric.continuousWithinAt_iff.1 (hv.continuousOn x hxS) (δ / 2)
    (half_pos hδ)
  obtain ⟨t, ht, hconvt⟩ :=
    Metric.tendstoLocallyUniformlyOn_iff.1 hval (δ / 2) (half_pos hδ) x hxS
  obtain ⟨ρ₃, hρ₃, hρ₃t⟩ := Metric.mem_nhdsWithin_iff.1 ht
  obtain ⟨ρ₄, hρ₄, hρ₄Z⟩ := Metric.isOpen_iff.1 Z.finite_toSet.isClosed.isOpen_compl x hxS.2
  set ρ := min ε (min ρ₂ (min ρ₃ ρ₄))
  have hρ : 0 < ρ := lt_min hε (lt_min hρ₂ (lt_min hρ₃ hρ₄))
  have hρε : ρ ≤ ε := min_le_left _ _
  have hρ₂' : ρ ≤ ρ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ₃' : ρ ≤ ρ₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ₄' : ρ ≤ ρ₄ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set s := complexStrip ∩ ball x ρ
  have hsS : s ⊆ S := fun z hz ↦ ⟨hz.1, hρ₄Z (ball_subset_ball hρ₄' hz.2)⟩
  have hvO : ∀ z ∈ s, v z ∈ O := fun z hz ↦ by
    apply hδO
    have h := hρ₂b (hsS hz) (lt_of_lt_of_le hz.2 hρ₂')
    rw [mem_ball]
    linarith
  have huO : ∀ᶠ n in atTop, ∀ z ∈ s, u n z ∈ O := by
    filter_upwards [hconvt] with n hn z hz
    apply hδO
    have h1 := hρ₂b (hsS hz) (lt_of_lt_of_le hz.2 hρ₂')
    have h2 := hn z (hρ₃t ⟨ball_subset_ball hρ₃' hz.2, hsS hz⟩)
    rw [mem_ball]
    calc dist (u n z) q ≤ dist (u n z) (v z) + dist (v z) q := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add (by rwa [dist_comm]) h1
      _ = δ := add_halves δ
  have hmapsT : ∀ z ∈ s, ∀ m : M, m ∈ O → (z.im, φq m) ∈ T := by
    intro z hz m hm
    apply hεT
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, hm.2⟩
    rw [Real.dist_eq]
    calc |z.im - x.im| = |(z - x).im| := by rw [Complex.sub_im]
      _ ≤ ‖z - x‖ := Complex.abs_im_le_norm _
      _ = dist z x := (dist_eq_norm z x).symm
      _ < ρ := hz.2
      _ ≤ ε := hρε
  -- the compact neighbourhood
  set K := complexStrip ∩ closedBall x (ρ / 2)
  have hK : IsCompact K := (isCompact_closedBall x _).of_isClosed_subset
    (isClosed_complexStrip.inter isClosed_closedBall) inter_subset_right
  have hKs : K ⊆ s := fun z hz ↦ ⟨hz.1, closedBall_subset_ball (half_lt_self hρ) hz.2⟩
  have hsU : UniqueDiffOn ℝ s :=
    JainFirst.Unconditional.Extraction.uniqueDiffOn_complexStrip.inter isOpen_ball
  have hwithin (f : ℂ → E) (j : ℕ) (z : ℂ) (hz : z ∈ s) :
      iteratedFDerivWithin ℝ j f s z = iteratedFDerivWithin ℝ j f complexStrip z :=
    iteratedFDerivWithin_inter_open isOpen_ball hz.2
  have hwithinE (f : ℂ → ℝ × E) (j : ℕ) (z : ℂ) (hz : z ∈ s) :
      iteratedFDerivWithin ℝ j f s z = iteratedFDerivWithin ℝ j f complexStrip z :=
    iteratedFDerivWithin_inter_open isOpen_ball hz.2
  have hφq : ContMDiffOn I 𝓘(ℝ, E) ∞ φq φq.source := by
    simpa only [φq, extChartAt_source] using (contMDiffOn_extChartAt (I := I) (x := q))
  -- the inner maps and their jets
  set h : ℕ → ℂ → E := fun n ↦ φq ∘ u n
  set h₀ : ℂ → E := φq ∘ v
  have hh : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (h n) s := by
    filter_upwards [huO] with n hn
    exact contMDiffOn_iff_contDiffOn.1 (hφq.comp ((hu n).mono inter_subset_left)
      (fun z hz ↦ (hn z hz).1))
  have hh₀ : ContDiffOn ℝ ∞ h₀ s :=
    contMDiffOn_iff_contDiffOn.1 (hφq.comp (hv.mono hsS) (fun z hz ↦ (hvO z hz).1))
  have hKsrc : K ⊆ S ∩ v ⁻¹' φq.source := fun z hz ↦ ⟨hsS (hKs hz), (hvO z (hKs hz)).1⟩
  have ch : ∀ i, TendstoUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ i (h n) s)
      (iteratedFDerivWithin ℝ i h₀ s) atTop K := by
    intro i
    have h1 := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
      ((hjets q i).mono hKsrc)
    exact (h1.congr (Eventually.of_forall fun n z hz ↦ (hwithin _ i z (hKs hz)).symm)).congr_right
      fun z hz ↦ (hwithin _ i z (hKs hz)).symm
  set g : ℕ → ℂ → ℝ := fun _ z ↦ z.im
  have hg : ContDiff ℝ ∞ (fun z : ℂ ↦ z.im) := Complex.imCLM.contDiff
  have cg : ∀ i, TendstoUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ i (g n) s)
      (iteratedFDerivWithin ℝ i (fun z : ℂ ↦ z.im) s) atTop K := fun _ ↦
    tendstoUniformlyOn_const_seq
  set f : ℕ → ℂ → ℝ × E := fun n z ↦ (z.im, h n z)
  set f₀ : ℂ → ℝ × E := fun z ↦ (z.im, h₀ z)
  have cf : ∀ i, TendstoUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ i (f n) s)
      (iteratedFDerivWithin ℝ i f₀ s) atTop K := fun i ↦
    tendstoUniformlyOn_iteratedFDerivWithin_prodMk hKs hsU
      (Eventually.of_forall fun _ ↦ hg.contDiffOn) hg.contDiffOn hh hh₀ cg ch i
  have hf : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) s ∧ MapsTo (f n) s T := by
    filter_upwards [hh, huO] with n hn hnO
    exact ⟨hg.contDiffOn.prodMk hn, fun z hz ↦ hmapsT z hz _ (hnO z hz)⟩
  have hf₀ : ContDiffOn ℝ ∞ f₀ s := hg.contDiffOn.prodMk hh₀
  have hf₀T : MapsTo f₀ s T := fun z hz ↦ hmapsT z hz _ (hvO z hz)
  have hmain := tendstoUniformlyOn_iteratedFDerivWithin_comp_left hK hKs hsU hTo.uniqueDiffOn hHf
    hf hf₀ hf₀T cf k
  -- back to the transformed maps
  have hKnhds : K ∈ 𝓝[S ∩ (fun z ↦ Ψ (z.im, v z)) ⁻¹' φp.source] x :=
    mem_of_superset (inter_mem_nhdsWithin _ (closedBall_mem_nhds x (half_pos hρ)))
      fun z hz ↦ ⟨hz.1.1.1, hz.2⟩
  refine ⟨K, hKnhds, ?_⟩
  have hEqn : ∀ᶠ n in atTop, EqOn (Hf ∘ f n) (φp ∘ fun z ↦ Ψ (z.im, u n z)) s := by
    filter_upwards [huO] with n hn z hz
    change φp (Ψ (z.im, φq.symm (φq (u n z)))) = φp (Ψ (z.im, u n z))
    rw [φq.left_inv (hn z hz).1]
  have hEq₀ : EqOn (Hf ∘ f₀) (φp ∘ fun z ↦ Ψ (z.im, v z)) s := by
    intro z hz
    change φp (Ψ (z.im, φq.symm (φq (v z)))) = φp (Ψ (z.im, v z))
    rw [φq.left_inv (hvO z hz).1]
  refine (hmain.congr (hEqn.mono fun n hn z hz ↦ ?_)).congr_right fun z hz ↦ ?_
  · rw [iteratedFDerivWithin_congr hn (hKs hz), hwithin _ k z (hKs hz)]
  · rw [iteratedFDerivWithin_congr hEq₀ (hKs hz), hwithin _ k z (hKs hz)]

end JainFirst.Unconditional.EquationPassage
