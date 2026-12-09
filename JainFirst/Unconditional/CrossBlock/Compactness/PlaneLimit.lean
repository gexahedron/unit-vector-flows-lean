module

public import JainFirst.StripBubble3NativePlane
public import JainFirst.StripBubble3Plane
public import JainFirst.Unconditional.CrossBlock.Compactness.Basic
import all JainFirst.StripBubble4Plane
import all JainFirst.StripCompactnessRescaling
import all JainFirst.StableExtraction3PlaneRescaling
import all Mathlib.Analysis.Complex.Basic
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Confined C¹ plane limits

Package P4 (first half) of the confined compactness plan
(`research/agents/cross_block_bubbles/compactness/PLAN.md`). Copies of

* `exists_C1_plane_limit_of_domain_derivative_bounds` (`JainFirst/StripBubble3Plane.lean`), and
* `exists_C1_native_plane_of_infinite_boundary_distances` (`JainFirst/StripBubble4Plane.lean`)

for a target which need not be compact. The maps take their values in a compact set `K`. The only use of
compactness of the target in the base proofs is the compact set `range e` of Arzelà–Ascoli and the closedness of
`range e` that puts the ambient limit back on the target; here both are taken from the compact set `e '' K`. In
particular the limit takes its values in `K`.
-/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CrossBlock.Confined

open JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private theorem closedBall_uniqueDiff_confined {r : ℝ} (hr : 0 < r) :
    UniqueDiffOn ℝ (closedBall (0 : ℂ) r) :=
  uniqueDiffOn_convex (convex_closedBall _ _) (by
    rw [interior_closedBall _ hr.ne']
    exact nonempty_ball.2 hr)

section PlaneLimit

variable {E H M W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {Iₘ : ModelWithCorners ℝ E H} [Iₘ.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold Iₘ ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Confined C¹ plane limit.** Copy of `exists_C1_plane_limit_of_domain_derivative_bounds` for a target which
need not be compact: the maps take their values in a compact set `K`. Domain-dependent solutions on exhausting
plane windows with locally eventually bounded embedded first derivatives have an actual C¹ subsequence, and the
limit takes its values in `K`. -/
theorem exists_C1_plane_limit_of_domain_derivative_bounds_confined
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion Iₘ 𝓘(ℝ, W) ∞ e)
    {K : Set M} (hK : IsCompact K)
    {J : ℕ → ℂ → SmoothAlmostComplexStructure Iₘ M}
    {J₀ : SmoothAlmostComplexStructure Iₘ M}
    (hA : ∀ n p, ContDiffOn ℝ ∞ (fun q : ℂ × E ↦ (J n q.1).inChart p q.2)
      (univ ×ˢ (extChartAt Iₘ p).target))
    (hconv : ∀ p k, ∀ q ∈ univ ×ˢ (extChartAt Iₘ p).target,
      TendstoContDiffAt ℝ k (fun n (a : ℂ × E) ↦ (J n a.1).inChart p a.2)
        (fun a : ℂ × E ↦ J₀.inChart p a.2) atTop q)
    {u : ℕ → ℂ → M} (huK : ∀ n z, u n z ∈ K)
    (hlocal : ∀ m : ℕ, ∃ C, ∀ᶠ n in atTop,
      ContMDiffOn 𝓘(ℝ, ℂ) Iₘ ∞ (u n) (ball 0 ((m : ℝ) + 2)) ∧
      ∀ z ∈ ball 0 ((m : ℝ) + 2),
        mfderiv 𝓘(ℝ, ℂ) Iₘ (u n) z Complex.I =
          J n z (u n z) (mfderiv 𝓘(ℝ, ℂ) Iₘ (u n) z (1 : ℂ)) ∧
        ‖fderiv ℝ (e ∘ u n) z‖ ≤ C) :
    ∃ (σ : ℕ → ℕ) (v : ℂ → M), StrictMono σ ∧ ContMDiff 𝓘(ℝ, ℂ) Iₘ 1 v ∧
      TendstoLocallyUniformly (fun n ↦ e ∘ u (σ n)) (e ∘ v) atTop ∧
      (∀ z a, Tendsto (fun n ↦
        (⟨u (σ n) z, mfderiv 𝓘(ℝ, ℂ) Iₘ (u (σ n)) z a⟩ : TangentBundle Iₘ M)) atTop
          (𝓝 ⟨v z, mfderiv 𝓘(ℝ, ℂ) Iₘ v z a⟩)) ∧
      (∀ p k, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDeriv ℝ k (extChartAt Iₘ p ∘ u (σ n)))
        (iteratedFDeriv ℝ k (extChartAt Iₘ p ∘ v)) atTop
        (v ⁻¹' (extChartAt Iₘ p).source)) ∧
      ∀ z, v z ∈ K := by
  let S (m : ℕ) := closedBall (0 : ℂ) ((m : ℝ) + 1)
  let U (m : ℕ) := ball (0 : ℂ) ((m : ℝ) + 2)
  have hSU (m : ℕ) : S m ⊆ U m := closedBall_subset_ball (by linarith)
  have huniq (m : ℕ) : UniqueDiffOn ℝ (S m) := closedBall_uniqueDiff_confined (by positivity)
  have heK : IsCompact (e '' K) := hK.image he.continuous
  have hcompact : ∀ m : ℕ, ∃ N : ℕ,
      EquicontinuousOn (fun n ↦ e ∘ u (n + N)) (univ ∩ closedBall 0 m) ∧
      ∀ x ∈ univ ∩ closedBall 0 m, ∃ Q, IsCompact Q ∧
        ∀ n, (e ∘ u (n + N)) x ∈ Q := by
    intro m
    obtain ⟨C, hC⟩ := hlocal m
    obtain ⟨N, hN⟩ := eventually_atTop.1 hC
    have hn (n : ℕ) := hN (n + N) (Nat.le_add_left _ _)
    have hf (n : ℕ) : ContDiffOn ℝ ∞ (e ∘ u (n + N)) (U m) :=
      contMDiffOn_iff_contDiffOn.1
        (he'.contMDiff.comp_contMDiffOn (hn n).1)
    have hd (n : ℕ) (z : ℂ) (hz : z ∈ S m) :=
      ((hf n).contDiffAt (isOpen_ball.mem_nhds (hSU m hz))).differentiableAt (by norm_num)
    have hb (n : ℕ) (z : ℂ) (hz : z ∈ S m) :
        ‖fderivWithin ℝ (e ∘ u (n + N)) (S m) z‖ ≤ C := by
      rw [fderivWithin_eq_fderiv (huniq m z hz) (hd n z hz)]
      exact ((hn n).2 z (hSU m hz)).2
    have hequi := HigherConvergence.equicontinuousOn_of_compact_within_derivative_bounds
      isClosed_closedBall (convex_closedBall _ _)
      (fun n z hz ↦ (hd n z hz).differentiableWithinAt)
      (fun K _ hKS ↦ ⟨C, fun n z hz ↦ hb n z (hKS hz)⟩)
    refine ⟨N, hequi.mono (fun z hz ↦ ?_), fun x _ ↦
      ⟨e '' K, heK, fun n ↦ mem_image_of_mem e (huK (n + N) x)⟩⟩
    exact mem_closedBall_zero_iff.2 ((mem_closedBall_zero_iff.1 hz.2).trans (by linarith))
  obtain ⟨φ, w, hφ, hw, hlim⟩ :=
    StableExtraction.exists_locallyUniformlyOn_subseq_of_exhausting_equicontinuity
      (f := fun n ↦ e ∘ u n) isClosed_univ hcompact
  have hwM : MapsTo w univ (e '' K) := fun z hz ↦
    heK.isClosed.mem_of_tendsto (hlim.tendsto_at hz)
      (Eventually.of_forall fun n ↦ mem_image_of_mem e (huK (φ n) z))
  have : Nonempty M := ⟨u 0 0⟩
  let v := invFun e ∘ w
  have hev : e ∘ v = w := funext fun z ↦ by
    obtain ⟨a, -, ha⟩ := hwM (mem_univ z)
    exact invFun_eq ⟨a, ha⟩
  have hvK (z : ℂ) : v z ∈ K := by
    obtain ⟨a, haK, ha⟩ := hwM (mem_univ z)
    change invFun e (w z) ∈ K
    rw [← ha, leftInverse_invFun he.injective a]
    exact haK
  have hlimv : TendstoLocallyUniformly (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop := by
    rw [hev]
    exact tendstoLocallyUniformlyOn_univ.1 hlim
  have hvc : Continuous v := he.isInducing.continuous_iff.2 (by rw [hev]; exact continuousOn_univ.1 hw)
  have hvval (z : ℂ) : Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) :=
    he.isInducing.tendsto_nhds_iff.2
      ((tendstoLocallyUniformlyOn_univ.2 hlimv).tendsto_at (mem_univ z))
  have hjoint (z : ℂ) : Tendsto (fun q : ℕ × ℂ ↦ e (u (φ q.1) q.2))
      (atTop ×ˢ 𝓝 z) (𝓝 (e (v z))) := by
    have h := HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn
      (mem_univ z) (tendstoLocallyUniformlyOn_univ.2 hlimv)
      ((he.continuous.comp hvc).continuousWithinAt)
    simpa only [nhdsWithin_univ, Function.comp_def] using h
  have hdata (m : ℕ) : ∃ (N : ℕ) (C : ℝ), ∀ n,
      ContMDiffOn 𝓘(ℝ, ℂ) Iₘ ∞ (u (φ (n + N))) (U m) ∧
      ∀ z ∈ U m, mfderiv 𝓘(ℝ, ℂ) Iₘ (u (φ (n + N))) z Complex.I =
        J (φ (n + N)) z (u (φ (n + N)) z)
          (mfderiv 𝓘(ℝ, ℂ) Iₘ (u (φ (n + N))) z (1 : ℂ)) ∧
        ‖fderiv ℝ (e ∘ u (φ (n + N))) z‖ ≤ C := by
    obtain ⟨C, hC⟩ := hlocal m
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hφ.tendsto_atTop.eventually hC)
    exact ⟨N, C, fun n ↦ hN (n + N) (Nat.le_add_left _ _)⟩
  choose N C hN using hdata
  have hs (m : ℕ) : StrictMono (fun n : ℕ ↦ n + N m) :=
    fun _ _ h ↦ Nat.add_lt_add_right h _
  have hO (p : M) : IsOpen (v ⁻¹' (extChartAt Iₘ p).source) :=
    (isOpen_extChartAt_source p).preimage hvc
  have hbounds (p : M) (x : ℂ) (hx : v x ∈ (extChartAt Iₘ p).source) :
      ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ z ∈ closedBall x r,
        ‖iteratedFDeriv ℝ k (extChartAt Iₘ p ∘ u (φ n)) z‖ ≤ B := by
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    have hxU : x ∈ U m := mem_ball_zero_iff.2 (by linarith)
    have hc (k : ℕ) (q : ℂ × E) (hq : q ∈ univ ×ˢ (extChartAt Iₘ p).target) :
        TendstoContDiffAt ℝ k
          (fun n (a : ℂ × E) ↦ (J (φ (n + N m)) a.1).inChart p a.2)
          (fun a : ℂ × E ↦ J₀.inChart p a.2) atTop q :=
      tendstoContDiffAt_iff.2 fun i hi ↦
        ((hconv p k q hq).tendsto_iteratedFDeriv hi).comp
          ((hφ.comp (hs m)).tendsto_atTop.prodMap tendsto_id)
    have hA₀ : ContDiffOn ℝ ∞ (fun a : ℂ × E ↦ J₀.inChart p a.2)
        (univ ×ˢ (extChartAt Iₘ p).target) :=
      (J₀.contDiffOn_inChart p).comp contDiffOn_snd (fun _ hq ↦ hq.2)
    obtain ⟨r, hr, hb⟩ := HigherConvergence.exists_local_domain_jets_of_embedded_gradient
      he he' isOpen_ball hxU (fun n ↦ (hN m n).1)
      (fun n z hz ↦ ((hN m n).2 z hz).1) p (v x) hx
      (fun n ↦ hA (φ (n + N m)) p) hA₀ hc
      (fun K hK hKU ↦ ⟨C m, fun n z hz ↦ ((hN m n).2 z (hKU hz)).2⟩)
      ((hjoint x).comp ((hs m).tendsto_atTop.prodMap tendsto_id))
    refine ⟨r, hr, fun k ↦ ?_⟩
    obtain ⟨B, hB⟩ := hb k
    obtain ⟨L, hL⟩ := eventually_atTop.1 hB
    refine ⟨B, (eventually_ge_atTop (L + N m)).mono fun n hn z hz ↦ ?_⟩
    simpa only [Nat.sub_add_cancel (show N m ≤ n by omega)] using
      hL (n - N m) (by omega) z hz
  have hsm (p : M) (x : ℂ) (hx : v x ∈ (extChartAt Iₘ p).source) :
      ∃ r > 0, ∀ᶠ n in atTop,
        ContDiffOn ℝ ∞ (extChartAt Iₘ p ∘ u (φ n)) (ball x r) := by
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    have hxU : x ∈ U m := mem_ball_zero_iff.2 (by linarith)
    have hvM : Tendsto (fun q : ℕ × ℂ ↦ u (φ q.1) q.2)
        (atTop ×ˢ 𝓝 x) (𝓝 (v x)) := he.isInducing.tendsto_nhds_iff.2 (hjoint x)
    obtain ⟨P, hP, V, hV, hnear⟩ := eventually_prod_iff.1
      (hvM.eventually ((isOpen_extChartAt_source (I := Iₘ) p).mem_nhds hx))
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 (hV.and (isOpen_ball.mem_nhds hxU))
    obtain ⟨B, hB⟩ := hlocal m
    refine ⟨r, hr, ?_⟩
    filter_upwards [hP, hφ.tendsto_atTop.eventually hB] with n hn hnu
    have hχ : ContMDiffOn Iₘ 𝓘(ℝ, E) ∞ (extChartAt Iₘ p)
        (extChartAt Iₘ p).source := by
      simpa only [extChartAt_source] using
        (contMDiffOn_extChartAt (I := Iₘ) (x := p))
    exact contMDiffOn_iff_contDiffOn.1
      (hχ.comp
        (hnu.1.mono (fun z hz ↦ (hrV hz).2))
        (fun z hz ↦ hnear hn (hrV hz).1))
  have hpoint (p : M) (z : ℂ) (hz : v z ∈ (extChartAt Iₘ p).source) :
      Tendsto (fun n ↦ extChartAt Iₘ p (u (φ n) z)) atTop
        (𝓝 (extChartAt Iₘ p (v z))) :=
    ((continuousOn_extChartAt p).continuousAt
      ((isOpen_extChartAt_source p).mem_nhds hz)).tendsto.comp (hvval z)
  have hreg (p : M) : ContDiffOn ℝ 1 (extChartAt Iₘ p ∘ v)
      (v ⁻¹' (extChartAt Iₘ p).source) :=
    HigherConvergence.contDiffOn_one_of_local_jet_bounds (hO p)
      (hpoint p) (hsm p) (hbounds p)
  have hjets (p : M) (k : ℕ) : TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDeriv ℝ k (extChartAt Iₘ p ∘ u (φ n)))
      (iteratedFDeriv ℝ k (extChartAt Iₘ p ∘ v)) atTop
      (v ⁻¹' (extChartAt Iₘ p).source) := by
    have h := HigherConvergence.tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_local_bounds
      (D := univ) isClosed_univ (convex_univ : Convex ℝ (univ : Set ℂ))
      uniqueDiffOn_univ (by simp) (hO p)
      (fun z hz ↦ hpoint p z hz.2)
      (fun x hx ↦ by simpa only [univ_inter, Function.comp_def] using hsm p x hx.2)
      (fun x hx ↦ by
        simpa only [univ_inter, iteratedFDerivWithin_univ, Function.comp_def] using
          hbounds p x hx.2) k
    simpa only [univ_inter, iteratedFDerivWithin_univ, Function.comp_def] using h
  have hv : ContMDiff 𝓘(ℝ, ℂ) Iₘ 1 v := by
    intro x
    let p := v x
    let χ := extChartAt Iₘ p
    have hx : x ∈ v ⁻¹' χ.source := mem_extChartAt_source p
    have hχv : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (χ ∘ v) x :=
      ((hreg p).contDiffAt ((hO p).mem_nhds hx)).contMDiffAt
    have hi := ((contMDiffOn_extChartAt_symm (I := Iₘ) (n := 1) p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds (χ.map_source hx))).comp x hχv
    apply hi.congr_of_eventuallyEq
    filter_upwards [(hO p).mem_nhds hx] with z hz
    exact (χ.left_inv hz).symm
  refine ⟨φ, v, hφ, hv, hlimv, ?_, hjets, hvK⟩
  intro z a
  obtain ⟨m, hm⟩ := exists_nat_gt ‖z‖
  have hzU : z ∈ U m := mem_ball_zero_iff.2 (by linarith)
  obtain ⟨B, hB⟩ := hlocal m
  apply tendsto_tangent_of_chart_derivatives
    ((hφ.tendsto_atTop.eventually hB).mono fun n hn ↦
      (hn.1.contMDiffAt (isOpen_ball.mem_nhds hzU)).mdifferentiableAt (by simp))
    (hv.mdifferentiable (by simp) z) (hvval z)
  exact (HigherConvergence.tendstoLocallyUniformlyOn_fderiv_of_first_jets
    (hjets (v z) 1)).tendsto_at (mem_extChartAt_source (v z))

end PlaneLimit

section NativePlane

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {D : Floer.StripData form} {L₀ L₁ : Set M}
  {input output : Floer.HamiltonianChord D L₀ L₁}

/-- **Confined native C¹ plane.** Copy of `exists_C1_native_plane_of_infinite_boundary_distances` for strips
with values in a compact set `K` of a target which need not be compact. Normalized native rescalings with Hofer
gradient bounds and infinite rescaled distances to both edges have an actual C¹ plane limit, with values in
`K`. -/
theorem exists_C1_native_plane_of_infinite_boundary_distances_confined
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    {K : Set M} (hK : IsCompact K)
    (u : ℕ → Floer.Strip D input output) (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    (huK : ∀ n, range (u n).map ⊆ K)
    {c : ℕ → ℂ} {ε R : ℕ → ℝ} {z₀ : ℂ}
    (hc : Tendsto c atTop (𝓝 z₀))
    (hb : Tendsto (fun n ↦ (c n).im / ε n) atTop atTop)
    (ht : Tendsto (fun n ↦ (1 - (c n).im) / ε n) atTop atTop)
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hR : Tendsto R atTop atTop)
    (hbound : ∀ᶠ n in atTop, ∀ y ∈ complexStrip,
      dist (c n) y ≤ ε n * R n →
        ε n * ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip y‖ ≤ 2) :
    ∃ (σ : ℕ → ℕ) (v : ℂ → M), StrictMono σ ∧ ContMDiff 𝓘(ℝ, ℂ) I 1 v ∧
      TendstoLocallyUniformly (fun n ↦ e ∘ (u (σ n)).complexMap ∘
        StableExtraction.planeRescale (c (σ n)) (ε (σ n))) (e ∘ v) atTop ∧
      (∀ z a, Tendsto (fun n ↦
        (⟨(u (σ n)).complexMap (c (σ n) + ε (σ n) • z),
          mfderiv 𝓘(ℝ, ℂ) I ((u (σ n)).complexMap ∘
            StableExtraction.planeRescale (c (σ n)) (ε (σ n))) z a⟩ : TangentBundle I M))
        atTop (𝓝 ⟨v z, mfderiv 𝓘(ℝ, ℂ) I v z a⟩)) ∧
      (∀ p k, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDeriv ℝ k (extChartAt I p ∘ (u (σ n)).complexMap ∘
          StableExtraction.planeRescale (c (σ n)) (ε (σ n))))
        (iteratedFDeriv ℝ k (extChartAt I p ∘ v)) atTop
        (v ⁻¹' (extChartAt I p).source)) ∧
      ∀ z, v z ∈ K := by
  let g (n : ℕ) := StableExtraction.planeRescale (c n) (ε n)
  let w (n : ℕ) := (u n).complexMap ∘ g n
  let J (n : ℕ) (z : ℂ) := D.complexStructure.freezeSmooth (g n z).im
  let J₀ := D.complexStructure.freezeSmooth z₀.im
  have hA (n : ℕ) (p : M) : ContDiffOn ℝ ∞
      (fun q : ℂ × E ↦ (J n q.1).inChart p q.2)
      (univ ×ˢ (extChartAt I p).target) := by
    have hcomp : ContDiff ℝ ∞ (fun q : ℂ × E ↦ ((g n q.1).im, q.2)) := by
      have hg : ContDiff ℝ ∞ (fun q : ℂ × E ↦ g n q.1) := by
        dsimp only [g, StableExtraction.planeRescale]
        fun_prop
      exact (Complex.imCLM.contDiff.comp hg).prodMk contDiff_snd
    have hm : MapsTo (fun q : ℂ × E ↦ ((g n q.1).im, q.2))
        (univ ×ˢ (extChartAt I p).target) (univ ×ˢ (extChartAt I p).target) :=
      fun q hq ↦ ⟨mem_univ _, hq.2⟩
    have h := (contDiffOn_native_structure_inChart D p).comp hcomp.contDiffOn
      hm
    simpa only [J, ← native_structure_inChart_eq_frozen, Function.comp_def] using h
  have hconv (p : M) (k : ℕ) (q : ℂ × E)
      (hq : q ∈ univ ×ˢ (extChartAt I p).target) :
      TendstoContDiffAt ℝ k (fun n (a : ℂ × E) ↦ (J n a.1).inChart p a.2)
        (fun a : ℂ × E ↦ J₀.inChart p a.2) atTop q := by
    have h := tendstoContDiffAt_native_structure_rescaling D
      (continuous_im.tendsto z₀ |>.comp hc) hε₀ p k q hq.2
    simpa only [J, J₀, g, StableExtraction.planeRescale, add_im, real_smul, mul_im,
      ofReal_re, ofReal_im, zero_mul, add_zero, ← native_structure_inChart_eq_frozen,
      Function.comp_def] using h
  have hlocal : ∀ m : ℕ, ∃ C, ∀ᶠ n in atTop,
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (w n) (ball 0 ((m : ℝ) + 2)) ∧
      ∀ z ∈ ball 0 ((m : ℝ) + 2),
        mfderiv 𝓘(ℝ, ℂ) I (w n) z Complex.I =
          J n z (w n z) (mfderiv 𝓘(ℝ, ℂ) I (w n) z (1 : ℂ)) ∧
        ‖fderiv ℝ (e ∘ w n) z‖ ≤ C := by
    intro m
    refine ⟨2, ?_⟩
    filter_upwards [hbound,
      eventually_mapsTo_open_strip_of_distances hε hb ht ((m : ℝ) + 2),
      hR.eventually_ge_atTop ((m : ℝ) + 2)]
      with n hn hmn hRn
    have hm : MapsTo (g n) (ball 0 ((m : ℝ) + 2)) complexStrip :=
      fun z hz ↦ Ioo_subset_Icc_self (hmn (ball_subset_closedBall hz))
    have hg : ContDiff ℝ ∞ (g n) := by
      change ContDiff ℝ ∞ (fun z : ℂ ↦ c n + ε n • z)
      fun_prop
    refine ⟨(u n).complexMap_smooth.comp hg.contMDiff.contMDiffOn hm, fun z hz ↦ ⟨?_, ?_⟩⟩
    · simpa only [mfderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hz)] using
        (u n).complexMap_comp_equationWithin hH hz (isOpen_ball.uniqueDiffOn z hz) hm
          (StableExtraction.hasDerivAt_planeRescale (c n) (ε n) z).differentiableAt
    · have hd := StableExtraction.norm_fderivWithin_comp_complex
        (isOpen_ball.uniqueDiffOn z hz) hm
        (StableExtraction.hasDerivAt_planeRescale (c n) (ε n) z).differentiableAt
        ((contMDiffOn_iff_contDiffOn.1
          (he'.contMDiff.comp_contMDiffOn (u n).complexMap_smooth)).differentiableOn
            (by simp) _ (hm hz))
      rw [(StableExtraction.hasDerivAt_planeRescale (c n) (ε n) z).deriv,
        norm_real, Real.norm_eq_abs, abs_of_pos (hε n),
        fderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hz)] at hd
      rw [show e ∘ w n = (e ∘ (u n).complexMap) ∘ g n from rfl, hd, mul_comm]
      apply hn _ (hm hz)
      calc
        dist (c n) (g n z) = ε n * ‖z‖ := by
          simp [g, StableExtraction.planeRescale, dist_eq_norm, abs_of_pos (hε n)]
        _ ≤ ε n * R n := mul_le_mul_of_nonneg_left
          ((mem_ball_zero_iff.1 hz).le.trans hRn) (hε n).le
  have hwK (n : ℕ) (z : ℂ) : w n z ∈ K :=
    Strip.complexMap_mem_of_range_subset (huK n) (g n z)
  obtain ⟨σ, v, hσ, hv, hval, hder, hjets, hvK⟩ :=
    exists_C1_plane_limit_of_domain_derivative_bounds_confined he he' hK hA hconv hwK hlocal
  exact ⟨σ, v, hσ, hv, hval, hder, hjets, hvK⟩

end NativePlane

end JainFirst.Unconditional.CrossBlock.Confined
