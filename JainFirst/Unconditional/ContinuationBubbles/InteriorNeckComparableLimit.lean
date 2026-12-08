module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckComparableAscoli
public import JainFirst.Unconditional.CrossBlock.Compactness.PlaneLimit
public import JainFirst.Unconditional.ContinuationBubbles.RescalingPlaneLimit

/-! Confined graph compactness on genuine open domains with a compact
neighbourhood exhaustion. In particular this does not assume control at
the collapsed child origin of a rescaled neck. -/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open StripCompactness ContinuationCentralEquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000

variable {E H M W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {Iₘ : ModelWithCorners ℝ E H} [Iₘ.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold Iₘ ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "IC" => 𝓘(ℝ,ℂ)

/-- On a general open source with actual local derivative bounds, the
confined homogeneous graph sequence has one subsequence with all
canonical chart jets and actual tangent convergence everywhere in the
source. The limit solves the same homogeneous equation. -/
theorem exists_smooth_interior_neck_graph_limit_of_local_bounds
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion Iₘ 𝓘(ℝ, W) ∞ e)
    {K : Set M} (hK : IsCompact K) (J₀ : SmoothAlmostComplexStructure Iₘ M)
    {S : Set ℂ} (hS : IsOpen S) {Q V : ℕ → Set ℂ}
    (hQ : ∀ m, IsCompact (Q m)) (hO' : ∀ m, IsOpen (V m))
    (hQV : ∀ m, Q m ⊆ V m) (hVS : ∀ m, V m ⊆ S)
    (hScover : ∀ x ∈ S, ∃ m, x ∈ Q m ∧ Q m ∈ 𝓝 x)
    {u : ℕ → ℂ → M}
    (hlocal : ∀ m : ℕ, ∃ C, ∀ᶠ n in atTop,
      ContMDiffOn IC Iₘ ∞ (u n) (V m) ∧ MapsTo (u n) (V m) K ∧
      ∀ z ∈ V m, mfderiv IC Iₘ (u n) z Complex.I =
        J₀ (u n z) (mfderiv IC Iₘ (u n) z (1 : ℂ)) ∧
        ‖fderiv ℝ (e ∘ u n) z‖ ≤ C) :
    ∃ (σ : ℕ → ℕ) (v : ℂ → M), StrictMono σ ∧ ContMDiffOn IC Iₘ ∞ v S ∧
      (∀ z ∈ S, mfderiv IC Iₘ v z Complex.I = J₀ (v z) (mfderiv IC Iₘ v z (1 : ℂ))) ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (σ n)) (e ∘ v) atTop S ∧
      (∀ z ∈ S, ∀ a, Tendsto (fun n ↦
        (⟨u (σ n) z, mfderiv IC Iₘ (u (σ n)) z a⟩ : TangentBundle Iₘ M)) atTop
          (𝓝 ⟨v z, mfderiv IC Iₘ v z a⟩)) ∧
      (∀ p k, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDeriv ℝ k (extChartAt Iₘ p ∘ u (σ n)))
        (iteratedFDeriv ℝ k (extChartAt Iₘ p ∘ v)) atTop
        (S ∩ v ⁻¹' (extChartAt Iₘ p).source)) ∧
      MapsTo v S K := by
  let heK := hK.image he.continuous
  have hQS (m : ℕ) : Q m ⊆ S := (hQV m).trans (hVS m)
  have hcompact (m : ℕ) : ∃ N : ℕ,
      EquicontinuousOn (fun n ↦ e ∘ u (n + N)) (Q m) ∧
      ∀ x ∈ Q m, ∃ C, IsCompact C ∧ ∀ n, (e ∘ u (n + N)) x ∈ C := by
    obtain ⟨C,hC⟩ := hlocal m
    obtain ⟨N,hN⟩ := eventually_atTop.1 hC
    have hn (n : ℕ) := hN (n + N) (Nat.le_add_left _ _)
    refine ⟨N,?_,fun x hx ↦ ⟨e '' K,heK,fun n ↦ mem_image_of_mem e ((hn n).2.1 (hQV m hx))⟩⟩
    intro x hx
    obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.1 ((hO' m).mem_nhds (hQV m hx))
    let B := closedBall x (r/2)
    have hBV : B ⊆ V m := (closedBall_subset_ball (by linarith)).trans hrV
    have hBN : B ∈ 𝓝 x := closedBall_mem_nhds x (half_pos hr)
    have huniq : UniqueDiffOn ℝ B := uniqueDiffOn_convex (convex_closedBall _ _) (by
      rw [interior_closedBall _ (half_pos hr).ne']
      exact nonempty_ball.2 (half_pos hr))
    have hf (n : ℕ) : ContDiffOn ℝ ∞ (e ∘ u (n + N)) (V m) :=
      contMDiffOn_iff_contDiffOn.1 (he'.contMDiff.comp_contMDiffOn (hn n).1)
    have hd (n : ℕ) (z : ℂ) (hz : z ∈ B) :=
      ((hf n).contDiffAt ((hO' m).mem_nhds (hBV hz))).differentiableAt (by norm_num)
    have hb (n : ℕ) (z : ℂ) (hz : z ∈ B) :
        ‖fderivWithin ℝ (e ∘ u (n + N)) B z‖ ≤ C := by
      rw [fderivWithin_eq_fderiv (huniq z hz) (hd n z hz)]
      exact ((hn n).2.2 z (hBV hz)).2
    have hEqui := HigherConvergence.equicontinuousOn_of_compact_within_derivative_bounds
      (show IsClosed B from isClosed_closedBall) (convex_closedBall _ _)
      (fun n z hz ↦ (hd n z hz).differentiableWithinAt)
      (fun L _ hLB ↦ ⟨C,fun n z hz ↦ hb n z (hLB hz)⟩)
    have hxB : x ∈ B := mem_closedBall_self (half_pos hr).le
    have hh := hEqui x hxB
    have hAt : EquicontinuousAt (fun n ↦ e ∘ u (n+N)) x := by
      rw [EquicontinuousWithinAt,nhdsWithin_eq_nhds.2 hBN] at hh
      exact hh
    exact hAt.equicontinuousWithinAt _
  obtain ⟨φ,w,hφ,hw,hlim⟩ := exists_locallyUniformlyOn_subseq_of_compact_neck_exhaustion (f := fun n ↦ e ∘ u n) hQ hQS
    (fun x hx ↦ by obtain ⟨m,hm,hm'⟩ := hScover x hx; exact ⟨m,hm,nhdsWithin_le_nhds hm'⟩)
    hcompact
  have hwM : MapsTo w S (e '' K) := by
    intro z hz
    obtain ⟨m,hm,_⟩ := hScover z hz
    obtain ⟨_,hC⟩ := hlocal m
    exact heK.isClosed.mem_of_tendsto (hlim.tendsto_at hz)
      ((hφ.tendsto_atTop.eventually hC).mono fun n hn ↦ mem_image_of_mem e (hn.2.1 (hQV m hm)))
  have : Nonempty M := ⟨u 0 0⟩
  let v := invFun e ∘ w
  have hev : EqOn (e ∘ v) w S := fun z hz ↦ by
    obtain ⟨a,_,ha⟩ := hwM hz
    exact invFun_eq ⟨a,ha⟩
  have hvK : MapsTo v S K := by
    intro z hz
    obtain ⟨a,haK,ha⟩ := hwM hz
    change invFun e (w z) ∈ K
    rw [← ha,leftInverse_invFun he.injective a]
    exact haK
  have hlimv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop S :=
    hlim.congr_right hev.symm
  have hvc : ContinuousOn v S := he.isInducing.continuousOn_iff.2 (hw.congr hev)
  have hvval (z : ℂ) (hz : z ∈ S) : Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) :=
    he.isInducing.tendsto_nhds_iff.2 (hlimv.tendsto_at hz)
  have hjoint (z : ℂ) (hz : z ∈ S) : Tendsto (fun q : ℕ × ℂ ↦ e (u (φ q.1) q.2))
      (atTop ×ˢ 𝓝 z) (𝓝 (e (v z))) := by
    have h := HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn
      hz hlimv ((he.continuous.comp_continuousOn hvc) z hz)
    rwa [nhdsWithin_eq_nhds.2 (hS.mem_nhds hz)] at h
  have hA₀ (p : M) : ContDiffOn ℝ ∞ (fun a : ℂ × E ↦ J₀.inChart p a.2)
      (univ ×ˢ (extChartAt Iₘ p).target) :=
    (J₀.contDiffOn_inChart p).comp contDiffOn_snd (fun _ hq ↦ hq.2)
  have hdata (m : ℕ) : ∃ (N : ℕ) (C : ℝ), ∀ n,
      ContMDiffOn 𝓘(ℝ, ℂ) Iₘ ∞ (u (φ (n + N))) (V m) ∧
      ∀ z ∈ V m, mfderiv 𝓘(ℝ, ℂ) Iₘ (u (φ (n + N))) z Complex.I =
        J₀ (u (φ (n + N)) z)
          (mfderiv 𝓘(ℝ, ℂ) Iₘ (u (φ (n + N))) z (1 : ℂ)) ∧
        ‖fderiv ℝ (e ∘ u (φ (n + N))) z‖ ≤ C := by
    obtain ⟨C, hC⟩ := hlocal m
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hφ.tendsto_atTop.eventually hC)
    exact ⟨N, C, fun n ↦ ⟨(hN (n + N) (Nat.le_add_left _ _)).1, (hN (n + N) (Nat.le_add_left _ _)).2.2⟩⟩
  choose N C hN using hdata
  have hs (m : ℕ) : StrictMono (fun n : ℕ ↦ n + N m) :=
    fun _ _ h ↦ Nat.add_lt_add_right h _
  have hO (p : M) : IsOpen (S ∩ v ⁻¹' (extChartAt Iₘ p).source) :=
    hvc.isOpen_inter_preimage hS (isOpen_extChartAt_source p)
  have hbounds (p : M) (x : ℂ) (hx : x ∈ S ∩ v ⁻¹' (extChartAt Iₘ p).source) :
      ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ z ∈ closedBall x r,
        ‖iteratedFDeriv ℝ k (extChartAt Iₘ p ∘ u (φ n)) z‖ ≤ B := by
    obtain ⟨m,hm,_⟩ := hScover x hx.1
    have hxV := hQV m hm
    have hc (k : ℕ) (q : ℂ × E) (hq : q ∈ univ ×ˢ (extChartAt Iₘ p).target) :
        TendstoContDiffAt ℝ k (fun _ : ℕ ↦ fun a : ℂ × E ↦ J₀.inChart p a.2)
          (fun a : ℂ × E ↦ J₀.inChart p a.2) atTop q :=
      (((hA₀ p).contDiffAt ((isOpen_univ.prod (isOpen_extChartAt_target p)).mem_nhds hq)).of_le
        (by simp : (k : ℕ∞ω) ≤ ∞)).tendstoContDiffAt_const
    obtain ⟨r,hr,hb⟩ := HigherConvergence.exists_local_domain_jets_of_embedded_gradient
      he he' (hO' m) hxV (fun n ↦ (hN m n).1)
      (fun n z hz ↦ ((hN m n).2 z hz).1) p (v x) hx.2
      (fun _ ↦ hA₀ p) (hA₀ p) hc
      (fun L _ hLV ↦ ⟨C m,fun n z hz ↦ ((hN m n).2 z (hLV hz)).2⟩)
      ((hjoint x hx.1).comp ((hs m).tendsto_atTop.prodMap tendsto_id))
    refine ⟨r,hr,fun k ↦ ?_⟩
    obtain ⟨B,hB⟩ := hb k
    obtain ⟨L,hL⟩ := eventually_atTop.1 hB
    refine ⟨B,(eventually_ge_atTop (L+N m)).mono fun n hn z hz ↦ ?_⟩
    simpa only [Nat.sub_add_cancel (show N m ≤ n by omega)] using
      hL (n-N m) (by omega) z hz
  have hsm (p : M) (x : ℂ) (hx : x ∈ S ∩ v ⁻¹' (extChartAt Iₘ p).source) :
      ∃ r > 0, ∀ᶠ n in atTop,
        ContDiffOn ℝ ∞ (extChartAt Iₘ p ∘ u (φ n)) (ball x r) := by
    obtain ⟨m,hm,_⟩ := hScover x hx.1
    have hxU := hQV m hm
    have hvM : Tendsto (fun q : ℕ × ℂ ↦ u (φ q.1) q.2)
        (atTop ×ˢ 𝓝 x) (𝓝 (v x)) := he.isInducing.tendsto_nhds_iff.2 (hjoint x hx.1)
    obtain ⟨P, hP, V, hV, hnear⟩ := eventually_prod_iff.1
      (hvM.eventually ((isOpen_extChartAt_source (I := Iₘ) p).mem_nhds hx.2))
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 (hV.and ((hO' m).mem_nhds hxU))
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
  have hpoint (p : M) (z : ℂ) (hz : z ∈ S ∩ v ⁻¹' (extChartAt Iₘ p).source) :
      Tendsto (fun n ↦ extChartAt Iₘ p (u (φ n) z)) atTop
        (𝓝 (extChartAt Iₘ p (v z))) :=
    ((continuousOn_extChartAt p).continuousAt
      ((isOpen_extChartAt_source p).mem_nhds hz.2)).tendsto.comp (hvval z hz.1)
  have hreg (p : M) : ContDiffOn ℝ 1 (extChartAt Iₘ p ∘ v)
      (S ∩ v ⁻¹' (extChartAt Iₘ p).source) :=
    HigherConvergence.contDiffOn_one_of_local_jet_bounds (hO p)
      (hpoint p) (hsm p) (hbounds p)
  have hjets (p : M) (k : ℕ) : TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDeriv ℝ k (extChartAt Iₘ p ∘ u (φ n)))
      (iteratedFDeriv ℝ k (extChartAt Iₘ p ∘ v)) atTop
      (S ∩ v ⁻¹' (extChartAt Iₘ p).source) := by
    have h := HigherConvergence.tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_local_bounds
      (D := univ) isClosed_univ (convex_univ : Convex ℝ (univ : Set ℂ))
      uniqueDiffOn_univ (by simp) (hO p)
      (fun z hz ↦ hpoint p z hz.2)
      (fun x hx ↦ by simpa only [univ_inter, Function.comp_def] using hsm p x hx.2)
      (fun x hx ↦ by
        simpa only [univ_inter, iteratedFDerivWithin_univ, Function.comp_def] using
          hbounds p x hx.2) k
    simpa only [univ_inter, iteratedFDerivWithin_univ, Function.comp_def] using h
  have hv : ContMDiffOn IC Iₘ 1 v S := by
    intro x hxS
    apply ContMDiffAt.contMDiffWithinAt
    let p := v x
    let χ := extChartAt Iₘ p
    have hx : x ∈ S ∩ v ⁻¹' χ.source := ⟨hxS,mem_extChartAt_source p⟩
    have hχv : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (χ ∘ v) x :=
      ((hreg p).contDiffAt ((hO p).mem_nhds hx)).contMDiffAt
    have hi := ((contMDiffOn_extChartAt_symm (I := Iₘ) (n := 1) p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds (χ.map_source hx.2))).comp x hχv
    apply hi.congr_of_eventuallyEq
    filter_upwards [(hO p).mem_nhds hx] with z hz
    exact (χ.left_inv hz.2).symm
  have hTan (z : ℂ) (hz : z ∈ S) (a : ℂ) :
      Tendsto (fun n ↦
        (⟨u (φ n) z, mfderiv IC Iₘ (u (φ n)) z a⟩ : TangentBundle Iₘ M)) atTop
        (𝓝 ⟨v z, mfderiv IC Iₘ v z a⟩) := by
    obtain ⟨m,hm,_⟩ := hScover z hz
    obtain ⟨_,hB⟩ := hlocal m
    apply tendsto_tangent_of_chart_derivatives
      ((hφ.tendsto_atTop.eventually hB).mono fun n hn ↦
        (hn.1.contMDiffAt ((hO' m).mem_nhds (hQV m hm))).mdifferentiableAt (by simp))
      ((hv.contMDiffAt (hS.mem_nhds hz)).mdifferentiableAt (by simp)) (hvval z hz)
    exact (HigherConvergence.tendstoLocallyUniformlyOn_fderiv_of_first_jets
      (hjets (v z) 1)).tendsto_at ⟨hz,mem_extChartAt_source (v z)⟩
  have hvCR (z : ℂ) (hz : z ∈ S) : mfderiv IC Iₘ v z Complex.I =
      J₀ (v z) (mfderiv IC Iₘ v z (1 : ℂ)) := by
    let JJ (p : TangentBundle Iₘ M) : TangentBundle Iₘ M := ⟨p.1,J₀ p.1 p.2⟩
    have hId : ContMDiff Iₘ.tangent Iₘ.tangent ∞ (id : TangentBundle Iₘ M → TangentBundle Iₘ M) :=
      contMDiff_id
    have hJJ : Continuous JJ := (J₀.contMDiff_apply hId).continuous
    obtain ⟨m,hm,_⟩ := hScover z hz
    obtain ⟨_,hC⟩ := hlocal m
    have hEq : ∀ᶠ n in atTop,
        (⟨u (φ n) z,mfderiv IC Iₘ (u (φ n)) z Complex.I⟩ : TangentBundle Iₘ M) =
          JJ ⟨u (φ n) z,mfderiv IC Iₘ (u (φ n)) z (1 : ℂ)⟩ := by
      filter_upwards [hφ.tendsto_atTop.eventually hC] with n hn
      rw [(hn.2.2 z (hQV m hm)).1]
    have h := tendsto_nhds_unique_of_eventuallyEq (hTan z hz Complex.I)
      ((hJJ.tendsto _).comp (hTan z hz (1 : ℂ))) hEq
    exact congrArg (fun p : TangentBundle Iₘ M ↦ (p.2 : E)) h
  exact ⟨φ,v,hφ,Floer.contMDiffOn_of_contMDiffOn_one_of_discEquation J₀ hS hv hvCR,
    hvCR,hlimv,hTan,hjets,hvK⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_smooth_interior_neck_graph_limit_of_local_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_smooth_interior_neck_graph_limit_of_local_bounds
