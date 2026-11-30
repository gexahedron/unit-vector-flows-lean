module

public import JainFirst.Floer.V4.HamiltonianGaugeTransport
public import JainFirst.Floer.SewingPatchCompactRegions
import all JainFirst.Floer.V4.HamiltonianGaugeTransport
import all JainFirst.Floer.PolygonDataTransport

/-! Uniform actual Hamiltonian jets when both the component body and its relative gauge move. -/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false

variable {A E H M O : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

local notation "G" => ℝ × ℂ
local notation "B" => (A × G) × (ℂ × E)
local notation "Tgt" => ModelWithCorners.prod (𝓘(ℝ,A)) (ModelWithCorners.prod (𝓘(ℝ,ℂ)) I)

private def movingGaugeForm {m : ℕ} {d : A → PolygonDomain m}
    (Q : ∀ a, PolygonData (d a) form) (x₀ : M) (v : ℂ) (w : B) : ℝ :=
  let a := w.1.1
  let g := (w.1.2,w.2.1)
  let z := angularGauge g
  let x := (extChartAt I x₀).symm w.2.2
  (Q a).hamiltonianForm z x (fderiv ℝ angularGauge g (0,v))

set_option maxHeartbeats 1000000 in
omit [FiniteDimensional ℝ A] in
private theorem movingGaugeForm_contDiffOn {m : ℕ} {d : A → PolygonDomain m}
    (Q : ∀ a, PolygonData (d a) form)
    (hQ : ∀ τ, ContMDiffOn Tgt 𝓘(ℝ) ∞
      (fun p : A × ℂ × M ↦ (Q p.1).hamiltonianForm p.2.1 p.2.2 τ)
      {p | p.2.1 ∈ (d p.1).surface})
    (x₀ : M) (v : ℂ) {P : Set A} {ε : ℝ} (hε : ε < 1) (U : Set ℂ)
    (hmap : ∀ a ∈ P, MapsTo angularGauge (closedBall (0 : G) ε ×ˢ (closedDisc ∩ U)) (d a).surface) :
    ContDiffOn ℝ ∞ (movingGaugeForm Q x₀ v)
      ((P ×ˢ closedBall (0 : G) ε) ×ˢ ((closedDisc ∩ U) ×ˢ (extChartAt I x₀).target)) := by
  let V := (P ×ˢ closedBall (0 : G) ε) ×ˢ ((closedDisc ∩ U) ×ˢ (extChartAt I x₀).target)
  let read (w : B) : G × ℂ := (w.1.2,w.2.1)
  let z (w : B) := angularGauge (read w)
  let x (w : B) := (extChartAt I x₀).symm w.2.2
  let a (w : B) := w.1.1
  let F (w : B) : A × ℂ × M := (a w,z w,x w)
  let dG (w : G × ℂ) := fderiv ℝ angularGauge w (0,v)
  have hRead : ContDiff ℝ ∞ read :=
    (contDiff_snd.comp contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)
  have hRead_mem : MapsTo read V (closedBall (0 : G) ε ×ˢ closedDisc) := fun _ h ↦ ⟨h.1.2,h.2.1.1⟩
  have hG : ContDiffOn ℝ ∞ angularGauge (closedBall (0 : G) ε ×ˢ closedDisc) :=
    fun _ h ↦ (angularGauge_smooth (angularGauge_param_lt_one hε h.1) h.2).contDiffWithinAt
  have hD : ContDiffOn ℝ ∞ dG (closedBall (0 : G) ε ×ˢ closedDisc) := by
    intro _ h
    exact (((angularGauge_smooth (angularGauge_param_lt_one hε h.1) h.2).fderiv_right
      (m := ∞) (by simp)).clm_apply contDiffAt_const).contDiffWithinAt
  have hz : ContDiffOn ℝ ∞ z V := hG.comp hRead.contDiffOn hRead_mem
  have hD' : ContDiffOn ℝ ∞ (fun w : B ↦ dG (read w)) V := hD.comp hRead.contDiffOn hRead_mem
  have hX : ContMDiffOn 𝓘(ℝ,B) I ∞ x V :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀).comp
      (contDiff_snd.comp contDiff_snd).contMDiff.contMDiffOn (fun _ h ↦ h.2.2)
  have hA : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,A) ∞ a V :=
    (contDiff_fst.comp contDiff_fst).contMDiff.contMDiffOn
  have hF : ContMDiffOn 𝓘(ℝ,B) Tgt ∞ F V := hA.prodMk (hz.contMDiffOn.prodMk hX)
  have hMap : MapsTo F V {p | p.2.1 ∈ (d p.1).surface} := fun _ h ↦ hmap _ h.1.1 ⟨h.1.2,h.2.1⟩
  have hR := ((hQ 1).comp hF hMap).contDiffOn
  have hI := ((hQ Complex.I).comp hF hMap).contDiffOn
  have hre := reCLM.contDiff.comp_contDiffOn hD'
  have him := imCLM.contDiff.comp_contDiffOn hD'
  unfold movingGaugeForm
  simpa only [PolygonData.hamiltonianForm_apply, Function.comp_def,
    Complex.reCLM_apply, Complex.imCLM_apply, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, one_mul, zero_mul, zero_add, add_zero,
    F, a, x, z, read, dG, V] using (hre.mul hR).add (him.mul hI)

set_option maxHeartbeats 2000000 in
/-- Ordinary Hamiltonian jet convergence for an actual stable component
whose canonically pulled-back covectors agree locally with a smooth moving body. -/
theorem componentHamiltonian_tendsto_of_moving_compact_agreement {n m : ℕ} (hm : 1 ≤ m)
    (D : FloerGeometry (form := form) L) (X : Fin (n + 2) → O) (Y : Fin (m + 2) → O)
    (ds : ℕ → PolygonDomain (n + 1)) (d : A → PolygonDomain (m + 1)) (a₀ : A)
    (hd : Continuous (fun a ↦ (d a).angle)) (as : ℕ → A) (ha : Tendsto as atTop (𝓝 a₀))
    (Q : ∀ a, PolygonData (d a) form)
    (hQ : ∀ τ, ContMDiffOn Tgt 𝓘(ℝ) ∞
      (fun p : A × ℂ × M ↦ (Q p.1).hamiltonianForm p.2.1 p.2.2 τ)
      {p | p.2.1 ∈ (d p.1).surface})
    (h₀ : ∀ z ∈ (d a₀).surface, ∀ (x : M) (v : ℂ),
      (Q a₀).hamiltonianForm z x v = (D.polygonData (m + 1) Y (d a₀)).hamiltonianForm z x v)
    (ψ φ : ℕ → DiscAutomorphism) (π : Fin (n + 2) → Fin (m + 2))
    (hψ : ComponentLimit X Y ds (d a₀) ψ π) (hφ : ComponentLimit X Y ds (d a₀) φ π)
    (hcanon : ∀ F : Set ℂ, IsCompact F → F ⊆ (d a₀).surface → ∀ᶠ k in atTop,
      ∀ z ∈ F, ∀ (x : M) (v : ℂ), componentHamiltonian D X (ds k) (ψ k) v z x = (Q (as k)).hamiltonianForm z x v)
    (x₀ : M) (K : Set (ℂ × E)) (hK : IsCompact K)
    (hKS : K ⊆ (d a₀).surface ×ˢ (extChartAt I x₀).target) (r : ℕ) (v : ℂ) :
    TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r
      (fun p : ℂ × E ↦ componentHamiltonian D X (ds k) (φ k) v p.1 ((extChartAt I x₀).symm p.2))
      ((d a₀).surface ×ˢ (extChartAt I x₀).target))
      (iteratedFDerivWithin ℝ r
        (fun p : ℂ × E ↦ componentHamiltonian D Y (d a₀) DiscAutomorphism.refl v p.1 ((extChartAt I x₀).symm p.2))
        ((d a₀).surface ×ˢ (extChartAt I x₀).target)) atTop K := by
  by_cases hKne : K.Nonempty
  · let Z := Prod.fst '' K
    have hZs : Z ⊆ (d a₀).surface := by
      rintro _ ⟨p,hp,rfl⟩
      exact (hKS hp).1
    obtain ⟨U,F,ε,hU,hZU,hF,hFs,hε,hε',hmap⟩ :=
      compact_angularGauge_region (d a₀) Z (hK.image continuous_fst) (hKne.image _) hZs
    obtain ⟨g,hg,hgb,hformula⟩ := angularGauge_params_of_componentLimits hm X Y ds (d a₀) ψ φ π hψ hφ
    obtain ⟨η,hη,hBall⟩ := Metric.mem_nhds_iff.mp
      (PolygonDomain.eventually_compact_subset_movingSurface d hd a₀ hF hFs)
    let P := closedBall a₀ (η / 2)
    let R := P ×ˢ closedBall (0 : G) ε
    let V := (extChartAt I x₀).target
    let S := (d a₀).surface ×ˢ V
    let W := (closedDisc ∩ U) ×ˢ V
    let Fmodel := movingGaugeForm Q x₀ v
    let jet (w : B) := iteratedFDerivWithin ℝ r (fun p ↦ Fmodel (w.1,p)) W w.2
    have hFmove (a : A) (haP : a ∈ P) : F ⊆ (d a).surface :=
      hBall (mem_ball.mpr ((mem_closedBall.mp haP).trans_lt (half_lt_self hη)))
    have hzero : (0 : G) ∈ closedBall 0 ε := mem_closedBall_self hε.le
    have ha₀ : a₀ ∈ P := mem_closedBall_self (half_pos hη).le
    have hUs : closedDisc ∩ U ⊆ (d a₀).surface := by
      intro z hz
      simpa only [angularGauge_zero] using hFs (hmap (show ((0 : G),z) ∈ _ from ⟨hzero,hz⟩))
    have hW : W = S ∩ (Prod.fst ⁻¹' U) := by
      ext p
      exact ⟨fun h ↦ ⟨⟨hUs h.1,h.2⟩,h.1.2⟩,fun h ↦ ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩⟩
    have hKW : K ⊆ W := fun p hp ↦ ⟨⟨(hKS hp).1.1,hZU ⟨p,hp,rfl⟩⟩,(hKS hp).2⟩
    have hDeriv (f : ℂ × E → ℝ) {p : ℂ × E} (hp : p ∈ K) :
        iteratedFDerivWithin ℝ r f W p = iteratedFDerivWithin ℝ r f S p := by
      rw [hW]
      exact iteratedFDerivWithin_inter_open (hU.preimage continuous_fst) (hKW hp).1.2
    have hUniqueW : UniqueDiffOn ℝ W :=
      (DiscAutomorphism.uniqueDiffOn_closedDisc.inter hU).prod (uniqueDiffOn_extChartAt_target x₀)
    have hUniqueR : UniqueDiffOn ℝ R :=
      (uniqueDiffOn_closedBall_of_pos a₀ (half_pos hη)).prod (uniqueDiffOn_closedBall_of_pos 0 hε)
    have hModel : ContDiffOn ℝ ∞ Fmodel (R ×ˢ W) :=
      movingGaugeForm_contDiffOn Q hQ x₀ v hε' U (fun a haP _ hw ↦ hFmove a haP (hmap hw))
    have hJets : ContinuousOn jet (R ×ˢ W) :=
      hModel.continuousOn_iteratedFDerivWithin_prod_right (hUniqueR.prod hUniqueW) r (by simp)
    have hCompact : IsCompact R := (isCompact_closedBall a₀ (η / 2)).prod (isCompact_closedBall (0 : G) ε)
    have hUC := (hCompact.prod hK).uniformContinuousOn_of_continuous (hJets.mono (prod_mono Subset.rfl hKW))
    let b (k : ℕ) : A × G := (as k,g k)
    have hb : Tendsto b atTop (𝓝 (a₀,0)) := ha.prodMk_nhds hg
    have h_in : ∀ᶠ k in atTop, b k ∈ R := by
      filter_upwards [ha.eventually (ball_mem_nhds a₀ (half_pos hη)),hg.eventually (ball_mem_nhds 0 hε)] with k hka hkg
      exact ⟨ball_subset_closedBall hka,ball_subset_closedBall hkg⟩
    have hinput : TendstoUniformlyOn (fun k p ↦ (b k,p)) (fun p ↦ ((a₀,0),p)) atTop K := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro δ hδ
      filter_upwards [Metric.tendsto_nhds.1 hb δ hδ] with k hk p _
      rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,dist_comm]
      exact hk
    have hpair : ∀ᶠ k in atTop, ∀ p ∈ K, (b k,p) ∈ R ×ˢ K :=
      h_in.mono (fun _ hk _ hp ↦ ⟨hk,hp⟩)
    have hpair₀ : ∀ p ∈ K, ((a₀,0),p) ∈ R ×ˢ K := fun _ hp ↦ ⟨⟨ha₀,hzero⟩,hp⟩
    have hUniform := UniformContinuousOn.comp_tendstoUniformlyOn_eventually hpair hpair₀ hUC hinput
    refine (hUniform.congr ?_).congr_right ?_
    · filter_upwards [h_in,hcanon F hF hFs] with k hk hc p hp
      have hEq : EqOn (fun q ↦ Fmodel (b k,q)) (fun q : ℂ × E ↦
          componentHamiltonian D X (ds k) (φ k) v q.1 ((extChartAt I x₀).symm q.2)) W := by
        intro q hq
        let ρ := (φ k).trans (ψ k).symm
        let x := (extChartAt I x₀).symm q.2
        have hdisc := hq.1.1
        have hf : ρ.toFun q.1 = angularGauge (g k,q.1) := hformula k hdisc
        have hρ : ρ.toFun q.1 ∈ F := by
          rw [hf]
          exact hmap ⟨hk.2,hq.1⟩
        have hdρ : fderivWithin ℝ ρ.toFun closedDisc q.1 v = fderiv ℝ angularGauge (g k,q.1) (0,v) := by
          rw [fderivWithin_congr' (hformula k) hdisc, angularGauge_fderivWithin (hgb k) hdisc]
        change (Q (as k)).hamiltonianForm (angularGauge (g k,q.1)) x
          (fderiv ℝ angularGauge (g k,q.1) (0,v)) = _
        rw [← hf,← hdρ,← hc (ρ.toFun q.1) hρ x]
        exact componentHamiltonian_comp_of_closedDisc D X (ds k) (ψ k) (φ k) hdisc x v
      change iteratedFDerivWithin ℝ r (fun q ↦ Fmodel (b k,q)) W p = _
      rw [iteratedFDerivWithin_congr hEq (hKW hp) r,hDeriv _ hp]
    · intro p hp
      have hEq : EqOn (fun q ↦ Fmodel ((a₀,0),q)) (fun q : ℂ × E ↦
          componentHamiltonian D Y (d a₀) DiscAutomorphism.refl v q.1 ((extChartAt I x₀).symm q.2)) W := by
        intro q hq
        have hdiff := angularGauge_fderivWithin (p := (0 : G)) (by simp) hq.1.1 v
        have hRefl : EqOn (fun z ↦ angularGauge ((0 : G),z)) DiscAutomorphism.refl.toFun closedDisc :=
          fun z _ ↦ angularGauge_zero z
        rw [fderivWithin_congr' hRefl hq.1.1] at hdiff
        change (Q a₀).hamiltonianForm (angularGauge (0,q.1)) ((extChartAt I x₀).symm q.2)
          (fderiv ℝ angularGauge (0,q.1) (0,v)) = _
        rw [angularGauge_zero,← hdiff,h₀ q.1 (hUs hq.1),PolygonData.hamiltonianForm_apply]
        rfl
      change iteratedFDerivWithin ℝ r (fun q ↦ Fmodel ((a₀,0),q)) W p = _
      rw [iteratedFDerivWithin_congr hEq (hKW hp) r,hDeriv _ hp]
  · rw [not_nonempty_iff_eq_empty.mp hKne]
    exact tendstoUniformlyOn_empty

end JainFirst.Floer.V4
