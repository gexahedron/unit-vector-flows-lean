module

public import JainFirst.Floer.V4.HamiltonianGaugeTransport
import all JainFirst.Floer.V4.HamiltonianGaugeTransport
import all JainFirst.Floer.PolygonDataTransport

/-! Exact compact covector models give Hamiltonian jets in the actual observed gauge. -/

public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

variable {A B F : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A joint smooth model gives uniform spatial jets as only its parameter varies. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_of_joint_model
    {P : Set A} {S K : Set B} (hP : IsCompact P) (hK : IsCompact K) (hKS : K ⊆ S)
    (hDP : UniqueDiffOn ℝ P) (hDS : UniqueDiffOn ℝ S) {Q : A × B → F}
    (hQ : ContDiffOn ℝ ∞ Q (P ×ˢ S))
    {a₀ : A} (ha₀ : a₀ ∈ P) {a : ℕ → A} (ha : Tendsto a atTop (𝓝 a₀))
    (h_in : ∀ᶠ k in atTop, a k ∈ P) (r : ℕ) :
    TendstoUniformlyOn
      (fun k ↦ iteratedFDerivWithin ℝ r (fun z ↦ Q (a k,z)) S)
      (iteratedFDerivWithin ℝ r (fun z ↦ Q (a₀,z)) S) atTop K := by
  let jet (q : A × B) := iteratedFDerivWithin ℝ r (fun z ↦ Q (q.1,z)) S q.2
  have hjets : ContinuousOn jet (P ×ˢ S) :=
    hQ.continuousOn_iteratedFDerivWithin_prod_right (hDP.prod hDS) r (by simp)
  have hUC := (hP.prod hK).uniformContinuousOn_of_continuous (hjets.mono (prod_mono Subset.rfl hKS))
  have hinput : TendstoUniformlyOn (fun k z ↦ (a k,z)) (fun z ↦ (a₀,z)) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [Metric.tendsto_nhds.1 ha δ hδ] with k hk z _
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,dist_comm]
    exact hk
  have hPair : ∀ᶠ k in atTop, ∀ z ∈ K, (a k,z) ∈ P ×ˢ K :=
    h_in.mono (fun _ hk _ hz ↦ ⟨hk,hz⟩)
  have hPair₀ : ∀ z ∈ K, (a₀,z) ∈ P ×ˢ K := fun _ hz ↦ ⟨ha₀,hz⟩
  exact UniformContinuousOn.comp_tendstoUniformlyOn_eventually hPair hPair₀ hUC hinput

end JainFirst.Floer

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false

private theorem angularGauge_params_of_mark_limits {n m : ℕ} {O : Type} (hm : 1 ≤ m)
    {X : Fin (n + 2) → O} {Y : Fin (m + 2) → O} {ds : ℕ → PolygonDomain (n + 1)}
    {d : PolygonDomain (m + 1)} (ψ : ℕ → DiscAutomorphism) {φ : ℕ → DiscAutomorphism}
    {π : Fin (n + 2) → Fin (m + 2)} (hφ : ComponentLimit X Y ds d φ π)
    (hψ : ∀ j, Tendsto (fun k ↦ (ψ k).invFun ((ds k).puncture j)) atTop (𝓝 (d.puncture (π j)))) :
    ∃ g : ℕ → (ℝ × ℂ), Tendsto g atTop (𝓝 0) ∧ (∀ k, ‖(g k).2‖ < 1) ∧
      ∀ k, EqOn ((φ k).trans (ψ k).symm).toFun (fun z ↦ angularGauge (g k,z)) closedDisc := by
  let idx (i : Fin 3) : Fin (m + 2) := ⟨i.val, i.isLt.trans_le (by omega)⟩
  have hi : Injective idx := fun _ _ h ↦ Fin.ext (congrArg (fun i : Fin (m + 2) ↦ i.val) h)
  choose j hj using fun i : Fin 3 ↦ hφ.1 (idx i)
  let f (k : ℕ) := (φ k).trans (ψ k).symm
  let x (k : ℕ) (i : Fin 3) := (φ k).invFun ((ds k).puncture (j i))
  let y (k : ℕ) (i : Fin 3) := (ψ k).invFun ((ds k).puncture (j i))
  let marks (i : Fin 3) := d.puncture (idx i)
  have hclosed (k : ℕ) (i : Fin 3) : (ds k).puncture (j i) ∈ closedDisc :=
    sphere_subset_closedBall ((ds k).puncture_mem_discBoundary (j i))
  have hmatch (k : ℕ) (i : Fin 3) : (f k).toFun (x k i) = y k i := by
    change (ψ k).invFun ((φ k).toFun ((φ k).invFun ((ds k).puncture (j i)))) = _
    rw [(φ k).inverse.2 (hclosed k i)]
  have hx (i : Fin 3) : Tendsto (fun k ↦ x k i) atTop (𝓝 (marks i)) := by
    simpa only [x,marks,hj i] using hφ.2.2.1 (j i)
  have hy (i : Fin 3) : Tendsto (fun k ↦ y k i) atTop (𝓝 (marks i)) := by
    simpa only [y,marks,hj i] using hψ (j i)
  exact angularGauge_params_of_matches f x y marks ((polygonDomain_puncture_injective d).comp hi)
    hx hy (fun k i ↦ (φ k).mapsTo_closed_inv (hclosed k i)) hmatch

variable {A E H M O : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

local notation "G" => ℝ × ℂ
local notation "B" => (A × G) × (ℂ × E)
local notation "Tgt" => ModelWithCorners.prod (𝓘(ℝ,A)) (ModelWithCorners.prod (𝓘(ℝ,ℂ)) I)

private def parameterizedGaugeForm (Q : A → ℂ → M → ℂ →L[ℝ] ℝ)
    (x₀ : M) (v : ℂ) (w : B) : ℝ :=
  Q w.1.1 (angularGauge (w.1.2,w.2.1)) ((extChartAt I x₀).symm w.2.2)
    (fderiv ℝ angularGauge (w.1.2,w.2.1) (0,v))

set_option maxHeartbeats 1000000 in
omit [FiniteDimensional ℝ A] in
private theorem parameterizedGaugeForm_contDiffOn (Q : A → ℂ → M → ℂ →L[ℝ] ℝ)
    {P : Set A} {F : Set ℂ} (hQ : ∀ τ, ContMDiffOn Tgt 𝓘(ℝ) ∞
      (fun p : A × ℂ × M ↦ Q p.1 p.2.1 p.2.2 τ) (P ×ˢ (F ×ˢ univ)))
    (x₀ : M) (v : ℂ) {ε : ℝ} (hε : ε < 1) (U : Set ℂ)
    (hmap : MapsTo angularGauge (closedBall (0 : G) ε ×ˢ (closedDisc ∩ U)) F) :
    ContDiffOn ℝ ∞ (parameterizedGaugeForm (I := I) Q x₀ v)
      ((P ×ˢ closedBall (0 : G) ε) ×ˢ ((closedDisc ∩ U) ×ˢ (extChartAt I x₀).target)) := by
  let V := (P ×ˢ closedBall (0 : G) ε) ×ˢ ((closedDisc ∩ U) ×ˢ (extChartAt I x₀).target)
  let read (w : B) : G × ℂ := (w.1.2,w.2.1)
  let z (w : B) := angularGauge (read w)
  let x (w : B) := (extChartAt I x₀).symm w.2.2
  let a (w : B) := w.1.1
  let eval (w : B) : A × ℂ × M := (a w,z w,x w)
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
  have hEval : ContMDiffOn 𝓘(ℝ,B) Tgt ∞ eval V := hA.prodMk (hz.contMDiffOn.prodMk hX)
  have hMap : MapsTo eval V (P ×ˢ (F ×ˢ univ)) :=
    fun _ h ↦ ⟨h.1.1,hmap ⟨h.1.2,h.2.1⟩,mem_univ _⟩
  have hR := ((hQ 1).comp hEval hMap).contDiffOn
  have hI := ((hQ Complex.I).comp hEval hMap).contDiffOn
  have hre := reCLM.contDiff.comp_contDiffOn hD'
  have him := imCLM.contDiff.comp_contDiffOn hD'
  apply ((hre.mul hR).add (him.mul hI)).congr
  intro w _
  let η := dG (read w)
  let K := Q (a w) (z w) (x w)
  change K η = η.re * K 1 + η.im * K Complex.I
  have hη : η.re • (1 : ℂ) + η.im • Complex.I = η := by
    simpa only [Complex.real_smul,mul_one] using Complex.re_add_im η
  nth_rw 1 [← hη]
  simp only [map_add,map_smul,smul_eq_mul]

set_option maxHeartbeats 2500000 in
/-- Exact canonical readback into a smooth compact covector model implies
the literal V4 spatial jets in any gauge realizing the same cluster map. -/
theorem componentHamiltonian_tendsto_of_parameterized_compact_agreement {n m : ℕ} (hm : 1 ≤ m)
    (D : FloerGeometry (form := form) L) (X : Fin (n + 2) → O) (Y : Fin (m + 2) → O)
    (ds : ℕ → PolygonDomain (n + 1)) (d : PolygonDomain (m + 1))
    (ψ φ : ℕ → DiscAutomorphism) (π : Fin (n + 2) → Fin (m + 2))
    (hφ : ComponentLimit X Y ds d φ π)
    (hψ : ∀ j, Tendsto (fun k ↦ (ψ k).invFun ((ds k).puncture j)) atTop (𝓝 (d.puncture (π j))))
    {a₀ : A} {a : ℕ → A} (ha : Tendsto a atTop (𝓝 a₀))
    (Q : A → ℂ → M → ℂ →L[ℝ] ℝ)
    (hQ : ∀ F : Set ℂ, IsCompact F → F ⊆ d.surface → ∃ ε : ℝ, 0 < ε ∧
      ∀ v, ContMDiffOn Tgt 𝓘(ℝ) ∞ (fun p : A × ℂ × M ↦ Q p.1 p.2.1 p.2.2 v)
        (closedBall a₀ ε ×ˢ (F ×ˢ univ)))
    (h₀ : ∀ z ∈ d.surface, ∀ (x : M), Q a₀ z x = (D.polygonData (m + 1) Y d).hamiltonianForm z x)
    (hcanon : ∀ F : Set ℂ, IsCompact F → F ⊆ d.surface → ∀ᶠ k in atTop,
      ∀ z ∈ F, ∀ (x : M) (v : ℂ), componentHamiltonian D X (ds k) (ψ k) v z x = Q (a k) z x v)
    (x₀ : M) (K : Set (ℂ × E)) (hK : IsCompact K)
    (hKS : K ⊆ d.surface ×ˢ (extChartAt I x₀).target) (r : ℕ) (v : ℂ) :
    TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r
      (fun p : ℂ × E ↦ componentHamiltonian D X (ds k) (φ k) v p.1 ((extChartAt I x₀).symm p.2))
      (d.surface ×ˢ (extChartAt I x₀).target))
      (iteratedFDerivWithin ℝ r
        (fun p : ℂ × E ↦ componentHamiltonian D Y d DiscAutomorphism.refl v p.1 ((extChartAt I x₀).symm p.2))
        (d.surface ×ˢ (extChartAt I x₀).target)) atTop K := by
  by_cases hKne : K.Nonempty
  · let Z := Prod.fst '' K
    have hZs : Z ⊆ d.surface := by
      rintro _ ⟨p,hp,rfl⟩
      exact (hKS hp).1
    obtain ⟨U,F,δ,hU,hZU,hF,hFs,hδ,hδ',hmap⟩ :=
      compact_angularGauge_region d Z (hK.image continuous_fst) (hKne.image _) hZs
    obtain ⟨g,hg,hgb,hformula⟩ := angularGauge_params_of_mark_limits hm ψ hφ hψ
    obtain ⟨ε,hε,hSmooth⟩ := hQ F hF hFs
    let R := closedBall a₀ ε ×ˢ closedBall (0 : G) δ
    let T := (extChartAt I x₀).target
    let S := d.surface ×ˢ T
    let W := (closedDisc ∩ U) ×ˢ T
    let model := parameterizedGaugeForm (I := I) Q x₀ v
    let b (k : ℕ) : A × G := (a k,g k)
    have hb : Tendsto b atTop (𝓝 (a₀,0)) := ha.prodMk_nhds hg
    have hzero : (0 : G) ∈ closedBall 0 δ := mem_closedBall_self hδ.le
    have hb₀ : (a₀,0) ∈ R := ⟨mem_closedBall_self hε.le,hzero⟩
    have hUs : closedDisc ∩ U ⊆ d.surface := by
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
      (uniqueDiffOn_closedBall_of_pos a₀ hε).prod (uniqueDiffOn_closedBall_of_pos 0 hδ)
    have hModel : ContDiffOn ℝ ∞ model (R ×ˢ W) :=
      parameterizedGaugeForm_contDiffOn Q hSmooth x₀ v hδ' U hmap
    have hCompact : IsCompact R := (isCompact_closedBall a₀ ε).prod (isCompact_closedBall 0 δ)
    have h_in : ∀ᶠ k in atTop, b k ∈ R := by
      filter_upwards [ha.eventually (ball_mem_nhds a₀ hε),hg.eventually (ball_mem_nhds 0 hδ)] with k hka hkg
      exact ⟨ball_subset_closedBall hka,ball_subset_closedBall hkg⟩
    have hUniform := tendstoUniformlyOn_iteratedFDerivWithin_of_joint_model
      hCompact hK hKW hUniqueR hUniqueW hModel hb₀ hb h_in r
    refine (hUniform.congr ?_).congr_right ?_
    · filter_upwards [h_in,hcanon F hF hFs] with k hk hc p hp
      have hEq : EqOn (fun q ↦ model (b k,q)) (fun q : ℂ × E ↦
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
        change Q (a k) (angularGauge (g k,q.1)) x (fderiv ℝ angularGauge (g k,q.1) (0,v)) = _
        rw [← hf,← hdρ,← hc (ρ.toFun q.1) hρ x]
        exact componentHamiltonian_comp_of_closedDisc D X (ds k) (ψ k) (φ k) hdisc x v
      change iteratedFDerivWithin ℝ r (fun q ↦ model (b k,q)) W p = _
      rw [iteratedFDerivWithin_congr hEq (hKW hp) r,hDeriv _ hp]
    · intro p hp
      have hEq : EqOn (fun q ↦ model ((a₀,0),q)) (fun q : ℂ × E ↦
          componentHamiltonian D Y d DiscAutomorphism.refl v q.1 ((extChartAt I x₀).symm q.2)) W := by
        intro q hq
        have hdiff := angularGauge_fderivWithin (p := (0 : G)) (by simp) hq.1.1 v
        have hRefl : EqOn (fun z ↦ angularGauge ((0 : G),z)) DiscAutomorphism.refl.toFun closedDisc :=
          fun z _ ↦ angularGauge_zero z
        rw [fderivWithin_congr' hRefl hq.1.1] at hdiff
        change Q a₀ (angularGauge (0,q.1)) ((extChartAt I x₀).symm q.2)
          (fderiv ℝ angularGauge (0,q.1) (0,v)) = _
        rw [angularGauge_zero,← hdiff,h₀ q.1 (hUs hq.1),PolygonData.hamiltonianForm_apply]
        rfl
      change iteratedFDerivWithin ℝ r (fun q ↦ model ((a₀,0),q)) W p = _
      rw [iteratedFDerivWithin_congr hEq (hKW hp) r,hDeriv _ hp]
  · rw [not_nonempty_iff_eq_empty.mp hKne]
    exact tendstoUniformlyOn_empty

end JainFirst.Floer.V4
