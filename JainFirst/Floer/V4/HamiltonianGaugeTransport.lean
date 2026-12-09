module

public import JainFirst.Floer.PolygonDataTransport
public import JainFirst.Floer.V4.RelativeRescaling
import all JainFirst.Floer.V4.RelativeRescaling
import all JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.Polygon
import all JainFirst.Floer.GeometricCounts
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Complex.Conformal.BlaschkeProduct

/-!
# Hamiltonian one-forms in relative disc gauges

The angular Möbius parameter keeps all interpolated maps in the closed disc.
This lets us compose with a form smooth within the punctured physical surface,
including at boundary points, before taking joint parameter and source jets.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false

private def angularGauge (q : (ℝ × ℂ) × ℂ) : ℂ :=
  exp ((q.1.1 : ℂ) * Complex.I) *
    ((q.2 - q.1.2) / (1 - (starRingEnd ℂ) q.1.2 * q.2))

private theorem angularGauge_zero (z : ℂ) : angularGauge (0, z) = z := by
  simp [angularGauge]

private theorem angularGauge_closed {p : ℝ × ℂ} (ha : ‖p.2‖ < 1)
    {z : ℂ} (hz : z ∈ closedDisc) : angularGauge (p, z) ∈ closedDisc := by
  rw [mem_closedBall_zero_iff, angularGauge, norm_mul, Complex.norm_exp_ofReal_mul_I,
    one_mul, ← blaschkeFactor_of_norm_lt_one ha]
  exact norm_blaschkeFactor_le_one ha.le (mem_closedBall_zero_iff.1 hz)

private theorem angularGauge_smooth {p : ℝ × ℂ} (ha : ‖p.2‖ < 1)
    {z : ℂ} (hz : z ∈ closedDisc) : ContDiffAt ℝ ∞ angularGauge (p, z) := by
  let q : (ℝ × ℂ) × ℂ := (p, z)
  have hθ : ContDiffAt ℝ ∞ (fun w : (ℝ × ℂ) × ℂ ↦ (w.1.1 : ℂ)) q :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)).contDiffAt
  have hA : ContDiffAt ℝ ∞ (fun w : (ℝ × ℂ) × ℂ ↦ w.1.2) q :=
    (contDiff_snd.comp contDiff_fst).contDiffAt
  have hZ : ContDiffAt ℝ ∞ (fun w : (ℝ × ℂ) × ℂ ↦ w.2) q := contDiff_snd.contDiffAt
  have hConj := Complex.conjCLE.contDiff.contDiffAt.comp q hA
  have hDen := (contDiffAt_const (c := (1 : ℂ))).sub (hConj.mul hZ)
  have hne : 1 - (starRingEnd ℂ) p.2 * z ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_closedBall_zero_iff.1 hz) ha
  have hExp := (Complex.contDiff_exp (𝕜 := ℝ)).contDiffAt.comp q
    (hθ.mul (contDiffAt_const (c := Complex.I)))
  unfold angularGauge
  simpa only [q, Function.comp_def, Complex.conjCLE_apply, starRingEnd_apply, div_eq_mul_inv]
    using! hExp.mul ((hZ.sub hA).mul (hDen.inv hne))

private theorem angularGauge_fderivWithin {p : ℝ × ℂ} (ha : ‖p.2‖ < 1)
    {z : ℂ} (hz : z ∈ closedDisc) (v : ℂ) :
    fderivWithin ℝ (fun w ↦ angularGauge (p, w)) closedDisc z v =
      fderiv ℝ angularGauge (p, z) (0, v) := by
  have hF := (angularGauge_smooth ha hz).differentiableAt (by simp)
  have h := hF.hasFDerivAt.comp z ((hasFDerivAt_const p z).prodMk (hasFDerivAt_id z))
  have heq := h.hasFDerivWithinAt.fderivWithin (DiscAutomorphism.uniqueDiffOn_closedDisc z hz)
  simpa [Function.comp_def] using congrArg (fun A : ℂ →L[ℝ] ℂ ↦ A v) heq

private theorem angularGauge_params_of_matches
    (f : ℕ → DiscAutomorphism) (x y : ℕ → Fin 3 → ℂ) (marks : Fin 3 → ℂ)
    (hmarks : Injective marks) (hx : ∀ i, Tendsto (fun k ↦ x k i) atTop (𝓝 (marks i)))
    (hy : ∀ i, Tendsto (fun k ↦ y k i) atTop (𝓝 (marks i)))
    (hxdisc : ∀ k i, x k i ∈ closedDisc) (hmatch : ∀ k i, (f k).toFun (x k i) = y k i) :
    ∃ a : ℕ → ℝ × ℂ, Tendsto a atTop (𝓝 0) ∧ (∀ k, ‖(a k).2‖ < 1) ∧
      ∀ k, EqOn (f k).toFun (fun z ↦ angularGauge (a k, z)) closedDisc := by
  choose c b hb hform using fun k ↦ exists_fractionalLinear (f k)
  have hcoeff := tendsto_fractionalLinear_coefficients f x y marks hmarks hx hy hxdisc hmatch c b hb hform
  have hc (k : ℕ) : ‖c k‖ = 1 := by
    have hOne : (1 : ℂ) ∈ discBoundary := by simp [discBoundary]
    have hv := mem_sphere_zero_iff_norm.mp ((f k).boundary hOne)
    rw [hform k (sphere_subset_closedBall hOne)] at hv
    change ‖c k * ((1 - b k) / (1 - (starRingEnd ℂ) (b k) * 1))‖ = 1 at hv
    rw [norm_mul, ← blaschkeFactor_of_norm_lt_one (hb k),
      norm_blaschkeFactor_eq_one (hb k).le (norm_one : ‖(1 : ℂ)‖ = 1), mul_one] at hv
    exact hv
  have hC : Tendsto c atTop (𝓝 1) := (continuous_fst.tendsto ((1 : ℂ), (0 : ℂ))).comp hcoeff
  have hB : Tendsto b atTop (𝓝 0) := (continuous_snd.tendsto ((1 : ℂ), (0 : ℂ))).comp hcoeff
  have hArg : Tendsto (fun k ↦ arg (c k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, arg_one] using
      (continuousAt_arg one_mem_slitPlane).tendsto.comp hC
  refine ⟨fun k ↦ (arg (c k), b k), hArg.prodMk_nhds hB, hb, ?_⟩
  intro k z hz
  have hExp : exp ((arg (c k) : ℂ) * Complex.I) = c k := by
    simpa only [hc k, ofReal_one, one_mul] using norm_mul_exp_arg_mul_I (c k)
  simpa only [angularGauge, fractionalLinear, hExp] using hform k hz

private theorem angularGauge_uniform_near_identity (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ p ∈ closedBall (0 : ℝ × ℂ) ε, ∀ z ∈ closedDisc,
        dist (angularGauge (p, z)) z < η := by
  let U : Set ((ℝ × ℂ) × ℂ) := {q | dist (angularGauge q) q.2 < η}
  have hU : ({0} : Set (ℝ × ℂ)) ×ˢ closedDisc ⊆ interior U := by
    rintro ⟨p, z⟩ ⟨hp, hz⟩
    change p = 0 at hp
    subst p
    apply mem_interior_iff_mem_nhds.2
    have h : ContinuousAt (fun q : (ℝ × ℂ) × ℂ ↦ dist (angularGauge q) q.2) (0, z) :=
      (angularGauge_smooth (p := 0) (by simp) hz).continuousAt.dist continuousAt_snd
    have hcenter : dist (angularGauge ((0 : ℝ × ℂ), z)) z < η := by
      simpa only [angularGauge_zero, dist_self] using hη
    exact h.tendsto.eventually (Iio_mem_nhds hcenter)
  obtain ⟨V, W, hV, _, hv, hw, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : ℂ) 1) isOpen_interior hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hV.mem_nhds (hv (mem_singleton 0)))
  let ε := min (r / 2) (1 / 2)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hεr : ε < r := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨ε, hε, (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  intro p hp z hz
  have hvp := hball (mem_ball.2 ((mem_closedBall.1 hp).trans_lt hεr))
  exact interior_subset (hVW ⟨hvp, hw hz⟩)

private theorem angularGauge_param_lt_one {ε : ℝ} (hε : ε < 1) {a : ℝ × ℂ}
    (ha : a ∈ closedBall (0 : ℝ × ℂ) ε) : ‖a.2‖ < 1 := by
  have h := mem_closedBall_zero_iff.1 ha
  rw [Prod.norm_def] at h
  exact (le_max_right _ _).trans_lt (h.trans_lt hε)

private theorem compact_angularGauge_region {n : ℕ} (d : PolygonDomain n)
    (L : Set ℂ) (hL : IsCompact L) (hLne : L.Nonempty) (hLs : L ⊆ d.surface) :
    ∃ (U F : Set ℂ) (ε : ℝ), IsOpen U ∧ L ⊆ U ∧ IsCompact F ∧ F ⊆ d.surface ∧
      0 < ε ∧ ε < 1 ∧
      MapsTo angularGauge (closedBall (0 : ℝ × ℂ) ε ×ˢ (closedDisc ∩ U)) F := by
  let P := range d.puncture
  have hP : IsClosed P := (finite_range d.puncture).isClosed
  have hPne : P.Nonempty := range_nonempty d.puncture
  have hdist : Continuous (fun z ↦ infDist z P) := continuous_infDist_pt P
  obtain ⟨z, hz, hmin⟩ := hL.exists_isMinOn hLne hdist.continuousOn
  have hpos : 0 < infDist z P := (hP.notMem_iff_infDist_pos hPne).1 (hLs hz).2
  let η := infDist z P / 4
  have hη : 0 < η := by dsimp [η]; positivity
  let U : Set ℂ := {w | 2 * η < infDist w P}
  let F : Set ℂ := closedDisc ∩ {w | η ≤ infDist w P}
  have hU : IsOpen U := isOpen_lt continuous_const hdist
  have hLU : L ⊆ U := by
    intro w hw
    exact (show 2 * η < infDist z P by dsimp [η]; linarith).trans_le (hmin hw)
  have hF : IsCompact F := (isCompact_closedBall (0 : ℂ) 1).inter_right (isClosed_le continuous_const hdist)
  have hFs : F ⊆ d.surface := by
    intro w hw
    exact ⟨hw.1, (hP.notMem_iff_infDist_pos hPne).2 (hη.trans_le hw.2)⟩
  obtain ⟨ε, hε, hε', hclose⟩ := angularGauge_uniform_near_identity η hη
  refine ⟨U, F, ε, hU, hLU, hF, hFs, hε, hε', ?_⟩
  rintro ⟨a, w⟩ ⟨ha, hw, hU_w⟩
  refine ⟨angularGauge_closed (angularGauge_param_lt_one hε' ha) hw, ?_⟩
  have hgap := infDist_le_infDist_add_dist (x := w) (y := angularGauge (a, w)) (s := P)
  rw [dist_comm] at hgap
  change η ≤ infDist (angularGauge (a, w)) P
  change 2 * η < infDist w P at hU_w
  linarith [hclose a ha w hw]

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

private def angularGaugeForm {n : ℕ} {d : PolygonDomain n} (Q : PolygonData d form)
    (x₀ : M) (v : ℂ) (q : (ℝ × ℂ) × (ℂ × E)) : ℝ :=
  Q.hamiltonianForm (angularGauge (q.1, q.2.1)) ((extChartAt I x₀).symm q.2.2)
    (fderiv ℝ angularGauge (q.1, q.2.1) (0, v))

private theorem angularGaugeForm_contDiffOn {n : ℕ} {d : PolygonDomain n} (Q : PolygonData d form)
    (x₀ : M) (v : ℂ) {ε : ℝ} (hε : ε < 1) (U : Set ℂ)
    (hmap : MapsTo angularGauge (closedBall (0 : ℝ × ℂ) ε ×ˢ (closedDisc ∩ U)) d.surface) :
    ContDiffOn ℝ ∞ (angularGaugeForm Q x₀ v)
      (closedBall (0 : ℝ × ℂ) ε ×ˢ ((closedDisc ∩ U) ×ˢ (extChartAt I x₀).target)) := by
  let P := closedBall (0 : ℝ × ℂ) ε
  let W := P ×ˢ ((closedDisc ∩ U) ×ˢ (extChartAt I x₀).target)
  let read (q : (ℝ × ℂ) × (ℂ × E)) := (q.1, q.2.1)
  let dG (q : (ℝ × ℂ) × ℂ) := fderiv ℝ angularGauge q (0, v)
  have hread : ContDiff ℝ ∞ read := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hread_mem : MapsTo read W (P ×ˢ closedDisc) := fun _ hq ↦ ⟨hq.1, hq.2.1.1⟩
  have hG : ContDiffOn ℝ ∞ angularGauge (P ×ˢ closedDisc) := fun _ hq ↦
    (angularGauge_smooth (angularGauge_param_lt_one hε hq.1) hq.2).contDiffWithinAt
  have hdG : ContDiffOn ℝ ∞ dG (P ×ˢ closedDisc) := by
    intro q hq
    exact (((angularGauge_smooth (angularGauge_param_lt_one hε hq.1) hq.2).fderiv_right
      (m := ∞) (by simp)).clm_apply contDiffAt_const).contDiffWithinAt
  have hdis := hG.comp hread.contDiffOn hread_mem
  have hd := hdG.comp hread.contDiffOn hread_mem
  have hcoord : ContDiffOn ℝ ∞ (fun q : (ℝ × ℂ) × (ℂ × E) ↦ q.2.2) W :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have hx := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀).comp
    hcoord.contMDiffOn (fun _ hq ↦ hq.2.2)
  have hpair := hdis.contMDiffOn.prodMk hx
  have hpair_mem : MapsTo (fun q : (ℝ × ℂ) × (ℂ × E) ↦
      (angularGauge (read q), (extChartAt I x₀).symm q.2.2)) W (d.surface ×ˢ univ) :=
    fun _ hq ↦ ⟨hmap ⟨hq.1, hq.2.1⟩, mem_univ _⟩
  have hR := (Q.smoothReal.comp hpair hpair_mem).contDiffOn
  have hI := (Q.smoothImag.comp hpair hpair_mem).contDiffOn
  have hre := Complex.reCLM.contDiff.comp_contDiffOn hd
  have him := Complex.imCLM.contDiff.comp_contDiffOn hd
  unfold angularGaugeForm
  simpa only [PolygonData.hamiltonianForm_apply, Function.comp_def,
    Complex.reCLM_apply, Complex.imCLM_apply, read, dG, W, P] using! (hre.mul hR).add (him.mul hI)

private theorem angularGauge_params_of_componentLimits {n m : ℕ} (hm : 1 ≤ m)
    (X : Fin (n + 2) → O) (Y : Fin (m + 2) → O) (ds : ℕ → PolygonDomain (n + 1))
    (d : PolygonDomain (m + 1)) (ψ φ : ℕ → DiscAutomorphism)
    (π : Fin (n + 2) → Fin (m + 2)) (hψ : ComponentLimit X Y ds d ψ π)
    (hφ : ComponentLimit X Y ds d φ π) :
    ∃ a : ℕ → (ℝ × ℂ), Tendsto a atTop (𝓝 0) ∧ (∀ k, ‖(a k).2‖ < 1) ∧
      ∀ k, EqOn ((φ k).trans (ψ k).symm).toFun (fun z ↦ angularGauge (a k, z)) closedDisc := by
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
    simpa only [x, marks, hj i] using hφ.2.2.1 (j i)
  have hy (i : Fin 3) : Tendsto (fun k ↦ y k i) atTop (𝓝 (marks i)) := by
    simpa only [y, marks, hj i] using hψ.2.2.1 (j i)
  exact angularGauge_params_of_matches f x y marks ((polygonDomain_puncture_injective d).comp hi)
    hx hy (fun k i ↦ (φ k).mapsTo_closed_inv (hclosed k i)) hmatch

private theorem componentHamiltonian_comp_of_closedDisc {n : ℕ}
    (D : FloerGeometry (form := form) L) (X : Fin (n + 2) → O) (d : PolygonDomain (n + 1))
    (ψ φ : DiscAutomorphism) {z : ℂ} (hz : z ∈ closedDisc) (x : M) (v : ℂ) :
    componentHamiltonian D X d ψ (fderivWithin ℝ (φ.trans ψ.symm).toFun closedDisc z v)
      ((φ.trans ψ.symm).toFun z) x = componentHamiltonian D X d φ v z x := by
  let ρ := φ.trans ψ.symm
  have heq : EqOn (ψ.toFun ∘ ρ.toFun) φ.toFun closedDisc := fun w hw ↦
    ψ.inverse.2 (φ.mapsTo_closed hw)
  have hD := ρ.fderivWithin_closedDisc_comp ψ hz
  rw [fderivWithin_congr' heq hz] at hD
  have hV := congrArg (fun A : ℂ →L[ℝ] ℂ ↦ A v) hD
  change fderivWithin ℝ φ.toFun closedDisc z v =
    fderivWithin ℝ ψ.toFun closedDisc (ρ.toFun z) (fderivWithin ℝ ρ.toFun closedDisc z v) at hV
  change componentHamiltonian D X d ψ (fderivWithin ℝ ρ.toFun closedDisc z v) (ρ.toFun z) x = _
  simp only [componentHamiltonian, ← hV, show ψ.toFun (ρ.toFun z) = φ.toFun z from heq hz]

/-- Exact canonical thick agreement on every compact subset of the component
implies the actual V4 Hamiltonian coefficient convergence in every other
rescaling that realizes the same component and cluster map. The derivatives
are within the literal component surface and target chart. -/
theorem componentHamiltonian_tendsto_of_compact_agreement {n m : ℕ} (hm : 1 ≤ m)
    (D : FloerGeometry (form := form) L) (X : Fin (n + 2) → O) (Y : Fin (m + 2) → O)
    (ds : ℕ → PolygonDomain (n + 1)) (d : PolygonDomain (m + 1))
    (ψ φ : ℕ → DiscAutomorphism) (π : Fin (n + 2) → Fin (m + 2))
    (hψ : ComponentLimit X Y ds d ψ π) (hφ : ComponentLimit X Y ds d φ π)
    (hcanon : ∀ F : Set ℂ, IsCompact F → F ⊆ d.surface → ∀ᶠ k in atTop,
      ∀ z ∈ F, ∀ (x : M) (v : ℂ),
        componentHamiltonian D X (ds k) (ψ k) v z x =
          (D.polygonData (m + 1) Y d).hamiltonianForm z x v)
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
      rintro _ ⟨p, hp, rfl⟩
      exact (hKS hp).1
    obtain ⟨U, F, ε, hU, hZU, hF, hFs, hε, hε', hmap⟩ :=
      compact_angularGauge_region d Z (hK.image continuous_fst) (hKne.image _) hZs
    obtain ⟨a, ha, hab, hformula⟩ := angularGauge_params_of_componentLimits hm X Y ds d ψ φ π hψ hφ
    let P := closedBall (0 : ℝ × ℂ) ε
    let T := (extChartAt I x₀).target
    let S := d.surface ×ˢ T
    let W := (closedDisc ∩ U) ×ˢ T
    let Q := D.polygonData (m + 1) Y d
    let Fmodel := angularGaugeForm Q x₀ v
    let jet (q : (ℝ × ℂ) × (ℂ × E)) :=
      iteratedFDerivWithin ℝ r (fun p ↦ Fmodel (q.1, p)) W q.2
    have hzero : (0 : ℝ × ℂ) ∈ P := mem_closedBall_self hε.le
    have hUs : closedDisc ∩ U ⊆ d.surface := by
      intro z hz
      have hzPair : ((0 : ℝ × ℂ), z) ∈ P ×ˢ (closedDisc ∩ U) := ⟨hzero, hz⟩
      simpa only [angularGauge_zero] using hFs (hmap hzPair)
    have hW : W = S ∩ (Prod.fst ⁻¹' U) := by
      ext p
      exact ⟨fun h ↦ ⟨⟨hUs h.1, h.2⟩, h.1.2⟩, fun h ↦ ⟨⟨h.1.1.1, h.2⟩, h.1.2⟩⟩
    have hKW : K ⊆ W := fun p hp ↦ ⟨⟨(hKS hp).1.1, hZU ⟨p, hp, rfl⟩⟩, (hKS hp).2⟩
    have hDeriv (f : ℂ × E → ℝ) {p : ℂ × E} (hp : p ∈ K) :
        iteratedFDerivWithin ℝ r f W p = iteratedFDerivWithin ℝ r f S p := by
      rw [hW]
      exact iteratedFDerivWithin_inter_open (hU.preimage continuous_fst) (hKW hp).1.2
    have hUniqueW : UniqueDiffOn ℝ W :=
      (DiscAutomorphism.uniqueDiffOn_closedDisc.inter hU).prod (uniqueDiffOn_extChartAt_target x₀)
    have hUniqueP : UniqueDiffOn ℝ P := uniqueDiffOn_closedBall_of_pos 0 hε
    have hjets : ContinuousOn jet (P ×ˢ W) :=
      (angularGaugeForm_contDiffOn Q x₀ v hε' U (hmap.mono_right hFs)).continuousOn_iteratedFDerivWithin_prod_right
        (hUniqueP.prod hUniqueW) r (by simp)
    have hUC := ((isCompact_closedBall (0 : ℝ × ℂ) ε).prod hK).uniformContinuousOn_of_continuous
      (hjets.mono (prod_mono Subset.rfl hKW))
    have h_in : ∀ᶠ k in atTop, a k ∈ P :=
      (ha.eventually (ball_mem_nhds 0 hε)).mono (fun _ hk ↦ ball_subset_closedBall hk)
    have hinput : TendstoUniformlyOn (fun k p ↦ (a k, p)) (fun p ↦ (0, p)) atTop K := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro δ hδ
      filter_upwards [Metric.tendsto_nhds.1 ha δ hδ] with k hk p _
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
      exact hk
    have hpair : ∀ᶠ k in atTop, ∀ p ∈ K, (a k, p) ∈ P ×ˢ K :=
      h_in.mono (fun _ hk _ hp ↦ ⟨hk, hp⟩)
    have hpair₀ : ∀ p ∈ K, ((0 : ℝ × ℂ), p) ∈ P ×ˢ K := fun _ hp ↦ ⟨hzero, hp⟩
    have hunif := UniformContinuousOn.comp_tendstoUniformlyOn_eventually hpair hpair₀ hUC hinput
    refine (hunif.congr ?_).congr_right ?_
    · filter_upwards [h_in, hcanon F hF hFs] with k hk hc p hp
      have heq : EqOn (fun q ↦ Fmodel (a k, q)) (fun q : ℂ × E ↦
          componentHamiltonian D X (ds k) (φ k) v q.1 ((extChartAt I x₀).symm q.2)) W := by
        intro q hq
        let ρ := (φ k).trans (ψ k).symm
        let x := (extChartAt I x₀).symm q.2
        have hclosed := hq.1.1
        have hf : ρ.toFun q.1 = angularGauge (a k, q.1) := hformula k hclosed
        have hρ : ρ.toFun q.1 ∈ F := by
          rw [hf]
          exact hmap ⟨hk, hq.1⟩
        have hdρ : fderivWithin ℝ ρ.toFun closedDisc q.1 v =
            fderiv ℝ angularGauge (a k, q.1) (0, v) := by
          rw [fderivWithin_congr' (hformula k) hclosed, angularGauge_fderivWithin (hab k) hclosed]
        change Q.hamiltonianForm (angularGauge (a k, q.1)) x
          (fderiv ℝ angularGauge (a k, q.1) (0, v)) = _
        rw [← hf, ← hdρ, ← hc (ρ.toFun q.1) hρ x]
        exact componentHamiltonian_comp_of_closedDisc D X (ds k) (ψ k) (φ k) hclosed x v
      change iteratedFDerivWithin ℝ r (fun q ↦ Fmodel (a k, q)) W p = _
      rw [iteratedFDerivWithin_congr heq (hKW hp) r, hDeriv _ hp]
    · intro p hp
      have hEq : EqOn (fun q ↦ Fmodel (0, q)) (fun q : ℂ × E ↦
          componentHamiltonian D Y d DiscAutomorphism.refl v q.1 ((extChartAt I x₀).symm q.2)) W := by
        intro q hq
        have hdiff := angularGauge_fderivWithin (p := (0 : ℝ × ℂ)) (by simp) hq.1.1 v
        have hRefl : EqOn (fun z ↦ angularGauge ((0 : ℝ × ℂ), z)) DiscAutomorphism.refl.toFun closedDisc :=
          fun z _ ↦ angularGauge_zero z
        rw [fderivWithin_congr' hRefl hq.1.1] at hdiff
        change Q.hamiltonianForm (angularGauge (0, q.1)) ((extChartAt I x₀).symm q.2)
          (fderiv ℝ angularGauge (0, q.1) (0, v)) = _
        rw [angularGauge_zero, ← hdiff, PolygonData.hamiltonianForm_apply]
        rfl
      change iteratedFDerivWithin ℝ r (fun q ↦ Fmodel (0, q)) W p = _
      rw [iteratedFDerivWithin_congr hEq (hKW hp) r, hDeriv _ hp]
  · rw [not_nonempty_iff_eq_empty.mp hKne]
    exact tendstoUniformlyOn_empty

end JainFirst.Floer.V4
