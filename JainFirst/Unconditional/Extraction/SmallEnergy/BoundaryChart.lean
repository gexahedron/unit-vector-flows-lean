module

public import JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryAdapted
import Mathlib.Analysis.Calculus.TangentCone.Real
import TauCeti.Geometry.Symplectic.JHolomorphic.Line
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Small energy, boundary: the chart estimate at a point of the Lagrangian

McDuff–Salamon, *J-holomorphic curves*, 2nd ed., Lemma 4.3.1 (ii) with §8.1 and Remark 4.3.2,
read in the extended chart at a point `i n₀` of the Lagrangian, for solutions `u` of the Floer
equation `(du - X_K)^{0,1} = 0` on a relative square `B_s(c) ∩ H` whose values near the edge
lie in a neighbourhood `O` of `i n₀`.

* `chartEquation_within`: the coordinate expression `extChartAt ∘ u` is `C³` up to the edge and
  solves the coordinate Floer equation, with the chart representatives of the data and
  derivatives within `H`, at every point of the relative square, including the edge: at interior
  points this is TauCeti's `SmoothTwoForm.fderiv_extChartAt_comp_stdComplexLineImag_sub`, and the
  edge points are limits of interior points.
* `exists_local_chart_boundary_estimate`: the boundary mean-value inequality for the coordinate
  expression on half-discs centred on the edge near a fixed source point `ζ₀`, obtained from
  `exists_local_boundary_meanValue_transport` through the adapted transition of
  `exists_adaptedTransition`.
-/

@[expose] public noncomputable section

open Complex ContinuousLinearMap Filter Function MeasureTheory Metric Module Real Set Topology
  TauCeti
open scoped Manifold InnerProductSpace OnePoint

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

section Geometry

theorem mem_upperHalf {z : ℝ × ℝ} : z ∈ upperHalf ↔ 0 ≤ z.2 := Iff.rfl

theorem isOpen_upperHalf_pos : IsOpen {z : ℝ × ℝ | 0 < z.2} :=
  isOpen_lt continuous_const continuous_snd

/-- The closed upper half-plane has unique derivatives. -/
theorem uniqueDiffOn_upperHalf : UniqueDiffOn ℝ upperHalf := by
  refine uniqueDiffOn_convex
    (convex_halfSpace_ge (f := fun z : ℝ × ℝ ↦ z.2) (LinearMap.snd ℝ ℝ ℝ).isLinear 0) ?_
  refine ⟨(0, 1), mem_interior.2 ⟨{z : ℝ × ℝ | 0 < z.2}, fun z hz ↦ ?_,
    isOpen_upperHalf_pos, by simp⟩⟩
  simp only [upperHalf, mem_ofPred_eq]
  exact le_of_lt hz

/-- The relative squares of the closed upper half-plane have unique derivatives. -/
theorem uniqueDiffOn_ball_inter_upperHalf (c : ℝ × ℝ) (s : ℝ) :
    UniqueDiffOn ℝ (ball c s ∩ upperHalf) := by
  rw [inter_comm]; exact uniqueDiffOn_upperHalf.inter isOpen_ball

/-- Points of a relatively open subset of the half-plane are limits of interior points. -/
theorem inter_upperHalf_subset_closure {V : Set (ℝ × ℝ)} (hV : IsOpen V) :
    V ∩ upperHalf ⊆ closure (V ∩ {z : ℝ × ℝ | 0 < z.2}) := by
  intro y hy
  have hf : Continuous fun t : ℝ ↦ y + ((0 : ℝ), t) := by fun_prop
  have hlim : Tendsto (fun t : ℝ ↦ y + ((0 : ℝ), t)) (𝓝[>] 0) (𝓝 y) := by
    have := (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [Prod.mk_zero_zero, add_zero] at this
  refine mem_closure_of_tendsto hlim ?_
  have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), y + ((0 : ℝ), t) ∈ V :=
    hlim.eventually (hV.mem_nhds hy.1)
  filter_upwards [hb, self_mem_nhdsWithin] with t ht htpos
  refine ⟨ht, ?_⟩
  change 0 < (y + ((0 : ℝ), t)).2
  have hy2 : 0 ≤ y.2 := hy.2
  simp only [Prod.snd_add]
  exact add_pos_of_nonneg_of_pos hy2 htpos

end Geometry


section ChartEquation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

omit [I.Boundaryless] in
/-- **The coordinate Floer equation within the half-plane.** Let `u` be `C³` on a relatively open
set `V ∩ H` up to the edge, with values in the chart source at `α`, and solve the Floer equation at
the interior points. Then `extChartAt ∘ u` is `C³` there and solves the coordinate equation with
continuous representatives of the chart data (agreeing with the chart expressions over `H`), with
derivatives within `H`, at every point of `V ∩ H`, including the edge. -/
theorem chartEquation_within {form : SmoothTwoForm I M} (α : M)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {Ks Kt : ℝ × ℝ → M → ℝ}
    {Ĵ : (ℝ × ℝ) × E → E →L[ℝ] E} {Xs Xt : (ℝ × ℝ) × E → E} {U : Set (ℝ × ℝ)}
    (hĴ : ContinuousOn Ĵ (U ×ˢ (extChartAt I α).target))
    (hXs : ContinuousOn Xs (U ×ˢ (extChartAt I α).target))
    (hXt : ContinuousOn Xt (U ×ˢ (extChartAt I α).target))
    (hagree : ∀ q ∈ (U ∩ upperHalf) ×ˢ (extChartAt I α).target,
      Ĵ q = Floer.almostComplexInChartAt I α J q ∧
      Xs q = form.hamiltonianVectorFieldInChartAt α Ks q ∧
      Xt q = form.hamiltonianVectorFieldInChartAt α Kt q)
    {u : ℝ × ℝ → M} {V : Set (ℝ × ℝ)} (hV : IsOpen V) (hcs : V ∩ upperHalf ⊆ U)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (V ∩ upperHalf))
    (hmaps : MapsTo u (V ∩ upperHalf) (extChartAt I α).source)
    (heq : ∀ y ∈ V, 0 < y.2 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J y (u y)) (form.perturbedMFDeriv Ks Kt u y).toLinearMap) :
    ContDiffOn ℝ 3 (extChartAt I α ∘ u) (V ∩ upperHalf) ∧
    ∀ y ∈ V ∩ upperHalf,
      fderivWithin ℝ (extChartAt I α ∘ u) upperHalf y stdComplexLineImag -
          Xt (y, extChartAt I α (u y)) =
        Ĵ (y, extChartAt I α (u y))
          (fderivWithin ℝ (extChartAt I α ∘ u) upperHalf y stdComplexLineReal -
            Xs (y, extChartAt I α (u y))) := by
  set χ := extChartAt I α with hχ_def
  set S₀ := V ∩ upperHalf with hS₀_def
  have hv : ContDiffOn ℝ 3 (χ ∘ u) S₀ := contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_extChartAt (n := 3)).comp hu fun y hy ↦ by
      rw [← extChartAt_source I]; exact hmaps hy)
  refine ⟨hv, ?_⟩
  have hS₀ : UniqueDiffOn ℝ S₀ := by
    rw [hS₀_def, inter_comm]; exact uniqueDiffOn_upperHalf.inter hV
  have hfd : ∀ y ∈ S₀, fderivWithin ℝ (χ ∘ u) upperHalf y = fderivWithin ℝ (χ ∘ u) S₀ y :=
    fun y hy ↦ by rw [hS₀_def, inter_comm, fderivWithin_inter (hV.mem_nhds hy.1)]
  have hF : ContinuousOn (fun y ↦ fderivWithin ℝ (χ ∘ u) S₀ y) S₀ :=
    hv.continuousOn_fderivWithin hS₀ (by norm_num)
  have hpair : ContinuousOn (fun y : ℝ × ℝ ↦ (y, χ (u y))) S₀ :=
    continuousOn_id.prodMk hv.continuousOn
  have hmapsU : MapsTo (fun y : ℝ × ℝ ↦ (y, χ (u y))) S₀ (U ×ˢ χ.target) := fun y hy ↦
    ⟨hcs hy, χ.map_source (hmaps hy)⟩
  have hf : ContinuousOn (fun y ↦ fderivWithin ℝ (χ ∘ u) S₀ y stdComplexLineImag -
      Xt (y, χ (u y))) S₀ :=
    (hF.clm_apply continuousOn_const).sub (hXt.comp hpair hmapsU)
  have hg : ContinuousOn (fun y ↦ Ĵ (y, χ (u y)) (fderivWithin ℝ (χ ∘ u) S₀ y stdComplexLineReal -
      Xs (y, χ (u y)))) S₀ :=
    (hĴ.comp hpair hmapsU).clm_apply ((hF.clm_apply continuousOn_const).sub
      (hXs.comp hpair hmapsU))
  have hint : EqOn (fun y ↦ fderivWithin ℝ (χ ∘ u) S₀ y stdComplexLineImag - Xt (y, χ (u y)))
      (fun y ↦ Ĵ (y, χ (u y)) (fderivWithin ℝ (χ ∘ u) S₀ y stdComplexLineReal -
        Xs (y, χ (u y)))) (V ∩ {z : ℝ × ℝ | 0 < z.2}) := by
    intro y hy
    have hyS : y ∈ S₀ := ⟨hy.1, mem_upperHalf.2 (le_of_lt hy.2)⟩
    have hnhds : S₀ ∈ 𝓝 y := inter_mem (hV.mem_nhds hy.1)
      (mem_of_superset (isOpen_upperHalf_pos.mem_nhds hy.2) fun z hz ↦
        mem_upperHalf.2 (le_of_lt hz))
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u y :=
      ((hu.mdifferentiableOn (by norm_num)) y hyS).mdifferentiableAt hnhds
    have h := form.fderiv_extChartAt_comp_stdComplexLineImag_sub hmd (hmaps hyS) (heq y hy.1 hy.2)
    obtain ⟨hJa, hXsa, hXta⟩ := hagree (y, χ (u y)) ⟨⟨hcs hyS, hyS.2⟩, χ.map_source (hmaps hyS)⟩
    simp only [fderivWithin_of_mem_nhds hnhds]
    rw [hJa, hXsa, hXta]
    exact h
  intro y hy
  have h := hint.of_subset_closure hf hg (fun z hz ↦ ⟨hz.1, mem_upperHalf.2 (le_of_lt hz.2)⟩)
    (inter_upperHalf_subset_closure hV) hy
  simpa only [hfd y hy] using h

end ChartEquation


section Local

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' (⊤ : ℕ∞) N]

omit [I.Boundaryless] in
/-- Where the domain-dependent structure is a fixed structure `J₀`, its chart expression is the
chart expression of `J₀`. -/
theorem almostComplexInChartAt_eq_inChart (α : M) (J₀ : SmoothAlmostComplexStructure I M)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {z : ℝ × ℝ}
    (hJz : ∀ x, J z x = J₀.almostComplexStructureAt x) (y : E) :
    Floer.almostComplexInChartAt I α J (z, y) = J₀.inChart α y := by
  ext1 v
  rw [Floer.almostComplexInChartAt_apply, SmoothAlmostComplexStructure.inChart_def,
    ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hJz,
    SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap, ContinuousLinearMap.coe_coe]

theorem preimage_upperHalf_equivRealProdCLM :
    equivRealProdCLM ⁻¹' upperHalf = {y : ℂ | 0 ≤ y.im} := by
  ext y; simp [upperHalf]

/-- **The boundary chart estimate at a point of the Lagrangian** (McDuff–Salamon Lemma 4.3.1 (ii),
§8.1, Remark 4.3.2). Let the data have chart representatives on a half-plane window `U`
(`HalfChartDataConverge`), with the boundary structure `J₀` and zero tangential perturbation on the
edge. At `n₀ ∈ N` and an edge point `ζ₀` with `equivRealProdCLM ζ₀ ∈ U` there are a neighbourhood
`O` of `i n₀` inside the chart source and `ε, δ > 0`, `C ≥ 0` such that, for the members near `∞`,
every solution `u` on a relative square `B_s(c) ∩ H ⊆ U` (`C³` up to the edge, solving the equation
at interior points, edge values on the Lagrangian), and every half-disc `H ∩ B_R(x)` centred on the
edge within `ε` of `ζ₀` whose points lie over `B_s(c)` with values of `u` in `O`, the coordinate
expression `w = extChartAt ∘ u ∘ equivRealProdCLM` satisfies
`π ρ² (1 + ‖∂ₛw(z)‖²) ≤ C ∫_{H ∩ B_r(x)} (1 + ‖∂ₛw‖²)` once the right-hand integral is below `δ`. -/
theorem exists_local_chart_boundary_estimate {form : SmoothTwoForm I M}
    (hω : form.IsNondegenerate) {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : form.Tames J₀)
    {i : N → M} (hL : hω.IsLagrangianEmbedding I' i)
    {J : OnePoint ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : OnePoint ℕ → ℝ × ℝ → M → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hdata : HalfChartDataConverge form J Ks Kt U)
    (hJb : ∀ p, ∀ z ∈ U, z.2 = 0 → ∀ x, J p z x = J₀.almostComplexStructureAt x)
    (hKb : ∀ p, ∀ z ∈ U, z.2 = 0 → ∀ x, Ks p z x = 0)
    (n₀ : N) {ζ₀ : ℂ} (hζ₀ : equivRealProdCLM ζ₀ ∈ U) (hζ₀r : ζ₀.im = 0) :
    ∃ O : Set M, IsOpen O ∧ i n₀ ∈ O ∧ O ⊆ (extChartAt I (i n₀)).source ∧
    ∃ ε > 0, ∃ δ > 0, ∃ C ≥ 0, ∀ᶠ p in 𝓝 (∞ : OnePoint ℕ),
      ∀ ⦃u : ℝ × ℝ → M⦄ ⦃c : ℝ × ℝ⦄ ⦃s : ℝ⦄ ⦃x z : ℂ⦄ ⦃r R ρ : ℝ⦄,
      x.im = 0 → 0 ≤ z.im → 0 ≤ ρ → r < R → ball z ρ ⊆ ball x r →
      ball c s ∩ upperHalf ⊆ U →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (ball c s ∩ upperHalf) →
      (∀ y ∈ ball c s, 0 < y.2 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J p y (u y)) (form.perturbedMFDeriv (Ks p) (Kt p) u y).toLinearMap) →
      (∀ y ∈ ball c s, y.2 = 0 → u y ∈ range i) →
      (∀ y ∈ {y : ℂ | 0 ≤ y.im} ∩ ball x R, equivRealProdCLM y ∈ ball c s ∧
        dist y ζ₀ < ε ∧ u (equivRealProdCLM y) ∈ O) →
      ∫ y in {y : ℂ | 0 ≤ y.im} ∩ ball x r, (1 + ‖fderivWithin ℝ
        (extChartAt I (i n₀) ∘ u ∘ equivRealProdCLM) {y : ℂ | 0 ≤ y.im} y 1‖ ^ 2) < δ →
      π * ρ ^ 2 * (1 + ‖fderivWithin ℝ (extChartAt I (i n₀) ∘ u ∘ equivRealProdCLM)
          {y : ℂ | 0 ≤ y.im} z 1‖ ^ 2) ≤
        C * ∫ y in {y : ℂ | 0 ≤ y.im} ∩ ball x r, (1 + ‖fderivWithin ℝ
          (extChartAt I (i n₀) ∘ u ∘ equivRealProdCLM) {y : ℂ | 0 ≤ y.im} y 1‖ ^ 2) := by
  classical
  set χ := extChartAt I (i n₀) with hχ_def
  obtain ⟨Ĵ, Xs, Xt, hĴ, hXs, hXt, hĴc, hXsc, hXtc, hagree⟩ := hdata (i n₀)
  obtain ⟨S, O₁, hS, hSs, hSt, hO₁, hn₀O₁, hO₁src, hO₁maps, hflat, hstd⟩ :=
    exists_adaptedTransition hω hJ₀ hL n₀
  set W : Set (ℂ × E) := complexToReal ⁻¹' (U ×ˢ χ.target) with hW_def
  have hUT : IsOpen (U ×ˢ χ.target) := hU.prod (isOpen_extChartAt_target (i n₀))
  have hW : IsOpen W := hUT.preimage complexToReal.continuous
  -- The boundary structure on the edge, in the chart.
  have hJ₀chart : ∀ p, ∀ q : ℂ × E, complexToReal q ∈ U ×ˢ χ.target → q.1.im = 0 →
      complexChartStructure (Ĵ p) q = J₀.inChart (i n₀) q.2 := by
    intro p q hq hqr
    have hre : (equivRealProdCLM q.1).2 = 0 := by simpa using hqr
    have hmem : (equivRealProdCLM q.1, q.2) ∈ (U ∩ upperHalf) ×ˢ χ.target :=
      ⟨⟨hq.1, mem_upperHalf.2 hre.ge⟩, hq.2⟩
    rw [complexChartStructure, (hagree p _ hmem).1,
      almostComplexInChartAt_eq_inChart _ J₀ (hJb p (equivRealProdCLM q.1) hq.1 hre)]
  have hJL : ∀ p, ∀ q ∈ transportDomain S W, q.1.im = 0 → q.2 ∈ boundaryPlane (finrank ℝ F) →
      ∀ a ∈ boundaryPlane (finrank ℝ F), ∀ b ∈ boundaryPlane (finrank ℝ F),
        ⟪a, transportStructure S (complexChartStructure (Ĵ p)) q b⟫_ℝ = 0 := by
    intro p q hq hqr hqL a ha b hb
    have hpb : transportStructure S (complexChartStructure (Ĵ p)) q =
        S.pullbackEnd (J₀.inChart (i n₀)) q.2 := by
      rw [transportStructure_eq_pullbackEnd, OpenPartialHomeomorph.pullbackEnd_def,
        OpenPartialHomeomorph.pullbackEnd_def, hJ₀chart p (q.1, S q.2) hq.2 hqr]
    rw [hpb, hstd q.2 hq.1 hqL]
    exact inner_boundaryStandardComplex ha hb
  have hB1 : ∀ p, ∀ q ∈ W, q.1.im = 0 → complexChartOneForm (Xs p) (Xt p) q 1 = 0 := by
    intro p q hq hqr
    have hre : (equivRealProdCLM q.1).2 = 0 := by simpa using hqr
    have hmem : (equivRealProdCLM q.1, q.2) ∈ (U ∩ upperHalf) ×ˢ χ.target :=
      ⟨⟨hq.1, mem_upperHalf.2 hre.ge⟩, hq.2⟩
    have hKfun : Ks p (equivRealProdCLM q.1) = fun _ ↦ 0 := funext (hKb p _ hq.1 hre)
    rw [complexChartOneForm_one, (hagree p _ hmem).2.1,
      SmoothTwoForm.hamiltonianVectorFieldInChartAt_apply, hKfun,
      SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, map_zero]
  -- The base point in adapted coordinates.
  have hχn₀ : χ (i n₀) ∈ S.target := hO₁maps hn₀O₁
  set q₀ : ℂ × BoundaryCoordinates (finrank ℝ F) := (ζ₀, S.symm (χ (i n₀))) with hq₀_def
  have hq₀ : q₀ ∈ transportDomain S W :=
    ⟨S.map_target hχn₀, by
      change (equivRealProdCLM ζ₀, S (S.symm (χ (i n₀)))) ∈ U ×ˢ χ.target
      rw [S.right_inv hχn₀]
      exact ⟨hζ₀, χ.map_source (mem_extChartAt_source (i n₀))⟩⟩
  obtain ⟨ε₄, hε₄, δ₄, hδ₄, C₄, hC₄, hev₄⟩ := exists_local_boundary_meanValue_transport
    (L := boundaryPlane (finrank ℝ F)) hS hSs (J := fun p ↦ complexChartStructure (Ĵ p))
    (B := fun p ↦ complexChartOneForm (Xs p) (Xt p)) hW
    (fun p ↦ contDiffOn_complexChartStructure (hĴ p))
    (fun p ↦ contDiffOn_complexChartOneForm (hXs p) (hXt p))
    (fun q hq ↦ tendstoContDiffAt_complexChartStructure hUT hĴ hq (hĴc _ hq))
    (fun q hq ↦ tendstoContDiffAt_complexChartOneForm hUT hXs hXt hq (hXsc _ hq) (hXtc _ hq))
    hJL hB1 hq₀ hζ₀r
  -- The window in the target.
  have hcont : ContinuousOn (fun x ↦ S.symm (χ x)) O₁ :=
    hSs.continuousOn.comp ((continuousOn_extChartAt (i n₀)).mono fun x hx ↦ hO₁src hx) hO₁maps
  set O := O₁ ∩ (fun x ↦ S.symm (χ x)) ⁻¹' ball (S.symm (χ (i n₀))) (ε₄ / 2) with hO_def
  have hO : IsOpen O := hcont.isOpen_inter_preimage hO₁ isOpen_ball
  have hn₀O : i n₀ ∈ O := ⟨hn₀O₁, mem_ball_self (half_pos hε₄)⟩
  refine ⟨O, hO, hn₀O, fun x hx ↦ hO₁src hx.1, ε₄ / 2, half_pos hε₄, δ₄, hδ₄, C₄, hC₄, ?_⟩
  filter_upwards [hev₄] with p hp
  intro u c s x z r R ρ hx hz hρ hrR hzρ hcsU hu heq hbd hloc hE
  set e : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM with he_def
  have hHpre : {y : ℂ | 0 ≤ y.im} = e ⁻¹' upperHalf := preimage_upperHalf_equivRealProdCLM.symm
  set V : Set (ℝ × ℝ) := e.symm ⁻¹' ball x R ∩ ball c s with hV_def
  have hV : IsOpen V := (isOpen_ball.preimage e.symm.continuous).inter isOpen_ball
  have hVsub : V ∩ upperHalf ⊆ ball c s ∩ upperHalf := fun y hy ↦ ⟨hy.1.2, hy.2⟩
  have hVloc : ∀ y' ∈ V ∩ upperHalf, e.symm y' ∈ {y : ℂ | 0 ≤ y.im} ∩ ball x R := by
    intro y' hy'
    refine ⟨?_, hy'.1.1⟩
    rw [hHpre, mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
    exact hy'.2
  have hmapsV : MapsTo u (V ∩ upperHalf) χ.source := by
    intro y' hy'
    have h := (hloc _ (hVloc y' hy')).2.2
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    exact hO₁src h.1
  obtain ⟨hv, hceq⟩ := chartEquation_within (form := form) (i n₀) (Ĵ := Ĵ p) (Xs := Xs p)
    (Xt := Xt p) (U := U) (hĴ p).continuousOn (hXs p).continuousOn (hXt p).continuousOn
    (hagree p) hV (hVsub.trans hcsU) (hu.mono hVsub) hmapsV (fun y hy hy2 ↦ heq y hy.2 hy2)
  have heV : ∀ y ∈ {y : ℂ | 0 ≤ y.im} ∩ ball x R, e y ∈ V ∩ upperHalf := by
    intro y hy
    refine ⟨⟨?_, (hloc y hy).1⟩, ?_⟩
    · rw [mem_preimage, ContinuousLinearEquiv.symm_apply_apply]; exact hy.2
    · have h := hy.1
      rw [hHpre] at h
      exact h
  have hw3 : ContDiffOn ℝ 3 (χ ∘ u ∘ e) ({y : ℂ | 0 ≤ y.im} ∩ ball x R) :=
    hv.comp e.contDiff.contDiffOn heV
  have hHu : UniqueDiffOn ℝ {y : ℂ | 0 ≤ y.im} := uniqueDiffOn_setOfPred_le_im 0
  have hfdw : ∀ y ∈ {y : ℂ | 0 ≤ y.im} ∩ ball x R, ∀ v,
      fderivWithin ℝ (χ ∘ u ∘ e) {y : ℂ | 0 ≤ y.im} y v =
        fderivWithin ℝ (χ ∘ u) upperHalf (e y) (e v) := by
    intro y hy v
    have h := e.comp_right_fderivWithin (f := χ ∘ u) (s := upperHalf) (x := y)
      (by rw [← hHpre]; exact hHu y hy.1)
    rw [← hHpre] at h
    rw [show χ ∘ u ∘ e = (χ ∘ u) ∘ e from rfl, h]
    rfl
  have hagr : ∀ y ∈ {y : ℂ | 0 ≤ y.im} ∩ ball x R,
      (e y, χ (u (e y))) ∈ (U ∩ upperHalf) ×ˢ χ.target := fun y hy ↦
    ⟨⟨hcsU (hVsub (heV y hy)), (heV y hy).2⟩, χ.map_source (hmapsV (heV y hy))⟩
  refine hp hx hz hρ hrR hzρ hw3 ?_ ?_ ?_ ?_ hE
  · intro y hy
    rw [hfdw y hy, hfdw y hy, equivRealProdCLM_one, equivRealProdCLM_I, complexChartOneForm_one,
      complexChartOneForm_I]
    exact hceq (e y) (heV y hy)
  · intro y hy v
    simp only [complexChartStructure, Function.comp_apply]
    rw [(hagree p _ (hagr y hy)).1]
    exact Floer.almostComplexInChartAt_apply_apply (hagr y hy).2 _ v
  · intro y hy
    have hO' := (hloc y hy).2.2
    refine ⟨hO₁maps hO'.1, ?_⟩
    rw [Prod.dist_eq]
    refine max_lt ((hloc y hy).2.1.trans (half_lt_self hε₄)) ?_
    exact (mem_ball.1 hO'.2).trans (half_lt_self hε₄)
  · intro y hy hy0
    have hyH : y ∈ {y : ℂ | 0 ≤ y.im} ∩ ball x R := ⟨by simp [hy0], hy⟩
    have hO' := (hloc y hyH).2.2
    have hre : (e y).2 = 0 := by simpa [he_def] using hy0
    exact hflat _ hO'.1 (hbd _ (hloc y hyH).1 hre)


end Local

end JainFirst.Unconditional.Extraction.SmallEnergy
