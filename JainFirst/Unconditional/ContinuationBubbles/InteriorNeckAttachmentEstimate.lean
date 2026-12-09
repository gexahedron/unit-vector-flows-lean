module

public import JainFirst.LagrangianBoundaryEnergy
public import JainFirst.StableExtraction2Area
public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Neck
public import TauCeti.Topology.MetricSpace.Annulus

/-! Quantitative oscillation on a chart-confined actual interior neck.
The cutoff factors come from the annular differential inequality, not from
summing a small gradient over an unbounded number of annular shells. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology RealInnerProductSpace

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "IC" => 𝓘(ℝ, ℂ)

/-- The closed annulus on which neck energy is measured. -/
def interiorNeckAnnulus (z₀ : ℂ) (a b : ℝ) : Set ℂ :=
  {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}

omit [FiniteDimensional ℝ E] in
/-- A confined Darboux chart gives a uniform middle-annulus oscillation
estimate, with actual symplectic area of the map on the entire neck. The
estimate remains uniform as the conformal modulus becomes unbounded. -/
theorem exists_interior_darboux_neck_estimate
    (hJ : form.Tames J)
    (ψ : PartialDiffeomorph I 𝓘(ℝ,V) M V ∞)
    (ω₀ : SymplecticForm V) (J₀ : AlmostComplexStructure V)
    (hg : ∀ v w, ω₀ v (J₀ w) = inner ℝ v w)
    (hDarboux : ∀ y ∈ ψ.target, ∀ v w,
      boundaryChartForm form ψ y ![v,w] = ω₀ v w)
    {K : Set V} (hK : IsCompact K) (hKW : K ⊆ ψ.target) :
    ∃ δ > 0, ∃ C > 0, ∃ γ : ℝ, 0 < γ ∧
      ∀ {u : ℂ → M} {Ω : Set ℂ} (_hΩ : IsOpen Ω)
        (_hu : ContMDiffOn IC I 3 u Ω) (_huψ : MapsTo u Ω ψ.source)
        {z₀ : ℂ} {a b : ℝ} (_ha : 0 < a)
        (_hAnn : interiorNeckAnnulus z₀ a b ⊆ Ω)
        (_huK : MapsTo (ψ ∘ u) (interiorNeckAnnulus z₀ a b) K)
        (_hCR : ∀ z ∈ Ω, mfderiv IC I u z Complex.I = J (u z) (mfderiv IC I u z (1 : ℂ)))
        (_hArea : (∫ z in interiorNeckAnnulus z₀ a b, boundaryAreaDensity form u univ z) < δ),
        ∀ {r₁ r₂ : ℝ}, 2 * a ≤ r₁ → 3 * r₂ ≤ 2 * b →
        ∀ x ∈ interiorNeckAnnulus z₀ r₁ r₂, ∀ y ∈ interiorNeckAnnulus z₀ r₁ r₂,
          ‖ψ (u x) - ψ (u y)‖ ≤ C *
            √(∫ z in interiorNeckAnnulus z₀ a b, boundaryAreaDensity form u univ z) *
            ((2 * a / r₁) ^ γ + (3 * r₂ / (2 * b)) ^ γ) := by
  let J' := J.chartPushforward ψ.toOpenPartialHomeomorph
  have hJ' : ContDiffOn ℝ ∞ J' ψ.target :=
    J.contDiffOn_chartPushforward ψ.contMDiffOn ψ.symm.contMDiffOn
  have hJsq (y : V) (hy : y ∈ K) (v : V) : J' y (J' y v) = -v := by
    simpa only [SmoothAlmostComplexStructure.toContMDiff_chartPushforward] using
      (J.toContMDiff ⊤).chartPushforward_apply_chartPushforward_apply ψ.toOpenPartialHomeomorph
        (hKW hy) (ψ.mdifferentiableAt (by simp) (ψ.map_target (hKW hy)))
        (ψ.symm.mdifferentiableAt (by simp) (hKW hy)) v
  obtain ⟨c,_,hc,_,hco⟩ := exists_boundaryChart_energy_bounds hJ ψ hK hKW
  obtain ⟨M₀,hM₀⟩ := hK.exists_bound_of_continuousOn (hJ'.continuousOn.mono hKW)
  let B := max M₀ 1
  have hB : 1 ≤ B := le_max_right _ _
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hJM (x : V) (hx : x ∈ K) : ‖J' x‖ ≤ B := (hM₀ x hx).trans (le_max_left _ _)
  obtain ⟨δ,hδ,hneck⟩ := ω₀.exists_pos_forall_norm_sub_le_annulus (J₀ := J₀) hg
    ψ.open_target (hJ'.of_le (by simp)) hK hKW hJsq
  let γ := c / (1 + B) ^ 2
  let C := (1 + B) * (2 * Real.pi + (1 + B) ^ 2 / c) * √(32 * c⁻¹ / Real.pi)
  refine ⟨c*δ,mul_pos hc hδ,C,by dsimp [C]; positivity,γ,by dsimp [γ]; positivity,?_⟩
  intro u Ω hΩ hu huψ z₀ a b ha hAnn huK hCR hArea r₁ r₂ hr₁ hr₂ x hx y hy
  let S := interiorNeckAnnulus z₀ a b
  let f := ψ ∘ u
  have hS : IsCompact S := isCompact_setOf_le_norm_sub_le z₀ a b
  obtain ⟨hf,hTransport⟩ := lagrangianBoundaryChart_transport form J ψ hΩ.uniqueDiffOn hu huψ
    (fun q hq ↦ by simpa only [mfderivWithin_of_mem_nhds (hΩ.mem_nhds hq)] using hCR q hq)
  have hN (q : ℂ) (hq : q ∈ S) : Ω ∈ 𝓝 q := hΩ.mem_nhds (hAnn hq)
  have hF (q : ℂ) (hq : q ∈ S) : ContDiffAt ℝ 3 f q := hf.contDiffAt (hN q hq)
  have hEq (q : ℂ) (hq : q ∈ S) : fderiv ℝ f q Complex.I = J' (f q) (fderiv ℝ f q 1) := by
    simpa only [f,J',Function.comp_apply,fderivWithin_of_mem_nhds (hN q hq)] using
      (hTransport q (hAnn hq)).1
  have hTame (q : ℂ) (hq : q ∈ S) (v : V) : c * ‖v‖ ^ 2 ≤ ω₀ v (J' (f q) v) := by
    have h := (hco (f q) (huK hq) v).1
    rwa [hDarboux (f q) (hKW (huK hq))] at h
  have hDensity (q : ℂ) (hq : q ∈ S) :
      boundaryAreaDensity form u univ q = ω₀ (fderiv ℝ f q 1) (J' (f q) (fderiv ℝ f q 1)) := by
    have h := (hTransport q (hAnn hq)).2
    rw [fderivWithin_of_mem_nhds (hN q hq)] at h
    change boundaryAreaDensity form u Ω q =
      boundaryChartForm form ψ (f q) ![fderiv ℝ f q 1,fderiv ℝ f q Complex.I] at h
    rw [hDarboux (f q) (hKW (huK hq))] at h
    change boundaryAreaDensity form u Ω q = ω₀ (fderiv ℝ f q 1) (fderiv ℝ f q Complex.I) at h
    rw [hEq q hq] at h
    simpa only [boundaryAreaDensity,mfderivWithin_univ,mfderivWithin_of_mem_nhds (hN q hq)] using h
  have hIntArea : IntegrableOn (boundaryAreaDensity form u univ) S := by
    refine ContinuousOn.integrableOn_compact hS ?_
    refine ((StableExtraction.continuousOn_boundaryAreaDensity form hΩ.uniqueDiffOn
      (hu.of_le (by norm_num))).mono hAnn).congr ?_
    intro q hq
    rw [boundaryAreaDensity,boundaryAreaDensity,mfderivWithin_univ,mfderivWithin_of_mem_nhds (hN q hq)]
  have hIntDF : IntegrableOn (fun q ↦ ‖fderiv ℝ f q 1‖ ^ 2) S := by
    refine ContinuousOn.integrableOn_compact hS ?_
    exact ((hf.continuousOn_fderiv_of_isOpen hΩ (by norm_num)).clm_apply
      (continuousOn_const (c := (1 : ℂ)))).norm.pow 2 |>.mono hAnn
  let Earea := ∫ q in S, boundaryAreaDensity form u univ q
  let ED := ∫ q in S, ‖fderiv ℝ f q 1‖ ^ 2
  have hD : c * ED ≤ Earea := by
    rw [show ED = _ from rfl, ← integral_const_mul]
    exact setIntegral_mono_on (hIntDF.const_mul c) hIntArea hS.measurableSet
      (fun q hq ↦ (hTame q hq _).trans_eq (hDensity q hq).symm)
  have hD0 : 0 ≤ ED := integral_nonneg fun _ ↦ sq_nonneg _
  have hArea0 : 0 ≤ Earea := (mul_nonneg hc.le hD0).trans hD
  have hDδ : ED < δ := lt_of_mul_lt_mul_left (hD.trans_lt hArea) hc.le
  have hOsc := hneck (u := f) (c := c) (M := B) ha hc hF hEq hTame
    (fun q hq ↦ hJM _ (huK hq)) (fun q hq ↦ huK hq) hDδ hr₁ hr₂ x hx y hy
  have hb : 0 < b := by
    have hx' : r₁ ≤ ‖x-z₀‖ ∧ ‖x-z₀‖ ≤ r₂ := hx
    linarith
  have hr₁' : 0 < r₁ := by linarith
  have hr₂' : 0 ≤ r₂ := (norm_nonneg _).trans hx.2
  have hRight : 0 ≤ (2 * a / r₁) ^ γ + (3 * r₂ / (2 * b)) ^ γ := by positivity
  have hsqrt : √(32 * ED / Real.pi) ≤ √(32 * c⁻¹ / Real.pi) * √Earea := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 32 * c⁻¹ / Real.pi)]
    apply Real.sqrt_le_sqrt
    have h := (le_div_iff₀ hc).2 (by linarith only [hD] : ED * c ≤ Earea)
    rw [div_eq_mul_inv] at h
    calc
      32 * ED / Real.pi ≤ 32 * (Earea * c⁻¹) / Real.pi := by gcongr
      _ = 32 * c⁻¹ / Real.pi * Earea := by ring
  refine hOsc.trans ?_
  change (1+B) * (2*Real.pi + (1+B)^2/c) * √(32*ED/Real.pi) * _ ≤ C * √Earea * _
  rw [show C * √Earea = (1+B) * (2*Real.pi + (1+B)^2/c) *
    (√(32*c⁻¹/Real.pi) * √Earea) by dsimp [C]; ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsqrt (by positivity)) hRight

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_interior_darboux_neck_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_interior_darboux_neck_estimate
