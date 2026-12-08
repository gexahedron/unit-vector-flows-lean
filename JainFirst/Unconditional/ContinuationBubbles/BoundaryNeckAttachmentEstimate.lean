module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckAttachmentChart
public import JainFirst.Pairwise.TrineHeightCriticalNeckEstimate
public import JainFirst.StableExtraction2Area
import all JainFirst.CompactnessG3cBoundaryRemoval
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-! A genuinely chart-confined part of the original homogeneous boundary
graph has quantitative half-annulus oscillation. The power decay, with two
collar factors, is needed for the attachment limit. Its energy is the
actual graph-form area, not a substituted constant form. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Module Set TauCeti Topology
open scoped ContDiff Manifold Topology RealInnerProductSpace

namespace JainFirst.Unconditional.ContinuationBubbles

open StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7500000
set_option synthInstance.maxHeartbeats 400000

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "Ic" => 𝓘(ℝ,ℂ)
local notation "HP" => boundaryHalfPlane

/-- The closed original half-annulus with center on its real edge. -/
def boundaryNeckHalfAnnulus (z₀ : ℂ) (a b : ℝ) : Set ℂ :=
  {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}

private theorem isCompact_boundaryNeckHalfAnnulus (z₀ : ℂ) (a b : ℝ) :
    IsCompact (boundaryNeckHalfAnnulus z₀ a b) := by
  have hnorm : Continuous fun z : ℂ ↦ ‖z-z₀‖ := by fun_prop
  exact (isCompact_closedBall z₀ b).of_isClosed_subset
    ((isClosed_le continuous_const continuous_im).inter
      ((isClosed_le continuous_const hnorm).inter (isClosed_le hnorm continuous_const)))
    (fun z hz ↦ mem_closedBall_iff_norm.2 hz.2.2)

omit [FiniteDimensional ℝ E] in
/-- Power-decay estimate for the actual neck on a justified small adapted
chart. The two points may lie on the genuine real boundary. The constants
are uniform as the conformal length of the half-annulus grows. -/
theorem exists_boundary_neck_power_estimate
    (hT : form.Tames J) {n : ℕ}
    (ψ : PartialDiffeomorph I 𝓘(ℝ,BoundaryCoordinates n) M (BoundaryCoordinates n) ∞)
    {K : Set (BoundaryCoordinates n)} (hK : IsCompact K) (hKW : K ⊆ ψ.target)
    (hStd : ∀ z ∈ ψ.target ∩ (boundaryPlane n : Set (BoundaryCoordinates n)),
      J.chartPushforward ψ.toOpenPartialHomeomorph z = boundaryStandardComplex n)
    (hStdTame : ∀ z ∈ K, ∀ v,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ stripEndSymplecticForm n v
        (J.chartPushforward ψ.toOpenPartialHomeomorph z v)) :
    ∃ δ > 0, ∃ C > 0, ∃ (γ : ℝ), 0 < γ ∧
      ∀ {u : ℂ → M} {O : Set ℂ} {z₀ : ℂ} {a b : ℝ},
        IsOpen O →
        ContMDiffOn Ic I 3 u (HP ∩ O) → MapsTo u (HP ∩ O) ψ.source →
        0 < a → z₀.im = 0 →
        boundaryNeckHalfAnnulus z₀ a b ⊆ O →
        MapsTo (ψ ∘ u) (boundaryNeckHalfAnnulus z₀ a b) K →
        (∀ z ∈ O, z.im = 0 → ψ (u z) ∈ boundaryPlane n) →
        (∀ z ∈ HP ∩ O, mfderivWithin Ic I u HP z Complex.I =
          J (u z) (mfderivWithin Ic I u HP z (1 : ℂ))) →
        (∫ z in boundaryNeckHalfAnnulus z₀ a b, boundaryAreaDensity form u HP z) < δ →
        ∀ {r₁ r₂ : ℝ}, 2*a ≤ r₁ → 3*r₂ ≤ 2*b →
        ∀ x ∈ boundaryNeckHalfAnnulus z₀ r₁ r₂, ∀ y ∈ boundaryNeckHalfAnnulus z₀ r₁ r₂,
          ‖ψ (u x) - ψ (u y)‖ ≤ C *
            √(∫ z in boundaryNeckHalfAnnulus z₀ a b, boundaryAreaDensity form u HP z) *
            ((2 * a / r₁) ^ γ + (3 * r₂ / (2 * b)) ^ γ) := by
  let V := BoundaryCoordinates n
  let J' := J.chartPushforward ψ.toOpenPartialHomeomorph
  let ω₀ := stripEndSymplecticForm n
  have hJ' : ContDiffOn ℝ ∞ J' ψ.target :=
    J.contDiffOn_chartPushforward ψ.contMDiffOn ψ.symm.contMDiffOn
  have hJsq (y : V) (hy : y ∈ K) (v : V) : J' y (J' y v) = -v := by
    simpa only [SmoothAlmostComplexStructure.toContMDiff_chartPushforward] using
      (J.toContMDiff ⊤).chartPushforward_apply_chartPushforward_apply ψ.toOpenPartialHomeomorph
        (hKW hy) (ψ.mdifferentiableAt (by simp) (ψ.map_target (hKW hy)))
        (ψ.symm.mdifferentiableAt (by simp) (hKW hy)) v
  have hJorth (y : V) (hy : y ∈ (boundaryPlane n : Set V) ∩ ψ.target)
      (v : V) (hv : v ∈ boundaryPlane n) (w : V) (hw : w ∈ boundaryPlane n) :
      inner ℝ v (J' y w) = 0 := by
    change inner ℝ v (J.chartPushforward ψ.toOpenPartialHomeomorph y w) = 0
    rw [hStd y ⟨hy.2,hy.1⟩]
    exact inner_boundaryStandardComplex hv hw
  have hIsot (v : V) (hv : v ∈ boundaryPlane n) (w : V) (hw : w ∈ boundaryPlane n) :
      ω₀ v w = 0 := by
    change stripEndSymplecticForm n v w = 0
    rw [stripEndSymplecticForm_eq_neg_inner,inner_boundaryStandardComplex hv hw,neg_zero]
  obtain ⟨c,_,hc,_,hco⟩ := exists_boundaryChart_energy_bounds hT ψ hK hKW
  obtain ⟨B₀,hB₀⟩ := hK.exists_bound_of_continuousOn (hJ'.continuousOn.mono hKW)
  let B := max B₀ 1
  have hB : 0 ≤ B := zero_le_one.trans (le_max_right _ _)
  have hJM (y : V) (hy : y ∈ K) : ‖J' y‖ ≤ B := (hB₀ y hy).trans (le_max_left _ _)
  obtain ⟨δ,hδ,hNeck⟩ := exists_uniform_halfAnnulus_oscillation_of_tendstoContDiffAt
    (J := fun _ ↦ J') (L := boundaryPlane n) ψ.open_target
    (fun _ ↦ hJ'.of_le (by simp)) hK hKW
    (fun x hx ↦ ((hJ'.contDiffAt (ψ.open_target.mem_nhds (hKW hx))).of_le
      (by simp : (2 : ℕ∞ω) ≤ ∞)).tendstoContDiffAt_const)
    (fun _ ↦ hJsq) (fun _ ↦ hJorth)
  let γ := (1 / 2 : ℝ) / boundaryPunctureEnergyConstant ω₀ B
  have hγ : 0 < γ := div_pos (by positivity) (boundaryPunctureEnergyConstant_pos hB)
  let C := (1 + B) * (Real.pi + 1 / γ) * √(2048 / (c * Real.pi))
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨c*δ,mul_pos hc hδ,C,hC,γ,hγ,?_⟩
  intro u O z₀ a b hO hu huψ ha hz₀ hAnn huK hTrace hCR hArea r₁ r₂ hr₁ hr₂ x hx y hy
  let S := boundaryNeckHalfAnnulus z₀ a b
  let f := ψ ∘ u
  have hS : IsCompact S := isCompact_boundaryNeckHalfAnnulus z₀ a b
  have hSU : S ⊆ HP ∩ O := fun z hz ↦ ⟨hz.1,hAnn hz⟩
  have hP : UniqueDiffOn ℝ HP := uniqueDiffOn_setOfPred_le_im 0
  have hU : UniqueDiffOn ℝ (HP ∩ O) := hP.inter hO
  obtain ⟨hf,hTransport⟩ := lagrangianBoundaryChart_transport form J ψ hU hu huψ
    (fun q hq ↦ by simpa only [mfderivWithin_inter (hO.mem_nhds hq.2)] using hCR q hq)
  have hEq (q : ℂ) (hq : q ∈ S) :
      fderivWithin ℝ f HP q Complex.I = J' (f q) (fderivWithin ℝ f HP q 1) := by
    simpa only [f,J',Function.comp_apply,fderivWithin_inter (hO.mem_nhds (hAnn hq))] using
      (hTransport q (hSU hq)).1
  have hDensity (q : ℂ) (hq : q ∈ S) :
      boundaryAreaDensity form u HP q =
        boundaryChartForm form ψ (f q) ![fderivWithin ℝ f HP q 1,
          J' (f q) (fderivWithin ℝ f HP q 1)] := by
    have h := (hTransport q (hSU hq)).2
    simp only [boundaryAreaDensity,mfderivWithin_inter (hO.mem_nhds (hAnn hq)),
      fderivWithin_inter (hO.mem_nhds (hAnn hq))] at h
    rw [hEq q hq] at h
    exact h
  have hIntArea : IntegrableOn (boundaryAreaDensity form u HP) S := by
    refine ContinuousOn.integrableOn_compact hS ?_
    refine ((StableExtraction.continuousOn_boundaryAreaDensity form hU
      (hu.of_le (by norm_num))).mono hSU).congr ?_
    intro q hq
    simp only [boundaryAreaDensity,mfderivWithin_inter (hO.mem_nhds (hAnn hq))]
  have hIntDF : IntegrableOn (fun q ↦ ‖fderivWithin ℝ f HP q 1‖ ^ 2) S := by
    have hcont := ((hf.continuousOn_fderivWithin hU (by norm_num)).clm_apply
      (continuousOn_const (c := (1 : ℂ)))).norm.pow 2
    refine ContinuousOn.integrableOn_compact hS ((hcont.mono hSU).congr ?_)
    intro q hq
    change ‖fderivWithin ℝ f HP q (1 : ℂ)‖^2 = ‖fderivWithin ℝ f (HP ∩ O) q (1 : ℂ)‖^2
    rw [fderivWithin_inter (hO.mem_nhds (hAnn hq))]
  let EA := ∫ q in S, boundaryAreaDensity form u HP q
  let ED := ∫ q in S, ‖fderivWithin ℝ f HP q 1‖ ^ 2
  have hD : c * ED ≤ EA := by
    rw [show ED = _ from rfl, ← integral_const_mul]
    exact setIntegral_mono_on (hIntDF.const_mul c) hIntArea hS.measurableSet
      (fun q hq ↦ ((hco (f q) (huK hq) _).1).trans_eq (hDensity q hq).symm)
  have hD0 : 0 ≤ ED := integral_nonneg fun _ ↦ sq_nonneg _
  have hArea0 : 0 ≤ EA := (mul_nonneg hc.le hD0).trans hD
  have hED : ED < δ := lt_of_mul_lt_mul_left (hD.trans_lt hArea) hc.le
  have hEDle : ED ≤ c⁻¹ * EA := by
    rw [inv_mul_eq_div,le_div_iff₀ hc,mul_comm]
    exact hD
  have hBnd := @hNeck OnePoint.infty f ω₀ O z₀ a b (1 / 2 : ℝ) B
    ha (by norm_num : 0 < (1 / 2 : ℝ)) hz₀ hO hAnn hf hEq
    (fun q hq ↦ hStdTame (f q) (huK hq)) (fun q hq ↦ hJM (f q) (huK hq))
    hIsot hTrace huK hED r₁ r₂ hr₁ hr₂ x hx y hy
  have hx₁ : 0 < r₁ := by linarith
  have hb : 0 < b := by linarith [hx.2.1,hx.2.2]
  have hr₂ : 0 < r₂ := hx₁.trans_le (hx.2.1.trans hx.2.2)
  have hPowers : 0 ≤ (2*a/r₁)^γ + (3*r₂/(2*b))^γ :=
    add_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
  change ‖f x - f y‖ ≤ C * √EA * ((2*a/r₁)^γ + (3*r₂/(2*b))^γ)
  change ‖f x - f y‖ ≤ (1+B) * (Real.pi+1/γ) * √(2048*ED/Real.pi) *
    ((2*a/r₁)^γ + (3*r₂/(2*b))^γ) at hBnd
  refine hBnd.trans ?_
  have hSqrt : √(2048 * ED / Real.pi) ≤ √(2048 / (c * Real.pi)) * √EA := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2048 / (c * Real.pi))]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ 2048 * (c⁻¹ * EA) / Real.pi := by gcongr
      _ = _ := by ring
  dsimp only [C]
  calc
    _ ≤ (1+B) * (Real.pi+1/γ) * (√(2048 / (c * Real.pi)) * √EA) *
        ((2*a/r₁)^γ + (3*r₂/(2*b))^γ) := by
      apply mul_le_mul_of_nonneg_right _ hPowers
      exact mul_le_mul_of_nonneg_left hSqrt (by positivity)
    _ = _ := by ring

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_boundary_neck_power_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_boundary_neck_power_estimate
