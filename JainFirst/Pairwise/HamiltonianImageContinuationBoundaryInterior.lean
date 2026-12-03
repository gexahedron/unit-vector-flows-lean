module

public import JainFirst.Pairwise.HamiltonianImageContinuationBoundaryGraph
public import JainFirst.Pairwise.HamiltonianImageContinuationBoundaryCompactness

/-!
# Interior C¹ readback for actual closed-edge continuation limits

The autonomous graph compactness theorem upgrades the extracted value
limit on each positive-side interior window. The original source component
then freezes to the attaching point, so the exact limit equation on the
target is the unperturbed equation for the native frozen structure. No
derivative convergence on the real axis is asserted here.
-/

@[expose] public noncomputable section

open Complex ContinuousLinearMap Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

open JainFirst.Unconditional.Extraction.SmallEnergy (upperHalf)

local notation "R2" => ℝ × ℝ
local notation "P" => 𝓘(ℝ, R2)
local notation "r2" => Complex.equivRealProdCLM

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {form : SmoothTwoForm 𝓘(ℝ, E) M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "Iₑ" => 𝓘(ℝ, E)
local notation "G" => WithLp 2 (ℂ × E)

/-- On a positive-side chart window, local gradient controls and the value
limit of genuine rescaled continuation strips imply C¹ convergence and the
native frozen equation. The source-dependent coefficients are encoded in a
fixed autonomous chart graph, not identified with a single ordinary datum. -/
theorem continuationBoundaryChart_C1_on_positive_window
    (hω : form.IsNondegenerate) (u : ℕ → ContinuationStrip D lower upper input output)
    (a : M) (side : Bool) {s ε : ℕ → ℝ} {s₀ : ℝ} (hs₀ : Tendsto s atTop (𝓝 s₀))
    (hε : ∀ n, 0 < ε n) (hεsmall : ∀ n, ε n ≤ 1) (hε₀ : Tendsto ε atTop (𝓝 0))
    {Ω : Set R2} (hΩ : IsOpen Ω) (hpos : Ω ⊆ {z : R2 | 0 < z.2})
    (hstrip : ∀ n, MapsTo (continuationBoundaryParam side (s n) (ε n)) Ω closedStrip)
    (hchart : ∀ n, MapsTo (stripMap (u n).map ∘ continuationBoundaryParam side (s n) (ε n))
      Ω (extChartAt Iₑ a).source)
    (hbd : ∀ K, IsCompact K → K ⊆ Ω → ∃ B, ∀ n, ∀ z ∈ K,
      ε n * ‖fderivWithin ℝ (extChartAt Iₑ a ∘ stripMap (u n).map) closedStrip
        (continuationBoundaryParam side (s n) (ε n) z)‖ ≤ B)
    {v : R2 → E} (hv : MapsTo v Ω (extChartAt Iₑ a).target)
    (hlim : ∀ z ∈ Ω, Tendsto (fun n ↦ extChartAt Iₑ a
      (stripMap (u n).map (continuationBoundaryParam side (s n) (ε n) z))) atTop (𝓝 (v z))) :
    ContDiffOn ℝ 1 v Ω ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ
        (extChartAt Iₑ a ∘ stripMap (u n).map ∘ continuationBoundaryParam side (s n) (ε n)))
        (fderiv ℝ v) atTop Ω ∧
      ∀ z ∈ Ω, fderiv ℝ v z (0, 1) =
        TauCeti.Floer.almostComplexInChartAt Iₑ a D.targetStructure
          (continuationBoundaryCenter side s₀, v z) (fderiv ℝ v z (1, 0)) := by
  let A (n : ℕ) := continuationBoundaryParam side (s n) (ε n)
  let e (n : ℕ) := continuationBoundaryScale side (ε n)
  let χ := extChartAt Iₑ a
  let f (n : ℕ) := χ ∘ stripMap (u n).map ∘ A n
  let RA := (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ E).symm
  let T := RA.symm.toContinuousLinearMap
  let π := (ContinuousLinearMap.snd ℝ ℂ E).comp T
  let g (n : ℕ) := (u n).boundaryParam_chartGraph a side (s n) (ε n)
  let c₀ := continuationBoundaryCenter side s₀
  let g₀ (z : R2) : G := WithLp.toLp 2 ((r2).symm c₀, v z)
  let W : Set (R2 × G) := univ ×ˢ (WithLp.ofLp ⁻¹' (univ ×ˢ (chartAt E a).target))
  have hposH : Ω ⊆ upperHalf := by
    intro z hz
    change 0 ≤ z.2
    exact (show 0 < z.2 from hpos hz).le
  have hsΩ : upperHalf ∩ Ω = Ω := inter_eq_right.mpr hposH
  have hsh (n : ℕ) : MapsTo (A n) (upperHalf ∩ Ω) closedStrip := by
    rw [hsΩ]; exact hstrip n
  have hch (n : ℕ) : MapsTo (stripMap (u n).map ∘ A n) (upperHalf ∩ Ω) χ.source := by
    rw [hsΩ]; exact hchart n
  have hH (z : R2) (hz : z ∈ Ω) : upperHalf ∈ 𝓝 z := by
    refine mem_of_superset ((isOpen_lt continuous_const continuous_snd).mem_nhds (hpos hz)) ?_
    intro w hw
    change 0 ≤ w.2
    exact (show 0 < w.2 from hw).le
  have hsmA (n : ℕ) : ContDiff ℝ ∞ (A n) := by
    change ContDiff ℝ ∞ (fun w : R2 ↦ continuationBoundaryCenter side (s n) + e n • w)
    fun_prop
  have hsm (n : ℕ) : ContMDiffOn P Iₑ ∞ (stripMap (u n).map ∘ A n) Ω :=
    (u n).smooth.comp (hsmA n).contMDiff.contMDiffOn (hstrip n)
  have hf (n : ℕ) : ContDiffOn ℝ ∞ (f n) Ω :=
    ((contMDiffOn_extChartAt (x := a)).comp (hsm n)
      (fun z hz ↦ by rw [← extChartAt_source Iₑ]; exact hchart n hz)).contDiffOn
  have hg (n : ℕ) : ContDiffOn ℝ ∞ (g n) Ω :=
    RA.contDiff.comp_contDiffOn (((r2).symm.contDiff.comp (hsmA n)).contDiffOn.prodMk (hf n))
  have hW : IsOpen W :=
    isOpen_univ.prod ((isOpen_univ.prod (chartAt E a).open_target).preimage T.continuous)
  have hJ : ContDiffOn ℝ 1 (fun q : R2 × G ↦ D.chartGraphEnd a q.2) W :=
    ((D.contDiffOn_chartGraphEnd hω a).of_le (by simp)).comp contDiffOn_snd
      (fun _ hz ↦ hz.2)
  have hg₀W (z : R2) (hz : z ∈ Ω) : (z, g₀ z) ∈ W :=
    ⟨mem_univ _, mem_univ _, by simpa [g₀] using hv hz⟩
  have hsq (n : ℕ) (z : R2) (hz : z ∈ Ω) (w : G) :
      D.chartGraphEnd a (g n z) (D.chartGraphEnd a (g n z) w) = -w :=
    D.chartGraphEnd_square a (q := g n z) (χ.map_source (hchart n hz)) w
  have heq (n : ℕ) (z : R2) (hz : z ∈ Ω) :
      fderiv ℝ (g n) z (0, 1) = D.chartGraphEnd a (g n z) (fderiv ℝ (g n) z (1, 0)) := by
    have hh := (u n).boundaryParam_chartGraph_equationWithin hω a side (s n) (ε n)
      hΩ (hsh n) (hch n) ⟨hposH hz, hz⟩
    simpa only [g, fderivWithin_of_mem_nhds (hH z hz)] using hh
  have heSmall (n : ℕ) : ‖e n • ContinuousLinearMap.id ℝ R2‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, show |e n| = |ε n| from abs_continuationBoundaryScale _ _,
      abs_of_pos (hε n)]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (hε n).le).trans
      (by simpa using hεsmall n)
  have hgrad (K : Set R2) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
      ∃ B, ∀ n, ∀ z ∈ K, ‖fderiv ℝ (g n) z‖ ≤ B := by
    obtain ⟨B, hB⟩ := hbd K hK hKΩ
    refine ⟨‖RA.toContinuousLinearMap‖ *
      max ‖(r2).symm.toContinuousLinearMap‖ B, fun n z hz ↦ ?_⟩
    have hz' : z ∈ upperHalf ∩ Ω := ⟨hposH (hKΩ hz), hKΩ hz⟩
    have hf' : ‖fderivWithin ℝ (f n) upperHalf z‖ ≤ B := by
      have hh := (u n).boundaryParam_chart_derivative a side (s n) (ε n)
        hΩ (hsh n) (hch n) hz'
      change fderivWithin ℝ (f n) upperHalf z = e n •
        fderivWithin ℝ (χ ∘ stripMap (u n).map) closedStrip (A n z) at hh
      rw [hh, norm_smul, Real.norm_eq_abs,
        show |e n| = |ε n| from abs_continuationBoundaryScale _ _, abs_of_pos (hε n)]
      exact hB n z hz
    have he := (u n).boundaryParam_chartGraph_derivativeWithin a side (s n) (ε n)
      hΩ (hsh n) (hch n) hz'
    change fderivWithin ℝ (g n) upperHalf z =
      RA.toContinuousLinearMap.comp
        (((r2).symm.toContinuousLinearMap.comp (e n • ContinuousLinearMap.id ℝ R2)).prod
          (fderivWithin ℝ (f n) upperHalf z)) at he
    rw [← fderivWithin_of_mem_nhds (hH z (hKΩ hz)), he]
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [ContinuousLinearMap.opNorm_prod]
    refine max_le_max ?_ hf'
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (heSmall n) (norm_nonneg _))
  have he₀ : Tendsto e atTop (𝓝 0) := by
    cases side
    · exact hε₀
    · simpa only [e, continuationBoundaryScale, ↓reduceIte, neg_zero] using hε₀.neg
  have hc : Tendsto (fun n ↦ continuationBoundaryCenter side (s n)) atTop (𝓝 c₀) :=
    hs₀.prodMk_nhds tendsto_const_nhds
  have hbase (z : R2) : Tendsto (fun n ↦ A n z) atTop (𝓝 c₀) := by
    simpa only [A, continuationBoundaryParam, zero_smul, add_zero] using
      hc.add (he₀.smul tendsto_const_nhds)
  have hlimG (z : R2) (hz : z ∈ Ω) : Tendsto (fun n ↦ g n z) atTop (𝓝 (g₀ z)) := by
    have hb := ((r2).symm.continuous.tendsto _).comp (hbase z)
    exact (RA.continuous.tendsto _).comp (hb.prodMk_nhds (hlim z hz))
  obtain ⟨hvg, hDg, hlimEq⟩ :=
    tendstoLocallyUniformlyOn_fderiv_of_floerRealCoefficients
      (J := fun q : R2 × G ↦ D.chartGraphEnd a q.2) (X := fun _ ↦ 0)
      hW hJ contDiffOn_const hΩ hg₀W hg hsq
      (fun n z hz ↦ by simpa only [zero_apply, sub_zero] using heq n z hz) hgrad hlimG
  have hvsm : ContDiffOn ℝ 1 v Ω :=
    π.contDiff.comp_contDiffOn hvg
  have hv_deriv (z : R2) (hz : z ∈ Ω) :
      fderiv ℝ v z = π.comp (fderiv ℝ g₀ z) := by
    have h := (hvg.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
    exact (π.hasFDerivAt.comp z h.hasFDerivAt).fderiv
  have hf_deriv (n : ℕ) (z : R2) (hz : z ∈ Ω) :
      fderiv ℝ (f n) z = π.comp (fderiv ℝ (g n) z) := by
    have h := ((hg n).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
    exact (π.hasFDerivAt.comp z h.hasFDerivAt).fderiv
  have hD₁ : TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (f n)) (fderiv ℝ v) atTop Ω := by
    have hh := UniformContinuous.comp_tendstoLocallyUniformlyOn
      (ContinuousLinearMap.compL ℝ R2 G E π).uniformContinuous hDg
    apply (hh.congr fun n z hz ↦ (hf_deriv n z hz).symm).congr_right
    intro z hz
    exact (hv_deriv z hz).symm
  refine ⟨hvsm, hD₁, fun z hz ↦ ?_⟩
  have hdiff := (hvsm.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hdf0 (d : R2) : fderiv ℝ g₀ z d = WithLp.toLp 2 ((0 : ℂ), fderiv ℝ v z d) := by
    have hh := (hasFDerivAt_const ((r2).symm c₀) z).prodMk hdiff.hasFDerivAt
    have h := (RA.hasFDerivAt.comp z hh).fderiv
    have h' := DFunLike.congr_fun h d
    simpa [g₀, RA, Function.comp_def] using h'
  have he : fderiv ℝ g₀ z (0, 1) =
      D.chartGraphEnd a (g₀ z) (fderiv ℝ g₀ z (1, 0)) := by
    simpa only [zero_apply, sub_zero] using hlimEq z hz
  rw [hdf0, hdf0, D.chartGraphEnd_vertical a] at he
  simpa [g₀, c₀] using congrArg (fun q : G ↦ q.snd) he

end JainFirst.Floer
