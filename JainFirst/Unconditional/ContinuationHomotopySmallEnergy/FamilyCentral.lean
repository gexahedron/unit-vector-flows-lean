module

public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.CompactFamilyGradient
public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.UniformTame
public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.FamilyEnergy
public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.FamilyReadback
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.GraphEnergyMeasurable

import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff

/-!
# Uniform small energy for the original moving family

The compact parameter, source and physical carriers are fixed first. We
construct the graph taming coefficient, its holomorphic gradient estimate,
the comparison with the original continuation density, and the derivative
readback. The input curve need only solve the original member on the local
ball. This is the form needed for exact translated homotopy readings.
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationHomotopySmallEnergy

open Floer Floer.V4 _root_.JainFirst.Pairwise Pairwise.GraphTrace
  Pairwise.NativeCylindricalSelectedComparison Pairwise.NativeRelativeContinuation
  ContinuationCentralSmallEnergy ContinuationChordEnds Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  {F : Type} [Fintype F]
  {B₀ H₀ N₀ B₁ H₁ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

local notation "R2" => (ℝ × ℝ)
local notation "M" => CobordismFixedBoundaryAmbient (F → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel F))
local notation "Ib" => 𝓘(ℝ, R2)
local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, R2) I
local notation "Y" => ((ℂ × (Vec3 × Vec3)) × (F → Vec3))
local notation "ι" => cobordismFixedBoundary_fullAmbientInclusion F
local notation "ιg" => Prod.map (id : R2 → R2) (cobordismFixedBoundary_fullAmbientInclusion F)
local notation "form" => (nativeLiftedCollarForm.prod (sphereProductForm F))

/-- Uniform in the original compact family, with its actual local equation,
two physical labels, continuation density and ambient derivative. Every
uniform analytic bound in the conclusion is constructed in the proof. -/
theorem exists_uniform_family_central_gradient
    (κ : ℝ × R2 → ℝ) (hκ : ContDiff ℝ ∞ κ)
    (hf : (form).IsNondegenerate) (D : SmoothFamily form)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hf.IsLagrangianEmbedding I₀ j₀) (hj₁ : hf.IsLagrangianEmbedding I₁ j₁)
    (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
    {A : Set ℝ} (hA : IsCompact A) {S : Set R2} (hS : IsCompact S)
    {K : Set M} (hK : IsCompact K) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ a ∈ A, ∀ ⦃w : R2 → M⦄ ⦃z : R2⦄ ⦃r : ℝ⦄,
      z ∈ closedStrip → |z.1| ≤ 5 / 4 → 0 < r → r ≤ 1 / 4 →
      ContMDiffOn Ib I 3 w closedStrip →
      (∀ q ∈ ball z r, q ∈ openStrip → ContinuationEquationAt (D.data a) w q) →
      (∀ q ∈ ball z r, q.2 = 0 → w q ∈ planarGaugeMotion W (κ (a,q)) '' range j₀) →
      (∀ q ∈ ball z r, q.2 = 1 → w q ∈ range j₁) →
      (∀ q ∈ ball z r, q.2 = 1 → κ (a,q) = 0) →
      ball z r ∩ closedStrip ⊆ S → MapsTo w (ball z r ∩ closedStrip) K →
      IntegrableOn (continuationRawDensity (D.data a) w) (ball z r ∩ closedStrip) →
      r ^ 2 + ∫ q in ball z r ∩ closedStrip, continuationRawDensity (D.data a) w q < δ →
      r ^ 2 * ‖fderivWithin ℝ (ι ∘ w) closedStrip z‖ ^ 2 ≤
        C * (r ^ 2 + ∫ q in ball z r ∩ closedStrip, continuationRawDensity (D.data a) w q) := by
  let J := gaugedGraphFamily W κ hκ hf D
  let KG := parameterGraphCarrier W κ hκ A S K
  have hKG : IsCompact KG := parameterGraphCarrier_isCompact W κ hκ hA hS hK
  let AP : Set R2 := (fun a : ℝ ↦ (a,0)) '' A
  have hAP : IsCompact AP := hA.image (continuous_id.prodMk continuous_const)
  have hH (p : R2 × (R2 × M)) (v : TangentSpace Ig p.2) :
      (J.tangentEndomorphism p v).1 = (-v.1.2,v.1.1) :=
    parameterGaugedStructure_horizontal W κ hκ hf D p.1.1 p.2 v
  have hV (p : R2 × (R2 × M)) (_hp : p ∈ AP ×ˢ KG)
      (v : TangentSpace I p.2.2) (hv : v ≠ 0) :
      0 < (form).eval₂ p.2.2 v (J.tangentEndomorphism p (0,v)).2 :=
    parameterGaugedStructure_vertical_tame W κ hκ hf D p.1.1 p.2 v hv
  obtain ⟨Cbase,hCbase,hT⟩ := exists_uniform_graph_taming form J hH (hAP.prod hKG) hV
  let Ω := (graphPlaneForm Cbase hCbase.ne').prod form
  have hΩ : Ω.IsNondegenerate := (graphPlane_nondegenerate Cbase hCbase.ne').prod hf
  have hTame (a : ℝ) (ha : a ∈ A) (p : R2 × M) (hp : p ∈ KG)
      (v : TangentSpace Ig p) (hv : v ≠ 0) :
      0 < Ω.eval₂ p v (J.tangentEndomorphism ((a,0),p) v) :=
    hT ((a,0),p) ⟨⟨a,ha,rfl⟩,hp⟩ v hv
  let jG₀ := Prod.map (graphBoundaryLine 0) j₀
  let jG₁ := Prod.map (graphBoundaryLine 1) j₁
  have hG₀ : hΩ.IsLagrangianEmbedding (𝓘(ℝ).prod I₀) jG₀ :=
    graphProductLabel_isLagrangian Cbase hCbase.ne' 0 hf hj₀
  have hG₁ : hΩ.IsLagrangianEmbedding (𝓘(ℝ).prod I₁) jG₁ :=
    graphProductLabel_isLagrangian Cbase hCbase.ne' 1 hf hj₁
  have hig : ContMDiff Ig 𝓘(ℝ, R2 × Y) ∞ ιg :=
    (contMDiff_fst : ContMDiff Ig Ib ∞ (Prod.fst : R2 × M → R2)).prodMk_space
      ((ι).contMDiff.comp contMDiff_snd)
  obtain ⟨δg,hδg,Cg,hCg,hgrad⟩ := exists_compact_family_holomorphic_gradient hΩ
    (hig.of_le (by simp)) (IsEmbedding.id.prodMap (ι).isEmbedding) J hG₀ hG₁
    (graphProductLabel_closed 0 hc₀) (graphProductLabel_closed 1 hc₁) hA hKG hTame
  obtain ⟨CE,hCE,henergy⟩ := exists_uniform_family_graph_density_le W κ hκ hf D Ω hA hS hK
  obtain ⟨B,hB,hread⟩ := exists_uniform_parameter_readback W κ hκ hA hS hK
  let L := 1 + 4 * CE
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨δg / L,div_pos hδg hL,B ^ 2 * Cg * L,by positivity,?_⟩
  intro a ha w z r hz hsz hr hr4 hw he hLower hUpper hClock hball hConf hInt hsmall
  let T := ball z r ∩ closedStrip
  let v := parameterStraightenedGraph W κ hκ a w
  let g := Ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v
  let e := continuationRawDensity (D.data a) w
  have hzT : z ∈ T := ⟨mem_ball_self hr,hz⟩
  have hTmeas : MeasurableSet T := isOpen_ball.measurableSet.inter
    (isClosed_Icc.preimage continuous_snd).measurableSet
  have hwDiff (q : R2) (hq : q ∈ openStrip) : MDifferentiableAt Ib I w q :=
    (hw q ⟨hq.1.le,hq.2.le⟩).mdifferentiableWithinAt (by simp) |>.mdifferentiableAt
      (Filter.mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hq)
        (fun _ h ↦ ⟨h.1.le,h.2.le⟩))
  have hv : ContMDiffOn Ib Ig 3 v closedStrip := parameterStraightenedGraph_smooth W κ hκ a hw
  have hvConf : MapsTo v T KG := fun q hq ↦
    parameterStraightenedGraph_mem_carrier W κ hκ ha (hball hq) (hConf hq)
  have hvEq (q : R2) (hq : q ∈ ball z r) (hqo : q ∈ openStrip) :
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J.almostComplexStructureAt ((a,0),v q)) (mfderiv Ib Ig v q).toLinearMap := by
    have hEq := parameterStraightenedGraph_equation W κ hκ hf D a
      (hwDiff q hqo) (he q hq hqo)
    rw [isComplexLinearMap_stdComplexLine_iff] at hEq ⊢
    simp only [ContinuousLinearMap.coe_coe,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at hEq
    change mfderiv Ib Ig v q stdComplexLineImag =
      (gaugedGraphFamily W κ hκ hf D).tangentEndomorphism ((a,0),v q)
        (mfderiv Ib Ig v q stdComplexLineReal)
    rw [gaugedGraphFamily_apply]
    exact hEq
  have hvL (q : R2) (hq : q ∈ ball z r) (hq0 : q.2 = 0) : v q ∈ range jG₀ := by
    rw [graphProductLabel_range]
    exact parameterStraightenedGraph_lower W κ hκ a w hq0 (hLower q hq hq0)
  have hvR (q : R2) (hq : q ∈ ball z r) (hq1 : q.2 = 1) : v q ∈ range jG₁ := by
    rw [graphProductLabel_range]
    exact parameterStraightenedGraph_upper W κ hκ a w hq1 (hClock q hq hq1) (hUpper q hq hq1)
  have hbounds (q : R2) (hq : q ∈ ball z r ∩ openStrip) :
      0 ≤ g q ∧ g q ≤ CE * (1 + e q) := by
    have hqT : q ∈ T := ⟨hq.1,hq.2.1.le,hq.2.2.le⟩
    refine ⟨?_,henergy a ha w q (hwDiff q hq.2) (he q hq.1 hq.2) (hball hqT) (hConf hqT)⟩
    have hEq := hvEq q hq.1 hq.2
    rw [isComplexLinearMap_stdComplexLine_iff] at hEq
    change mfderiv Ib Ig v q stdComplexLineImag =
      J.tangentEndomorphism ((a,0),v q) (mfderiv Ib Ig v q stdComplexLineReal) at hEq
    change 0 ≤ Ω.floerEnergyDensity _ _ v q
    erw [SmoothTwoForm.floerEnergyDensity_zero, hEq]
    by_cases h : mfderiv Ib Ig v q stdComplexLineReal = 0
    · simp only [h, SmoothBundleForm.eval₂_zero_left, le_refl]
    · exact (hTame a ha (v q) (hvConf hqT) _ h).le
  have hgCont : ContinuousOn g (ball z r ∩ openStrip) := by
    have hO : IsOpen (ball z r ∩ openStrip) := isOpen_ball.inter (isOpen_Ioo.preimage continuous_snd)
    apply Ω.continuousOn_floerEnergyDensity hO ((hv.of_le (by norm_num)).mono
      (fun _ h ↦ ⟨h.2.1.le,h.2.2.le⟩))
    all_goals
      simp_rw [SmoothTwoForm.hamiltonianVectorField_const]
      exact ((contMDiff_zeroSection (IB := Ig) (n := ∞) ℝ (TangentSpace Ig)).continuous.comp continuous_snd).continuousOn
  have hgInt : IntegrableOn g T := graph_relative_energy_integrable hr hInt hgCont hbounds
  have hAE : ∀ᵐ q ∂volume.restrict T, q ∈ ball z r ∩ openStrip := by
    filter_upwards [ae_restrict_mem hTmeas,
      ae_restrict_of_ae (closedStrip_ae_le_openStrip (S := T) inter_subset_right)] with q hq hh
    exact ⟨hq.1,hh hq⟩
  have heNonneg : 0 ≤ᵐ[volume.restrict T] e := by
    filter_upwards [hAE] with q hq
    exact continuationRawDensity_nonneg (D.data a) (he q hq.1 hq.2)
  have hGE : g ≤ᵐ[volume.restrict T] fun q ↦ CE * (1 + e q) := by
    filter_upwards [hAE] with q hq
    exact (hbounds q hq).2
  have hmass := relative_graph_energy_integral_le hr hCE.le inter_subset_left hInt hgInt heNonneg hGE
  have hgs : r ^ 2 + ∫ q in T, g q < δg :=
    hmass.trans_lt (by
      have hh := (lt_div_iff₀ hL).1 hsmall
      simpa only [L,mul_comm] using hh)
  have hbound := hgrad a ha hz hsz hr hr4 hv hvEq hvL hvR hvConf hgInt hgs
  have hd := hread ha hw hz (hball hzT) (hConf hzT)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hd 2
  rw [mul_pow] at hsq
  calc
    r ^ 2 * ‖fderivWithin ℝ (ι ∘ w) closedStrip z‖ ^ 2 ≤
        B ^ 2 * (r ^ 2 * ‖fderivWithin ℝ (ιg ∘ v) closedStrip z‖ ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg r)]
    _ ≤ B ^ 2 * (Cg * (r ^ 2 + ∫ q in T, g q)) :=
      mul_le_mul_of_nonneg_left hbound (sq_nonneg B)
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass hCg) (sq_nonneg B)
      simpa only [L,mul_assoc] using hh

end JainFirst.Unconditional.ContinuationHomotopySmallEnergy
