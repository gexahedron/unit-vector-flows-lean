module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckComparableBounded
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckComparableFootprint
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckComparableNativeReadout
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.TameGraphWindow
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.OpenGraphWindow

/-! Actual comparable-scale, bounded-derivative continuation necks
produce nonconstant spheres. The charge, original graph jets, and both
removed attaching values come from precisely the same strict subsequence. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable ContinuationCentralSmallEnergy ContinuationCentralEquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000

variable {E H M W Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ,R2) I
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "L" => Complex.equivRealProdCLM
local notation "P" => ({0} : Set ℂ)ᶜ
local notation "aff" => StableExtraction.planeRescale

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- A literal holomorphic affine rescaling preserves the homogeneous
actual graph equation on its open preimage, with no artificial boundary
condition at the collapsed origin. -/
theorem comparable_graph_equation_affine
    {N : Type} [TopologicalSpace N] [ChartedSpace (ModelProd R2 H) N] [IsManifold IG ∞ N]
    {J : SmoothAlmostComplexStructure IG N} {w : ℂ → N} {U : Set ℂ} (hU : IsOpen U)
    (hw : ContMDiffOn IC IG ∞ w U)
    (hCR : ∀ z ∈ U, mfderiv IC IG w z Complex.I = J (w z) (mfderiv IC IG w z (1 : ℂ)))
    (c : ℂ) (d : ℝ) {z : ℂ} (hz : aff c d z ∈ U) :
    mfderiv IC IG (w ∘ aff c d) z Complex.I =
      J (w (aff c d z)) (mfderiv IC IG (w ∘ aff c d) z (1 : ℂ)) := by
  let a := aff c d
  have ha : Continuous a := by change Continuous (fun z : ℂ ↦ c+d • z); fun_prop
  have hO : IsOpen (a ⁻¹' U) := hU.preimage ha
  have hzO : z ∈ a ⁻¹' U := hz
  have hza : a z ∈ U := hz
  have hW := StableExtraction.cauchyRiemann_comp_complex (J := J) (hO.uniqueDiffOn z hzO)
    (show MapsTo a (a ⁻¹' U) U from fun _ hz ↦ hz)
    (StableExtraction.hasDerivAt_planeRescale c d z).differentiableAt
    (hw.mdifferentiableOn (by simp) _ hz) (by
      rw [mfderivWithin_of_mem_nhds (hU.mem_nhds hza)]
      exact hCR _ hza)
  simpa only [mfderivWithin_of_mem_nhds (hO.mem_nhds hzO), a, Function.comp_apply] using hW

/-- The full original continuation graphs at a genuine comparable scale
produce a nonconstant true sphere if their embedded gradients are
eventually locally bounded on the punctured plane. The charged moving
probe remains in a single compact footprint, with its literal mass. -/
theorem exists_native_comparable_sphere_if_locally_bounded
    (hω : form.IsSymplectic) (D : ContinuationData form)
    {i : M → Y} (hi : IsEmbedding i) (hiS : ContMDiff I 𝓘(ℝ,Y) ∞ i)
    {e : R2 × M → W} (he : IsEmbedding e) (hei : IsImmersion IG 𝓘(ℝ,W) ∞ e)
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    {v : ℕ → R2 → M} {V : ℕ → Set R2} (hV : ∀ n, IsOpen (V n))
    (hVA : ∀ n, V n ⊆ A) (hv : ∀ n, ContMDiffOn IR I ∞ (v n) (V n))
    (hvK : ∀ n, MapsTo (v n) (V n) K)
    (hEq : ∀ n z, z ∈ V n → LocalContinuationEquation D (v n) z)
    {c x : ℕ → ℂ} {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hRadius : ∀ n, ‖x n-c n‖ = d n)
    {p : R2} (hc : Tendsto c atTop (𝓝 (Complex.equivRealProdCLM.symm p))) (hd0 : Tendsto d atTop (𝓝 0))
    (hExhaust : ∀ T : Set ℂ, IsCompact T → T ⊆ P →
      ∀ᶠ n in atTop, MapsTo (L ∘ aff (c n) (d n)) T (V n))
    {g : ℕ → ℂ → ℝ} (hg : ∀ n, Integrable (g n)) (hg₀ : ∀ n z, 0 ≤ g n z)
    (hRead : ∀ n z, L z ∈ V n → g n z = localContinuationDensity D (v n) (L z))
    {B : ℝ} (hB : ∀ᶠ n in atTop, ∫ z, g n z ≤ B) {δ : ℝ} (hδ : 0 < δ)
    (hCharge : ∀ᶠ n in atTop, δ ≤ ∫ z in ball (x n) (d n/4), g n z)
    (hBound : ∀ T : Set ℂ, IsCompact T → T ⊆ P →
      ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ T,
        ‖fderiv ℝ (e ∘ (fixedPhysicalGraph (v n) ∘ L) ∘ aff (c n) (d n)) z‖ ≤ C) :
    ∃ (σ : ℕ → ℕ) (w : ℂ → R2 × M) (s : HolomorphicSphere (D.complexStructure.freezeSmooth p)),
      StrictMono σ ∧ ContMDiffOn IC IG ∞ w P ∧
      (∀ z ∈ P, s.val (z : OnePoint ℂ) = (w z).2) ∧ (∃ z y, s.val z ≠ s.val y) ∧
      δ ≤ s.area form ∧ s.area form ≤ B ∧
      Tendsto (Prod.snd ∘ w) (𝓝[≠] (0 : ℂ)) (𝓝 (s.val (0 : ℂ))) ∧
      Tendsto (Prod.snd ∘ w) (cocompact ℂ) (𝓝 (s.val OnePoint.infty)) ∧
      (∀ z, s.val z ∈ K) ∧
      TendstoLocallyUniformlyOn
        (fun n ↦ e ∘ (fixedPhysicalGraph (v (σ n)) ∘ L) ∘ aff (c (σ n)) (d (σ n)))
        (e ∘ w) atTop P ∧
      (∀ q k, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDeriv ℝ k
          (extChartAt IG q ∘ (fixedPhysicalGraph (v (σ n)) ∘ L) ∘ aff (c (σ n)) (d (σ n))))
        (iteratedFDeriv ℝ k (extChartAt IG q ∘ w)) atTop (P ∩ w ⁻¹' (extChartAt IG q).source)) ∧
      TendstoLocallyUniformlyOn (fun n z ↦ (d (σ n))^2 * g (σ n) (aff (c (σ n)) (d (σ n)) z))
        (boundaryAreaDensity form (Prod.snd ∘ w) univ) atTop P := by
  let J := continuationPhysicalGraphACS hω.2 D
  let a (n : ℕ) := aff (c n) (d n)
  let Raw (n : ℕ) := (fixedPhysicalGraph (v n) ∘ L) ∘ a n
  let O (n : ℕ) := (L ∘ a n) ⁻¹' V n
  have hL : ContMDiff IC IR ∞ L := Complex.equivRealProdCLM.contDiff.contMDiff
  have hA' (n : ℕ) : ContDiff ℝ ∞ (a n) := by
    change ContDiff ℝ ∞ (fun z : ℂ ↦ c n+d n • z)
    fun_prop
  have hRaw (n : ℕ) : ContMDiffOn IC IG ∞ (Raw n) (O n) :=
    (contMDiff_id.contMDiffOn.prodMk (hv n)).comp
      (hL.comp (hA' n).contMDiff).contMDiffOn (fun _ hz ↦ hz)
  have hRawK (n : ℕ) : MapsTo (Raw n) (O n) (A ×ˢ K) :=
    fun z hz ↦ ⟨hVA n hz,hvK n hz⟩
  have hRawCR (n : ℕ) (z : ℂ) (hz : z ∈ O n) : mfderiv IC IG (Raw n) z Complex.I =
      J (Raw n z) (mfderiv IC IG (Raw n) z (1 : ℂ)) := by
    let N := L ⁻¹' V n
    have hN : IsOpen N := (hV n).preimage Complex.equivRealProdCLM.continuous
    have hS : ContMDiffOn IC IG ∞ (fixedPhysicalGraph (v n) ∘ L) N :=
      (contMDiff_id.contMDiffOn.prodMk (hv n)).comp hL.contMDiffOn (fun _ hz ↦ hz)
    refine comparable_graph_equation_affine hN hS ?_ (c n) (d n) hz
    intro y hy
    have hd := ((hv n).contMDiffAt ((hV n).mem_nhds hy)).mdifferentiableAt (by simp)
    exact complexify_graph_CR (mdifferentiableAt_id.prodMk hd)
      (local_physical_graph_equation hω.2 hd (hEq n _ hy))
  obtain ⟨σ,w,hσ,hw,hwCR,hVal,_,hJet,hwK⟩ :=
    exists_smooth_punctured_graph_limit_of_local_derivative_bounds J he hei (hA.prod hK)
      hExhaust hRaw hRawK hRawCR hBound
  let Q := interiorNeckAnnulus (0 : ℂ) (1/2) (3/2)
  have hQ : IsCompact Q := isCompact_setOf_le_norm_sub_le _ _ _
  have hQP : Q ⊆ P := by
    intro z hz hc
    have h := hz.1
    rw [Set.mem_singleton_iff.1 hc,sub_self,norm_zero] at h
    norm_num at h
  have hCharge' : ∀ᶠ n in atTop,
      δ ≤ ∫ z in Q, (d (σ n))^2 * g (σ n) (aff (c (σ n)) (d (σ n)) z) :=
    (hσ.tendsto_atTop.eventually hCharge).mono fun n hn ↦ hn.trans
      (interior_neck_probe_mass_le_fixed_window (hd (σ n)) (hRadius (σ n)) (hg (σ n)) (hg₀ (σ n)))
  obtain ⟨s,hs,hsN,hsB,hsB',hsIn,hsOut,hsK,hDensity⟩ :=
    exists_native_comparable_sphere_of_physical_graph_jets hω D hi hiS he hK
      (v := v ∘ σ) (c := c ∘ σ) (d := d ∘ σ) (g := g ∘ σ)
      (fun n ↦ hd (σ n)) (hc.comp hσ.tendsto_atTop) (hd0.comp hσ.tendsto_atTop)
      (fun n ↦ hg (σ n)) (fun n ↦ hg₀ (σ n)) (hσ.tendsto_atTop.eventually hB)
      (fun T hT hTP ↦ (hσ.tendsto_atTop.eventually (hExhaust T hT hTP)).mono fun n hn z hz ↦
        ⟨((hv (σ n)).contMDiffAt ((hV (σ n)).mem_nhds (hn hz))).mdifferentiableAt (by simp),
          hEq (σ n) _ (hn hz),hRead (σ n) _ (hn hz)⟩)
      hw (fun _ hz ↦ (hwK hz).2) hwCR hVal (fun q ↦ hJet q 1) hQ hQP hδ hCharge'
  exact ⟨σ,w,s,hσ,hw,hs,hsN,hsB,hsB',hsIn,hsOut,hsK,hVal,hJet,hDensity⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_native_comparable_sphere_if_locally_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_native_comparable_sphere_if_locally_bounded
