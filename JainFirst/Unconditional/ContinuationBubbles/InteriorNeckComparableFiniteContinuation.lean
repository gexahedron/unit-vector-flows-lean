module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckComparableContinuation
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckComparableFiniteReadout
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckComparableFiniteBounds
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
local notation "aff" => StableExtraction.planeRescale

/-- The full original continuation graphs at a genuine comparable scale
produce a nonconstant true sphere if their embedded gradients are
eventually locally bounded on the punctured plane. The charged moving
probe remains in a single compact footprint, with its literal mass. -/
theorem exists_native_finite_comparable_sphere_if_locally_bounded
    (hω : form.IsSymplectic) (D : ContinuationData form) (F : Finset ℂ)
    {i : M → Y} (hi : IsEmbedding i) (hiS : ContMDiff I 𝓘(ℝ,Y) ∞ i)
    {e : R2 × M → W} (he : IsEmbedding e) (hei : IsImmersion IG 𝓘(ℝ,W) ∞ e)
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    {v : ℕ → R2 → M} {V : ℕ → Set R2} (hV : ∀ n, IsOpen (V n))
    (hVA : ∀ n, V n ⊆ A) (hv : ∀ n, ContMDiffOn IR I ∞ (v n) (V n))
    (hvK : ∀ n, MapsTo (v n) (V n) K)
    (hEq : ∀ n z, z ∈ V n → LocalContinuationEquation D (v n) z)
    {c : ℕ → ℂ} {d : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    {p : R2} (hc : Tendsto c atTop (𝓝 (Complex.equivRealProdCLM.symm p))) (hd0 : Tendsto d atTop (𝓝 0))
    (hExhaust : ∀ T : Set ℂ, IsCompact T → T ⊆ (F : Set ℂ)ᶜ →
      ∀ᶠ n in atTop, MapsTo (L ∘ aff (c n) (d n)) T (V n))
    {g : ℕ → ℂ → ℝ} (hg : ∀ n, Integrable (g n)) (hg₀ : ∀ n z, 0 ≤ g n z)
    (hRead : ∀ n z, L z ∈ V n → g n z = localContinuationDensity D (v n) (L z))
    {B : ℝ} (hB : ∀ᶠ n in atTop, ∫ z, g n z ≤ B) {δ : ℝ} (hδ : 0 < δ)
    {Q : Set ℂ} (hQ : IsCompact Q) (hQF : Q ⊆ (F : Set ℂ)ᶜ)
    (hCharge : ∀ᶠ n in atTop, δ ≤ ∫ z in Q, (d n)^2 * g n (aff (c n) (d n) z))
    (hBound : ∀ T : Set ℂ, IsCompact T → T ⊆ (F : Set ℂ)ᶜ →
      ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ T,
        ‖fderiv ℝ (e ∘ (fixedPhysicalGraph (v n) ∘ L) ∘ aff (c n) (d n)) z‖ ≤ C) :
    ∃ (σ : ℕ → ℕ) (w : ℂ → R2 × M) (s : HolomorphicSphere (D.complexStructure.freezeSmooth p)),
      StrictMono σ ∧ ContMDiffOn IC IG ∞ w (F : Set ℂ)ᶜ ∧
      (∀ z ∈ (F : Set ℂ)ᶜ, s.val (z : OnePoint ℂ) = (w z).2) ∧ (∃ z y, s.val z ≠ s.val y) ∧
      δ ≤ s.area form ∧ s.area form ≤ B ∧
      Tendsto (Prod.snd ∘ w) (cocompact ℂ) (𝓝 (s.val OnePoint.infty)) ∧
      (∀ z, s.val z ∈ K) ∧
      Integrable (boundaryAreaDensity form (fun z : ℂ ↦ s.val (z : OnePoint ℂ)) univ) ∧
      TendstoLocallyUniformlyOn
        (fun n ↦ e ∘ (fixedPhysicalGraph (v (σ n)) ∘ L) ∘ aff (c (σ n)) (d (σ n)))
        (e ∘ w) atTop (F : Set ℂ)ᶜ ∧
      (∀ q k, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDeriv ℝ k
          (extChartAt IG q ∘ (fixedPhysicalGraph (v (σ n)) ∘ L) ∘ aff (c (σ n)) (d (σ n))))
        (iteratedFDeriv ℝ k (extChartAt IG q ∘ w)) atTop ((F : Set ℂ)ᶜ ∩ w ⁻¹' (extChartAt IG q).source)) ∧
      TendstoLocallyUniformlyOn (fun n z ↦ (d (σ n))^2 * g (σ n) (aff (c (σ n)) (d (σ n)) z))
        (boundaryAreaDensity form (fun z : ℂ ↦ s.val (z : OnePoint ℂ)) univ) atTop (F : Set ℂ)ᶜ := by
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
    exists_smooth_open_graph_limit_of_local_derivative_bounds J F.finite_toSet.isClosed.isOpen_compl
      he hei (hA.prod hK)
      hExhaust hRaw hRawK hRawCR hBound
  obtain ⟨s,hs,hsN,hsB,hsB',hsOut,hsK,hsInt,hDensity⟩ :=
    exists_native_finite_comparable_sphere_of_physical_graph_jets hω D F hi hiS he hK
      (v := v ∘ σ) (c := c ∘ σ) (d := d ∘ σ) (g := g ∘ σ)
      (fun n ↦ hd (σ n)) (hc.comp hσ.tendsto_atTop) (hd0.comp hσ.tendsto_atTop)
      (fun n ↦ hg (σ n)) (fun n ↦ hg₀ (σ n)) (hσ.tendsto_atTop.eventually hB)
      (fun T hT hTP ↦ (hσ.tendsto_atTop.eventually (hExhaust T hT hTP)).mono fun n hn z hz ↦
        ⟨((hv (σ n)).contMDiffAt ((hV (σ n)).mem_nhds (hn hz))).mdifferentiableAt (by simp),
          hEq (σ n) _ (hn hz),hRead (σ n) _ (hn hz)⟩)
      hw (fun _ hz ↦ (hwK hz).2) hwCR hVal (fun q ↦ hJet q 1) hQ hQF hδ (hσ.tendsto_atTop.eventually hCharge)
  exact ⟨σ,w,s,hσ,hw,hs,hsN,hsB,hsB',hsOut,hsK,hsInt,hVal,hJet,hDensity⟩


end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_native_finite_comparable_sphere_if_locally_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_native_finite_comparable_sphere_if_locally_bounded
