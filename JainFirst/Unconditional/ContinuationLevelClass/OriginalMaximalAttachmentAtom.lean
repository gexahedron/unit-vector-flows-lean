module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualActualMixedSmallerTerminal
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualActualMixedSmallerNormalization
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMaximalAttachmentCoverage
import all JainFirst.StripCompactnessRescaling
import all JainFirst.StripBubble2Separation

/-! An original native atom at a stored attachment of an actual maximal packing forces a represented descendant at that exact point. Signed parent coordinates and the original packing clock are preserved. No modified-map equation or final class identity is assumed. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness StableExtraction ContinuationEndWindowPassage ContinuationCentralEquationPassage
  ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 800000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "Ic" => 𝓘(ℝ,ℂ)
local notation "Ir" => 𝓘(ℝ,R2)

section SignedNormalization

variable {E H M V W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "IG" => ModelWithCorners.prod Ir I

local notation "aff" => StableExtraction.planeRescale

/-- Hofer-normalize a true concentration in the original comparable
lens, without escaping that lens or replacing the physical gauge.
The eventual normalization is on the exact graph used by both the
interior and signed edge elliptic limits. -/
private theorem original_attachment_signed_hofer_normalization
    (u : ℕ → ContinuationStrip D lower upper input output) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (s : ℕ → ℝ) (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))
    {e : R2 × M → W} (he : ContMDiff IG 𝓘(ℝ,W) ∞ e)
    {q : R2} {c : ℕ → ℂ} {d : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 (LInv q)))
    (hd : ∀ n, d n ≠ 0) (hd₀ : Tendsto d atTop (𝓝 0))
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hBound : ∀ᶠ n in atTop, ∀ z ∈ L ⁻¹' ball q 1,
      let grad := ‖fderivWithin ℝ (e ∘ selectedWindowGaugedComplexGraph G u σ s n) complexStrip z‖
      selectedShiftedBubbleDensity u σ s n z ≤ C * (grad * (grad+B)))
    (site : ℂ) {η : ℝ} (hη : 0 < η)
    (hMass : ∀ r > 0, ∀ᶠ n in atTop, η ≤ ∫ z in ball site r,
      affineDensityPullback ((s n:ℂ)+c n) (d n) (continuationBubbleComplexDensity (u (σ n))) z) :
    ∃ (τ : ℕ → ℕ) (b : ℕ → ℂ) (ε R : ℕ → ℝ),
      StrictMono τ ∧ StrictMono (σ ∘ τ) ∧ (∀ n, b n ∈ complexStrip) ∧ (∀ n, 0 < ε n) ∧
      Tendsto b atTop (𝓝 (LInv q)) ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (b n-c (τ n))/(d (τ n):ℂ)) atTop (𝓝 site) ∧
      Tendsto (fun n ↦ ε n/|d (τ n)|) atTop (𝓝 0) ∧
      Tendsto R atTop atTop ∧ Tendsto (fun n ↦ ε n*R n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        let w := e ∘ selectedWindowGaugedComplexGraph G u σ s (τ n)
        ε n * ‖fderivWithin ℝ w complexStrip (b n)‖ = 1 ∧
          ∀ z ∈ complexStrip, dist (b n) z ≤ ε n*R n →
            ε n * ‖fderivWithin ℝ w complexStrip z‖ ≤ 2 := by
  let w (n : ℕ) := e ∘ selectedWindowGaugedComplexGraph G u σ s n
  let g (n : ℕ) (z : ℂ) := w n (z-(s n:ℂ))
  have hw (n : ℕ) : ContDiffOn ℝ ∞ (w n) complexStrip :=
    (he.comp_contMDiffOn (selectedWindowGaugedComplexGraph_smooth G u σ s n)).contDiffOn
  have hShift (n : ℕ) : MapsTo (fun z : ℂ ↦ z-(s n:ℂ)) complexStrip complexStrip := by
    intro z hz
    simpa only [StripCompactness.complexStrip,mem_ofPred_eq,Complex.sub_im,Complex.ofReal_im,sub_zero]
      using hz
  have hg (n : ℕ) : ContDiffOn ℝ ∞ (g n) complexStrip :=
    (hw n).comp (by fun_prop) (hShift n)
  have hShiftD (n : ℕ) {z : ℂ} (hz : z ∈ complexStrip) :
      fderivWithin ℝ (g n) complexStrip z =
        fderivWithin ℝ (w n) complexStrip (z-(s n:ℂ)) := by
    simpa only [g,Complex.ofReal_neg,← sub_eq_add_neg] using
      real_strip_clock_shift_fderivWithin ((hw n).differentiableOn (by simp)) (-s n) hz
  have hN : L ⁻¹' ball q 1 ∈ 𝓝 (LInv q) := by
    apply (isOpen_ball.preimage Complex.equivRealProdCLM.continuous).mem_nhds
    change L (LInv q) ∈ ball q 1
    rw [Complex.equivRealProdCLM.apply_symm_apply]
    exact mem_ball_self one_pos
  have hLocalAbs := compact_comparable_affine_eventually_maps hN hc
    (fun n ↦ abs_pos.mpr (hd n)) (by simpa only [abs_zero] using hd₀.abs)
    (isCompact_closedBall (0 : ℂ) (‖site‖+1))
  have hLocal : ∀ᶠ n in atTop,
      MapsTo (aff (c n) (d n)) (closedBall site 1) (L ⁻¹' ball q 1) := by
    filter_upwards [hLocalAbs] with n hn z hz
    have hzBound : ‖z‖ ≤ ‖site‖+1 := by
      have h := norm_add_le (z-site) site
      rw [sub_add_cancel] at h
      have hzDist := mem_closedBall.1 hz
      rw [dist_eq_norm] at hzDist
      linarith
    by_cases hpos : 0 < d n
    · have hZ : z ∈ closedBall (0 : ℂ) (‖site‖+1) := by
        simpa only [mem_closedBall,dist_zero_right] using hzBound
      simpa only [abs_of_pos hpos] using hn hZ
    · have hneg : d n < 0 := lt_of_le_of_ne (le_of_not_gt hpos) (hd n)
      have hZ : -z ∈ closedBall (0 : ℂ) (‖site‖+1) := by
        simpa only [mem_closedBall,dist_zero_right,norm_neg] using hzBound
      simpa only [StableExtraction.planeRescale,abs_of_neg hneg,
        neg_smul,smul_neg,neg_neg] using hn hZ
  have hBnd : ∀ᶠ n in atTop, ∀ z ∈ ball site 1,
      let x := aff ((s n:ℂ)+c n) (d n) z
      let Dg := ‖fderivWithin ℝ (g n) complexStrip x‖
      continuationBubbleComplexDensity (u (σ n)) x ≤ C*(Dg*(Dg+B)) := by
    filter_upwards [hLocal,hBound] with n hn hBd z hz
    let x := aff ((s n:ℂ)+c n) (d n) z
    let x' := aff (c n) (d n) z
    have hXX : x = x'+(s n:ℂ) := by dsimp [x,x',StableExtraction.planeRescale]; abel
    change continuationBubbleComplexDensity (u (σ n)) x ≤ _
    by_cases hS : x ∈ complexStrip
    · have hD := hShiftD n hS
      have hShift' : x-(s n:ℂ) = x' := by rw [hXX,add_sub_cancel_right]
      rw [hShift'] at hD
      have hQ := hBd x' (hn (ball_subset_closedBall hz))
      change continuationBubbleComplexDensity (u (σ n)) (x'+(s n:ℂ)) ≤ _ at hQ
      rw [← hXX] at hQ
      change continuationBubbleComplexDensity (u (σ n)) x ≤
        C*(‖fderivWithin ℝ (g n) complexStrip x‖ * (‖fderivWithin ℝ (g n) complexStrip x‖+B))
      rw [hD]
      exact hQ
    · have hOS : x ∉ L ⁻¹' openStrip := fun h ↦ hS (Ioo_subset_Icc_self h)
      simp only [continuationBubbleComplexDensity,indicator_of_notMem hOS]
      positivity
  obtain ⟨τ,b₀,ε,R,hτ,_,hb₀S,hε,hε₀,hRel,hεRel,hR,hRRel,hGrad⟩ :=
    exists_normalized_native_descendant_of_parent_concentration (u ∘ σ) strictMono_id
      s c hd hd₀ (g := g) hg site hη hC hB
      (by simpa only [id_eq,Function.comp_apply] using hBnd)
      (by simpa only [id_eq,Function.comp_apply] using hMass)
  let b (n : ℕ) := b₀ n-(s (τ n):ℂ)
  have hbS (n : ℕ) : b n ∈ complexStrip := hShift (τ n) (hb₀S n)
  have hdC : Tendsto (fun n ↦ (d (τ n):ℂ)) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero,Function.comp_def] using
      (Complex.continuous_ofReal.tendsto (0:ℝ)).comp (hd₀.comp hτ.tendsto_atTop)
  have hShiftRel : Tendsto (fun n ↦ (b n-c (τ n))/(d (τ n):ℂ)) atTop (𝓝 site) := by
    refine hRel.congr fun n ↦ ?_
    congr 1
    dsimp [b]
    abel
  have hDiff : Tendsto (fun n ↦ b n-c (τ n)) atTop (𝓝 0) := by
    have h := hShiftRel.mul hdC
    rw [mul_zero] at h
    exact h.congr fun n ↦ div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (hd (τ n)))
  have hb : Tendsto b atTop (𝓝 (LInv q)) := by
    have h := hDiff.add (hc.comp hτ.tendsto_atTop)
    rw [zero_add] at h
    exact h.congr fun n ↦ sub_add_cancel _ _
  have hR₀ : Tendsto (fun n ↦ ε n*R n) atTop (𝓝 0) := by
    have h := hRRel.mul (hd₀.comp hτ.tendsto_atTop).abs
    rw [abs_zero,mul_zero] at h
    exact h.congr fun n ↦ div_mul_cancel₀ _ (abs_ne_zero.2 (hd (τ n)))
  refine ⟨τ,b,ε,R,hτ,hσ.comp hτ,hbS,hε,hb,hε₀,hShiftRel,
    hεRel,hR,hR₀,?_⟩
  filter_upwards [hGrad] with n hn
  have hNrm := hn.1
  change ε n * ‖fderivWithin ℝ (g (τ n)) complexStrip (b₀ n)‖ = 1 at hNrm
  rw [hShiftD (τ n) (hb₀S n)] at hNrm
  refine ⟨hNrm,?_⟩
  intro z hz hDist
  let z' := z+(s (τ n):ℂ)
  have hz' : z' ∈ complexStrip := by
    simpa only [z',StripCompactness.complexStrip,mem_ofPred_eq,Complex.add_im,Complex.ofReal_im,add_zero]
      using hz
  have hZi : z'-(s (τ n):ℂ) = z := add_sub_cancel_right _ _
  have hDist' : dist (b₀ n) z' ≤ ε n*R n := by
    have h := hDist
    rw [← dist_add_right (b n) z (s (τ n):ℂ),show b n+(s (τ n):ℂ)=b₀ n from sub_add_cancel _ _] at h
    exact h
  have hBd := hn.2 z' hz' hDist'
  change ε n * ‖fderivWithin ℝ (g (τ n)) complexStrip z'‖ ≤ 2 at hBd
  rw [hShiftD (τ n) hz',hZi] at hBd
  exact hBd

end SignedNormalization

section General

variable {E H M V W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

local notation "Ig" => ModelWithCorners.prod Ir I

variable {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

local notation "aff" => StableExtraction.planeRescale

omit [I.Boundaryless] in
private theorem original_attachment_graphInput_refine
    {hf : form.IsNondegenerate} {D' : ContinuationData form}
    {G : (R2 × M) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × M)}
    {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ} {a : ℕ → ℝ}
    {A : Set R2} {K : Set M}
    (h : SelectedBubbleGraphInput hf D' G u σ a A K)
    {ρ : ℕ → ℕ} (hρ : StrictMono ρ) :
    SelectedBubbleGraphInput hf D' G u (σ ∘ ρ) (a ∘ ρ) A K :=
  ⟨h.graph_compact,fun n ↦ h.graph_smooth (ρ n),fun n ↦ h.graph_confined (ρ n),
    hρ.tendsto_atTop.eventually h.native,hρ.tendsto_atTop.eventually h.graph_equation,
    h.tame_neighborhood⟩

/-- A positive native energy atom, even seen only on a strict refinement,
forces a represented descendant at the same stored attachment on the original
packing clock. The actual original equation, graph trace, terminal closure and
energy bound produce the new chart. Its pair compatibility and root anchor are
then derived; neither is an input to this theorem. Signed scales are retained. -/
theorem frozen_actual_old_descendant_of_original_parent_atom
    (hf : form.IsSymplectic)
    {ι : Type} {D' : ι → ContinuationData form} {p : ι → R2} {lo hi K' : ι → Set M}
    {u : ℕ → ContinuationStrip D lower upper input output}
    {δ₀ : ℝ} {NSeed N L₀ : ℕ} {P₀ : PhysicalAffinePacking u δ₀ NSeed}
    {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K' P₀}
    (gap : FrozenPayloadRootGap D' p lo hi K')
    {P : PhysicalAffinePacking u gap.η N} (Q : FrozenPayloadPackingTrimmed D' p lo hi K' P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ gap level a N)
    (hActual : FrozenPayloadPackingActualMaps level a R)
    (parent : Fin N) {site : ℂ} (hSite : site ∈ P.attachment parent)
    (ρ₀ : ℕ → ℕ) (hρ₀ : StrictMono ρ₀)
    (G : (R2 × M) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × M))
    {e₀ : M → V} (he₀ : IsEmbedding e₀) (he₀' : IsImmersion I 𝓘(ℝ,V) ∞ e₀)
    {e : R2 × M → W} (he : Isometry e) (he' : IsImmersion Ig 𝓘(ℝ,W) ∞ e)
    {read : W → V} (hReadS : ContDiff ℝ 1 read)
    {j₀ : N₀ → M} {j₁ : N₁ → M} (hLag₀ : hf.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hLag₁ : hf.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hClosed₀ : IsClosed (range j₀)) (hClosed₁ : IsClosed (range j₁))
    (hq : p (Q.root parent) ∈ closedStrip) (hK : IsCompact (K' (Q.root parent)))
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u P.subsequence
      (a (level (Q.root parent)) ∘ R.select) n) closedStrip (K' (Q.root parent)))
    (hInput : SelectedBubbleGraphInput hf.isNondegenerate (D' (Q.root parent)) G u P.subsequence
      (a (level (Q.root parent)) ∘ R.select) (closedBall (p (Q.root parent)) 1) (K' (Q.root parent)))
    (hClamp : ∀ z : R2, (fun x ↦ D.hamiltonian (z,x)) =
      fun x ↦ D.hamiltonian ((min 1 (max 0 z.1),z.2),x))
    (hFirst : ∀ n z, (selectedWindowGaugedComplexGraph G u P.subsequence
      (a (level (Q.root parent)) ∘ R.select) n z).1 = L z)
    (hRead : ∀ᶠ n in atTop, EqOn
      (read ∘ (e ∘ selectedWindowGaugedComplexGraph G u P.subsequence (a (level (Q.root parent)) ∘ R.select) n))
      ((e₀ ∘ selectedBubbleWindowMap u P.subsequence (a (level (Q.root parent)) ∘ R.select) n) ∘ L)
      (complexStrip ∩ L ⁻¹' ball (p (Q.root parent)) 1))
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ complexStrip ∩ L ⁻¹' ball (p (Q.root parent)) 1,
      let w := selectedWindowGaugedComplexGraph G u P.subsequence (a (level (Q.root parent)) ∘ R.select) n
      (z.im = 0 → (w z).2 ∈ range j₀) ∧ (z.im = 1 → (w z).2 ∈ range j₁))
    (hFinish : ∀ top, SelectedDiscClosure hf.isNondegenerate (D' (Q.root parent)) G (L (LInv (p (Q.root parent))))
      (K' (Q.root parent)) top (if top then range j₁ else range j₀) (if top then hi (Q.root parent) else lo (Q.root parent)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (P.subsequence n)).energy ≤ B)
    {η : ℝ} (hη : 0 < η)
    (hAtom : ∀ r > 0, ∀ᶠ n in atTop,
      η ≤ ∫ z in ball site r,
        affineDensityPullback (P.center parent (ρ₀ n)) (P.scale parent (ρ₀ n))
          (continuationBubbleComplexDensity (u (P.subsequence (ρ₀ n)))) z) :
    ∃ child : Fin N, child ≠ parent ∧
      Tendsto (fun n ↦ (P.center child n-P.center parent n)/(P.scale parent n : ℂ))
        atTop (𝓝 site) ∧
      Tendsto (fun n ↦ P.scale child n/P.scale parent n) atTop (𝓝 0) := by
  let root := Q.root parent
  let q := p root
  let s := a (level root) ∘ R.select
  let c (n : ℕ) := P.center parent n-(s n:ℂ)
  have hc : Tendsto c atTop (𝓝 (LInv q)) := (hActual.shapes.anchors.anchor parent).1
  have hd₀ : Tendsto (P.scale parent) atTop (𝓝 0) :=
    (hActual.shapes.anchors.anchor parent).2
  obtain ⟨ρ₁,hρ₁,hNZ⟩ := extraction_of_eventually_atTop
    (hρ₀.tendsto_atTop.eventually (P.scale_nonzero parent))
  let ρ := ρ₀ ∘ ρ₁
  have hρ : StrictMono ρ := hρ₀.comp hρ₁
  have hCentreEq (n : ℕ) : (s n:ℂ)+c n = P.center parent n := by
    dsimp [c]
    abel
  obtain ⟨C,hC,A,hA,hGrad⟩ := selected_gauged_original_density_le_gradient hf.isNondegenerate
    (D' root) G u P.subsequence s hK hConf hInput he₀ he₀' he'.contMDiff hReadS hRead hClamp
  have hMass : ∀ r > 0, ∀ᶠ n in atTop,
      η ≤ ∫ z in ball site r,
        affineDensityPullback ((s (ρ n):ℂ)+c (ρ n)) (P.scale parent (ρ n))
          (continuationBubbleComplexDensity (u ((P.subsequence ∘ ρ) n))) z := by
    intro r hr
    simpa only [hCentreEq,ρ,Function.comp_apply] using
      hρ₁.tendsto_atTop.eventually (hAtom r hr)
  obtain ⟨τ,b,ε,R₁,hτ,hστ,hbS,hε,hb,hε₀,hRel,hWidth,hR₁,hShrink,hScale⟩ :=
    original_attachment_signed_hofer_normalization u (P.strict.comp hρ) (s ∘ ρ)
      G he'.contMDiff (c := c ∘ ρ) (d := P.scale parent ∘ ρ)
      (hc.comp hρ.tendsto_atTop) hNZ (hd₀.comp hρ.tendsto_atTop) hC hA
      (hρ.tendsto_atTop.eventually hGrad) site hη hMass
  have hInpτ := original_attachment_graphInput_refine hInput (hρ.comp hτ)
  obtain ⟨κ,hκ,_,hCases⟩ := selected_physical_graph_cases_of_supplied_normalization
    hf.isNondegenerate (D' root) G u hστ (s ∘ ρ ∘ τ) he he' hLag₀ hLag₁ hClosed₀ hClosed₁
    rfl rfl hq hInpτ hbS hb hε hε₀ hR₁ hShrink hScale
    (fun n z ↦ hFirst (ρ (τ n)) z)
    ((hρ.comp hτ).tendsto_atTop.eventually hTrace)
  let ν := ρ ∘ τ ∘ κ
  have hν : StrictMono ν := hρ.comp (hτ.comp hκ)
  have hνT := hν.tendsto_atTop
  have hConf' (n : ℕ) : MapsTo (selectedBubbleWindowMap u (P.subsequence ∘ ν) (s ∘ ν) n)
      closedStrip (K' root) := hConf (ν n)
  have hInp := original_attachment_graphInput_refine hInput hν
  have hCases' : SelectedSuppliedPhysicalGraphCases e
      (SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf.isNondegenerate (D' root)))
      (G.symm '' (closedBall q 1 ×ˢ K' root)) (range j₀) (range j₁)
      (selectedWindowGaugedComplexGraph G u (P.subsequence ∘ ν) (s ∘ ν)) q (b ∘ κ) (ε ∘ κ) :=
    hCases
  have hEnergy : ∀ᶠ n in atTop,
      (∫ z in (univ : Set ℂ), selectedShiftedBubbleDensity u (P.subsequence ∘ ν) (s ∘ ν) n z) ≤ B := by
    filter_upwards [hνT.eventually hB] with n hn
    exact ((selected_shifted_bubble_density_control u (P.subsequence ∘ ν) (s ∘ ν) n).2.2 univ).trans hn
  obtain ⟨T,_,hFence,⟨hShape⟩,hMap,_hAnchor,M₀,_hM₀,hError⟩ :=
    selected_native_trimmed_chart_of_supplied_graph_cases
      hf (D' root) G he₀ he₀'.contMDiff he.isEmbedding u (P.subsequence ∘ ν) (s ∘ ν)
      hK hConf' hInp (fun n ↦ hbS (κ n)) (hb.comp hκ.tendsto_atTop) (fun n ↦ hε (κ n))
      (hε₀.comp hκ.tendsto_atTop) hCases' MeasurableSet.univ univ_mem hEnergy hFinish
  let error (n : ℕ) :=
    (T.center n-((s (ν n):ℂ)+b (κ n)))/(P.scale parent (ν n):ℂ)
  have hM : Tendsto (fun n ↦ M₀*(ε (κ n)/|P.scale parent (ν n)|)) atTop (𝓝 0) := by
    simpa only [mul_zero,ν,Function.comp_apply] using
      (hWidth.comp hκ.tendsto_atTop).const_mul M₀
  have hError₀ : Tendsto error atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hM
    filter_upwards [hError] with n hn
    change ‖(T.center n-((s (ν n):ℂ)+b (κ n)))/(P.scale parent (ν n):ℂ)‖ ≤
      M₀*(ε (κ n)/|P.scale parent (ν n)|)
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hn.1 (abs_nonneg _)
  have hOffset : Tendsto
      (fun n ↦ (T.center n-P.center parent (ν n))/(P.scale parent (ν n):ℂ))
      atTop (𝓝 site) := by
    have h := hError₀.add (hRel.comp hκ.tendsto_atTop)
    rw [zero_add] at h
    refine h.congr fun n ↦ ?_
    change error n+(b (κ n)-c (ν n))/(P.scale parent (ν n):ℂ) =
      (T.center n-P.center parent (ν n))/(P.scale parent (ν n):ℂ)
    dsimp only [error]
    rw [← add_div]
    congr 1
    dsimp [c]
    abel
  have hSmall : Tendsto
      (fun n ↦ T.scale n/P.scale parent (ν n)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    refine (hWidth.comp hκ.tendsto_atTop).congr' ?_
    filter_upwards [hError] with n hn
    change ε (κ n)/|P.scale parent (ν n)| = |T.scale n/P.scale parent (ν n)|
    rw [abs_div,hn.2]
  exact FrozenPayloadActualMapPackingCardMaximal.exists_old_descendant_at_original_attachment
    gap Q R hMax hActual parent hSite ν hν T hFence hShape hMap hOffset hSmall

end General
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.frozen_actual_old_descendant_of_original_parent_atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.frozen_actual_old_descendant_of_original_parent_atom
