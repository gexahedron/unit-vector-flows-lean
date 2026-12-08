module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualActualMixedSmallerTerminal
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualActualMixedSmallerNormalization
public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckRefinementNoRepeatGrowingSmallerActual

/-! A true smaller native probe off the real old core sites cannot persist in an actual-map maximal cylindrical packing. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationEndWindowPassage ContinuationCentralEquationPassage
  ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 800000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "Ic" => 𝓘(ℝ,ℂ)
local notation "Ir" => 𝓘(ℝ,R2)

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
private theorem mixed_selected_graphInput_refine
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

/-- A positive original smaller probe with finite centre outside the
old intrusive set is incompatible with the actual-map maximum.
Hofer normalization stays at its literal position and scale; the
normalized terminal's complete original map and native jets are
used in the same packing's genuine insertion contradiction. -/
theorem frozen_actual_no_cylindrical_smaller_of_original_shifted_charge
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
    (inner : Fin N) {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    (F : Finset ℂ)
    (hLens : ∀ S : Set ℂ, IsCompact S → Disjoint S (F : Set ℂ) → ∀ m : ℕ,
      ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (P.center inner n) (d n) S)
        (oldNativeTrimUnion P.center P.scale P.domain P.attachment n m))
    (G : (R2 × M) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × M))
    {e₀ : M → V} (he₀ : IsEmbedding e₀) (he₀' : IsImmersion I 𝓘(ℝ,V) ∞ e₀)
    {e : R2 × M → W} (he : Isometry e) (he' : IsImmersion Ig 𝓘(ℝ,W) ∞ e)
    {read : W → V} (hReadS : ContDiff ℝ 1 read)
    {j₀ : N₀ → M} {j₁ : N₁ → M} (hLag₀ : hf.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hLag₁ : hf.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hClosed₀ : IsClosed (range j₀)) (hClosed₁ : IsClosed (range j₁))
    (hq : p (Q.root inner) ∈ closedStrip) (hK : IsCompact (K' (Q.root inner)))
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) n) closedStrip (K' (Q.root inner)))
    (hInput : SelectedBubbleGraphInput hf.isNondegenerate (D' (Q.root inner)) G u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (closedBall (p (Q.root inner)) 1) (K' (Q.root inner)))
    (hClamp : ∀ z : R2, (fun x ↦ D.hamiltonian (z,x)) =
      fun x ↦ D.hamiltonian ((min 1 (max 0 z.1),z.2),x))
    (hFirst : ∀ n z, (selectedWindowGaugedComplexGraph G u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) n z).1 = L z)
    (hRead : ∀ᶠ n in atTop, EqOn
      (read ∘ (e ∘ selectedWindowGaugedComplexGraph G u P.subsequence (a (level (Q.root inner)) ∘ R.select) n))
      ((e₀ ∘ selectedBubbleWindowMap u P.subsequence (a (level (Q.root inner)) ∘ R.select) n) ∘ L)
      (complexStrip ∩ L ⁻¹' ball (p (Q.root inner)) 1))
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ complexStrip ∩ L ⁻¹' ball (p (Q.root inner)) 1,
      let w := selectedWindowGaugedComplexGraph G u P.subsequence (a (level (Q.root inner)) ∘ R.select) n
      (z.im = 0 → (w z).2 ∈ range j₀) ∧ (z.im = 1 → (w z).2 ∈ range j₁))
    (hFinish : ∀ top, SelectedDiscClosure hf.isNondegenerate (D' (Q.root inner)) G (L (LInv (p (Q.root inner))))
      (K' (Q.root inner)) top (if top then range j₁ else range j₀) (if top then hi (Q.root inner) else lo (Q.root inner)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (P.subsequence n)).energy ≤ B)
    {site : ℂ} (hSite : site ∉ F) {y : ℕ → ℂ} {r : ℕ → ℝ}
    (hY : Tendsto y atTop (𝓝 site)) (hr : Tendsto r atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η)
    (hCharge : ∀ᶠ n in atTop, let s := a (level (Q.root inner)) ∘ R.select
      η ≤ ∫ z in ball (aff (P.center inner n-(s n:ℂ)) (d n) (y n)) (d n*r n),
        selectedShiftedBubbleDensity u P.subsequence s n z) : False := by
  let root := Q.root inner
  let q := p root
  let s := a (level root) ∘ R.select
  let c (n : ℕ) := P.center inner n-(s n:ℂ)
  have hc : Tendsto c atTop (𝓝 (LInv q)) := (hActual.shapes.anchors.anchor inner).1
  obtain ⟨C,hC,A,hA,hGrad⟩ := selected_gauged_original_density_le_gradient hf.isNondegenerate
    (D' root) G u P.subsequence s hK hConf hInput he₀ he₀' he'.contMDiff hReadS hRead hClamp
  have hMass := selected_shifted_smaller_charge_concentrates_original u P.subsequence s hd hY hr hCharge
  obtain ⟨τ,b,ε,R₁,hτ,hστ,hbS,hε,hb,hε₀,hRel,hWidth,hR₁,hShrink,hScale⟩ :=
    selected_gauged_smaller_lens_hofer_normalization u P.strict s G he'.contMDiff hc hd hd₀ hC hA
      hGrad site hη hMass
  have hInpτ := mixed_selected_graphInput_refine hInput hτ
  obtain ⟨κ,hκ,_,hCases⟩ := selected_physical_graph_cases_of_supplied_normalization
    hf.isNondegenerate (D' root) G u hστ (s ∘ τ) he he' hLag₀ hLag₁ hClosed₀ hClosed₁
    rfl rfl hq hInpτ hbS hb hε hε₀ hR₁ hShrink hScale (fun n z ↦ hFirst (τ n) z)
    (hτ.tendsto_atTop.eventually hTrace)
  let ν := τ ∘ κ
  have hν : StrictMono ν := hτ.comp hκ
  have hνT := hν.tendsto_atTop
  have hConf' (n : ℕ) : MapsTo (selectedBubbleWindowMap u (P.subsequence ∘ ν) (s ∘ ν) n)
      closedStrip (K' root) := hConf (ν n)
  have hInp := mixed_selected_graphInput_refine hInput hν
  have hCases' : SelectedSuppliedPhysicalGraphCases e
      (SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf.isNondegenerate (D' root)))
      (G.symm '' (closedBall q 1 ×ˢ K' root)) (range j₀) (range j₁)
      (selectedWindowGaugedComplexGraph G u (P.subsequence ∘ ν) (s ∘ ν)) q (b ∘ κ) (ε ∘ κ) :=
    hCases
  have hEnergy : ∀ᶠ n in atTop,
      (∫ z in (univ : Set ℂ), selectedShiftedBubbleDensity u (P.subsequence ∘ ν) (s ∘ ν) n z) ≤ B := by
    filter_upwards [hνT.eventually hB] with n hn
    exact ((selected_shifted_bubble_density_control u (P.subsequence ∘ ν) (s ∘ ν) n).2.2 univ).trans hn
  obtain ⟨T,_,hFence,⟨hShape⟩,hMap,hAnchor,M₀,_hM₀,hError⟩ :=
    selected_native_trimmed_chart_of_supplied_graph_cases
      hf (D' root) G he₀ he₀'.contMDiff he.isEmbedding u (P.subsequence ∘ ν) (s ∘ ν)
      hK hConf' hInp (fun n ↦ hbS (κ n)) (hb.comp hκ.tendsto_atTop) (fun n ↦ hε (κ n))
      (hε₀.comp hκ.tendsto_atTop) hCases' MeasurableSet.univ univ_mem hEnergy hFinish
  let Qν := Q.refineOriginal ν hν
  let Rν := R.refineOriginal ν hν
  let e (n : ℕ) := (T.center n-((s (ν n):ℂ)+b (κ n)))/(d (ν n):ℂ)
  have hM : Tendsto (fun n ↦ M₀*(ε (κ n)/d (ν n))) atTop (𝓝 0) := by
    simpa only [mul_zero,ν,Function.comp_apply] using (hWidth.comp hκ.tendsto_atTop).const_mul M₀
  have hE : Tendsto e atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hM
    filter_upwards [hError] with n hn
    change ‖(T.center n-((s (ν n):ℂ)+b (κ n)))/(d (ν n):ℂ)‖ ≤ M₀*(ε (κ n)/d (ν n))
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hd (ν n)),
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hn.1 (hd (ν n)).le
  have hOffset : Tendsto (fun n ↦ (T.center n-(P.refineOriginal ν hν).center inner n)/
      (d (ν n):ℂ)) atTop (𝓝 site) := by
    have h := hE.add (hRel.comp hκ.tendsto_atTop)
    rw [zero_add] at h
    refine h.congr fun n ↦ ?_
    change e n+(b (κ n)-c (ν n))/(d (ν n):ℂ) =
      (T.center n-P.center inner (ν n))/(d (ν n):ℂ)
    dsimp only [e]
    rw [← add_div]
    congr 1
    dsimp [c]
    abel
  have hSmall : Tendsto (fun n ↦ T.scale n/d (ν n)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    refine (hWidth.comp hκ.tendsto_atTop).congr' ?_
    filter_upwards [hError] with n hn
    change ε (κ n)/d (ν n) = |T.scale n/d (ν n)|
    rw [abs_div,abs_of_pos (hd (ν n)),hn.2]
  exact FrozenPayloadActualMapPackingCardMaximal.no_smaller_lens_terminal gap Qν Rν hMax
    (hActual.refineOriginal hν) inner (fun n ↦ hd (ν n)) F
    (fun S hS hSF m ↦ hνT.eventually (hLens S hS hSF m)) root T hFence hShape hMap hAnchor
    hSite hOffset hSmall

end General
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.frozen_actual_no_cylindrical_smaller_of_original_shifted_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.frozen_actual_no_cylindrical_smaller_of_original_shifted_charge
