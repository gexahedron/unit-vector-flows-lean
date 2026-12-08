module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableInteriorPacking

/-! Read the selected compact charged probe in the exact strip, preserving the original common selection through comparable or smaller-scale extraction. -/

@[expose] public noncomputable section

open Bornology Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable ContinuationCentralEquationPassage ContinuationCentralSmallEnergy StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "I" => sphereProductModel (Dart E)
local notation "Ω" => sphereProductForm (Dart E)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IG" => ModelWithCorners.prod IR I
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "P" => ({0} : Set ℂ)ᶜ
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)
local notation "aff" => StableExtraction.planeRescale

variable {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval, Dart E → UnitSphere)}

/-- Charge alternatives are preserved in real native measure. A
translated original physical footprint on the closed strip can be
pulled back to its specified signed frame. -/
theorem compact_comparable_probe_maps_of_footprint
    {A : ℂ → R2} {s : ℝ} {S : Set ℂ}
    (h : originalNeckProbeFootprint A s S ⊆ closedStrip) : MapsTo A S closedStrip := by
  intro z hz
  have hh := h ⟨z,hz,rfl⟩
  simpa only [closedStrip,mem_ofPred_eq,Prod.snd_add,add_zero] using hh

/-- A ball whose centre and radius shrink into the original interior
neighbourhood eventually lies wholly in the true native open strip. -/
theorem compact_comparable_shrinking_ball_eventually_subset
    {c : ℕ → ℂ} {r : ℕ → ℝ} {q : ℂ} {O : Set ℂ}
    (hO : O ∈ 𝓝 q) (hc : Tendsto c atTop (𝓝 q)) (hr₀ : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ball (c n) (r n) ⊆ O := by
  obtain ⟨t,ht,hsub⟩ := Metric.mem_nhds_iff.1 hO
  filter_upwards [hc.eventually (ball_mem_nhds q (half_pos ht)),
    hr₀.eventually (Iio_mem_nhds (half_pos ht))] with n hn hn' z hz
  exact hsub (mem_ball.2 ((dist_triangle _ _ _).trans_lt
    (by linarith [mem_ball.1 hz,mem_ball.1 hn])))

/-- An actual charged compact interior neck probe gives either a real
smaller original-source charge off the collapsed coordinate, or the
whole frozen sphere on the comparable scale, with exact trimmed area
tests. The positive charge is total in that probe, not presumed
disjoint residual mass or already a new bubble. -/
theorem compact_selected_interior_charged_probe_comparable
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (s : ℕ → ℝ) (D' : ContinuationData Ω)
    {p : R2} (hp : p ∈ openStrip) (hData : CompactBubbleLocalDatum u σ s D' p)
    {c : ℕ → ℂ} {ε ρ : ℕ → ℝ} {a b : ℝ}
    (hc : Tendsto c atTop (𝓝 (LInv p))) (hε : ∀ n, 0 < ε n) (ha : 0 < a)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {B : ℝ}
    (hB : ∀ᶠ n in atTop, (u (σ n)).energy ≤ B)
    (hCharge : OriginalSelectedNeckCharge u σ s L interiorNeckAnnulus
      (fun c z ↦ ball z (‖z-c‖/4)) c ε ρ a b) :
    ∃ δ > 0, ∃ (τ : ℕ → ℕ) (x : ℕ → ℂ) (d : ℕ → ℝ), StrictMono τ ∧
      (∀ n, 0 < d n ∧ d n = ‖x n-c (τ n)‖ ∧
        ε (τ n)*a/2 ≤ d n ∧ d n ≤ 2*(ρ (τ n)*b)) ∧
      Tendsto d atTop (𝓝 0) ∧
      ((∃ δ' > 0, ∃ (κ : ℕ → ℕ) (q : ℂ) (y : ℕ → ℂ) (r : ℕ → ℝ),
        StrictMono κ ∧ StrictMono (σ ∘ τ ∘ κ) ∧ q ≠ 0 ∧ (∀ n, y n ≠ 0) ∧
        Tendsto y atTop (𝓝 q) ∧ (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
        ∀ᶠ n in atTop,
          let U := originalNeckProbeFootprint L (s (τ (κ n)))
            (ball (aff (c (τ (κ n))) (d (κ n)) (y n)) (d (κ n)*r n))
          U ⊆ closedStrip ∧ δ' ≤ ∫ z in U, continuationDensity D (u ((σ ∘ τ ∘ κ) n)).map z) ∨
       (∃ (κ : ℕ → ℕ) (w : ℂ → R2 × X)
          (S : HolomorphicSphere (D'.complexStructure.freezeSmooth p))
          (C : NativeTrimmedPayloadChart u (σ ∘ τ ∘ κ) D' p L₀ L₁ univ),
        StrictMono κ ∧ StrictMono (σ ∘ τ ∘ κ) ∧
        C.center = (fun n ↦ (s (τ (κ n)) : ℂ) + c (τ (κ n))) ∧
        C.scale = d ∘ κ ∧ C.domain = univ ∧ C.exceptional = {0} ∧
        C.map = (fun z : ℂ ↦ S.val (z : OnePoint ℂ)) ∧
        C.terminal.payload.attachmentValue = S.val OnePoint.infty ∧
        C.terminal.payload.area = S.area Ω ∧ δ ≤ S.area Ω ∧ S.area Ω ≤ B ∧
        (∀ z ∈ P, S.val (z : OnePoint ℂ) = (w z).2) ∧
        Tendsto (Prod.snd ∘ w) (𝓝[≠] (0 : ℂ)) (𝓝 (S.val (0 : ℂ))) ∧
        Tendsto (Prod.snd ∘ w) (cocompact ℂ) (𝓝 (S.val OnePoint.infty)) ∧
        (∀ q k, TendstoLocallyUniformlyOn
          (fun n ↦ iteratedFDeriv ℝ k
            (extChartAt IG q ∘ (fixedPhysicalGraph
              (selectedBubbleWindowMap u (σ ∘ τ ∘ κ) (s ∘ τ ∘ κ) n) ∘ L) ∘
              aff (c (τ (κ n))) (d (κ n))))
          (iteratedFDeriv ℝ k (extChartAt IG q ∘ w)) atTop
          (P ∩ w ⁻¹' (extChartAt IG q).source)))) := by
  obtain ⟨δ,hδ,τ,hτ,x,d,hx,hD,hd₀,_,hMass⟩ :=
    hCharge.exists_literal_probe_scale (fun _ _ _ _ hz ↦ hz) hε ha hρ₀ hc
  have hd (n : ℕ) : 0 < d n := (hD n).2.1
  have hRad (n : ℕ) : ‖x n-c (τ n)‖ = d n := (hD n).1.symm
  have hCg : ∀ᶠ n in atTop, δ ≤ ∫ z in ball (x n) (d n/4),
      selectedShiftedBubbleDensity u (σ ∘ τ) (s ∘ τ) n z := by
    filter_upwards [hMass] with n hn
    let U := ball (x n) (d n/4)
    have hU : MapsTo L U closedStrip := compact_comparable_probe_maps_of_footprint (s := s (τ n))
      (by simpa only [U,hRad n] using hn.1)
    have hI := integral_original_neck_probe u (σ ∘ τ) (s ∘ τ) n
      (A := (L : ℂ → R2)) Complex.volume_preserving_equiv_real_prod
      Complex.equivRealProdCLM.toHomeomorph.measurableEmbedding hU
    simp only [Complex.equivRealProdCLM.symm_apply_apply] at hI
    exact (by simpa only [U,hRad n,Function.comp_apply] using hn.2 : δ ≤
      ∫ p in originalNeckProbeFootprint L (s (τ n)) U, continuationDensity D (u (σ (τ n))).map p).trans_eq hI.symm
  have hSτ : StrictMono (σ ∘ τ) := hσ.comp hτ
  refine ⟨δ,hδ,τ,x,d,hτ,fun n ↦ ⟨hd n,(hD n).1,(hD n).2.2⟩,hd₀,?_⟩
  rcases compact_selected_comparable_sphere_or_smaller_charge u (σ ∘ τ) (s ∘ τ) D' hp
    (hτ.tendsto_atTop.eventually hData) hd hRad (hc.comp hτ.tendsto_atTop) hd₀
    (hτ.tendsto_atTop.eventually hB) hδ hCg with hSmall | hSphere
  · obtain ⟨δ',hδ',κ,q,y,r,hκ,hq,hy,hY,hr,hr₀,hM⟩ := hSmall
    left
    refine ⟨δ',hδ',κ,q,y,r,hκ,?_,hq,hy,hY,hr,hr₀,?_⟩
    · exact hSτ.comp hκ
    have hYc : Tendsto (fun n ↦ aff (c (τ (κ n))) (d (κ n)) (y n)) atTop (𝓝 (LInv p)) := by
      have hcc : Tendsto (fun n ↦ c (τ (κ n))) atTop (𝓝 (LInv p)) :=
        hc.comp (hτ.comp hκ).tendsto_atTop
      simpa only [StableExtraction.planeRescale,Function.comp_apply,zero_smul,add_zero] using
        hcc.add ((hd₀.comp hκ.tendsto_atTop).smul hY)
    have hrN : Tendsto (fun n ↦ d (κ n)*r n) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,mul_zero] using (hd₀.comp hκ.tendsto_atTop).mul hr₀
    have hO : OpenC ∈ 𝓝 (LInv p) := (isOpen_Ioo.preimage Complex.continuous_im).mem_nhds (by
      change (L (LInv p)).2 ∈ Ioo (0 : ℝ) 1
      rw [Complex.equivRealProdCLM.apply_symm_apply]
      exact hp)
    filter_upwards [compact_comparable_shrinking_ball_eventually_subset hO hYc hrN] with n hn
    let U := ball (aff (c (τ (κ n))) (d (κ n)) (y n)) (d (κ n)*r n)
    have hU : MapsTo L U closedStrip := fun z hz ↦ Ioo_subset_Icc_self (hn hz)
    refine ⟨originalNeckProbeFootprint_subset (s (τ (κ n))) hU,?_⟩
    have hI := integral_original_neck_probe u (σ ∘ τ ∘ κ) (s ∘ τ ∘ κ) n
      (A := (L : ℂ → R2)) Complex.volume_preserving_equiv_real_prod
      Complex.equivRealProdCLM.toHomeomorph.measurableEmbedding hU
    exact (hM n).trans_eq (by simpa only [U,selectedShiftedBubbleDensity,Function.comp_apply,Complex.equivRealProdCLM.symm_apply_apply] using hI)
  · obtain ⟨κ,w,S,hκ,_,hRead,hN,hδA,hAB,hIn,hOut,_,_,hJets,hDensity⟩ := hSphere
    obtain ⟨C,hC,hD,hDom,hZ,hMap,hMark,hArea⟩ :=
      compact_comparable_sphere_trimmed_chart u (σ ∘ τ ∘ κ) (s ∘ τ ∘ κ) D' hp
        (fun n ↦ hd (κ n)) (hc.comp (hτ.comp hκ).tendsto_atTop)
        (hd₀.comp hκ.tendsto_atTop) S hRead hN (hδ.trans_le hδA) hOut hDensity
    exact Or.inr ⟨κ,w,S,C,hκ,hSτ.comp hκ,hC,hD,hDom,hZ,hMap,hMark,hArea,hδA,hAB,hRead,hIn,hOut,hJets⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_comparable_probe_maps_of_footprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_comparable_probe_maps_of_footprint

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_comparable_shrinking_ball_eventually_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_comparable_shrinking_ball_eventually_subset

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_selected_interior_charged_probe_comparable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_selected_interior_charged_probe_comparable
