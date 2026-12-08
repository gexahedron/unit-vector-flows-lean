module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentResidualInterior
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentResidualPhysical
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckResidualUniformNative

/-! A selected compact interior gap: differing genuine endpoint values
force original positive mass on one strictly intermediate scale, even
when the coarse selected point is on a boundary. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable ContinuationCentralSmallEnergy StableExtraction
  StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "I" => sphereProductModel (Dart E)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}

/-- The diagonal charge lives in the exact original physical strip
and the exact selected horizontal clock. Its lower mass is independent
of the annular cuts; both actual scale ratios are forced to zero. -/
theorem compact_selected_interior_mark_or_strict_diagonal_charge
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (s : ℕ → ℝ) (D' : ContinuationData Ω)
    {p : R2} (hData : CompactBubbleLocalDatum u σ s D' p) {x y : X}
    {c : ℕ → ℂ} {ε ρ : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 (LInv p)))
    (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hRatio : Tendsto (fun n ↦ ε n/ρ n) atTop (𝓝 0))
    (hClear : ∀ᶠ n in atTop, ball (c n) (ρ n) ⊆ OpenC)
    {parent child : ℝ → X}
    (hParent : Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 x)) (hChild : Tendsto child atTop (𝓝 y))
    {rParent rChild : ℝ} (hrParent : 0 < rParent)
    (hOut : ∀ t ∈ Ioo (0 : ℝ) rParent,
      Tendsto (fun n ↦ selectedBubbleWindowMap u σ s n
        (L (c n + ((ρ n*t : ℝ) : ℂ)))) atTop (𝓝 (parent t)))
    (hIn : ∀ R ≥ rChild,
      Tendsto (fun n ↦ selectedBubbleWindowMap u σ s n
        (L (c n + ((ε n*R : ℝ) : ℂ)))) atTop (𝓝 (child R))) :
    x = y ∨ ∃ δ > 0, ∃ (τ : ℕ → ℕ) (z : ℕ → ℂ) (d : ℕ → ℝ),
      StrictMono τ ∧ Tendsto z atTop (𝓝 (LInv p)) ∧ (∀ n, d n = ‖z n-c (τ n)‖ ∧ 0 < d n) ∧
      Tendsto d atTop (𝓝 0) ∧ Tendsto (fun n ↦ ε (τ n)/d n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ d n/ρ (τ n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        let Q := originalNeckProbeFootprint L (s (τ n)) (ball (z n) (d n/4))
        Q ⊆ closedStrip ∧ δ ≤ ∫ q in Q, continuationDensity D (u ((σ ∘ τ) n)).map q := by
  by_cases hxy : x = y
  · exact Or.inl hxy
  right
  let z₀ := LInv p
  let A := L '' closedBall z₀ 1
  let O := OpenC ∩ ball z₀ 1
  let V := L '' O
  let v := selectedBubbleWindowMap u σ s
  let g := selectedShiftedBubbleDensity u σ s
  have hA : IsCompact A := (isCompact_closedBall _ _).image Complex.equivRealProdCLM.continuous
  have hpA : p ∈ A := ⟨z₀,mem_closedBall_self zero_le_one,Complex.equivRealProdCLM.apply_symm_apply _⟩
  have hO : IsOpen O := (isOpen_Ioo.preimage Complex.continuous_im).inter isOpen_ball
  have hV : IsOpen V := Complex.equivRealProdCLM.toHomeomorph.isOpenMap _ hO
  have hVA : V ⊆ A := image_mono (fun _ hz ↦ ball_subset_closedBall hz.2)
  have hVS : V ⊆ closedStrip := by
    rintro _ ⟨z,hz,rfl⟩
    exact Ioo_subset_Icc_self hz.1
  have hClearO : ∀ᶠ n in atTop, ball (c n) (ρ n) ⊆ O := by
    filter_upwards [hClear,hc.eventually (ball_mem_nhds _ (show (0:ℝ) < 1/2 by norm_num)),
      hρ₀.eventually (Iio_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with n hn hC hR z hz
    refine ⟨hn hz,mem_ball.2 ?_⟩
    change ρ n < 1/2 at hR
    linarith [mem_ball.1 hC,mem_ball.1 hz,dist_triangle z (c n) z₀]
  have hWide (a : ℝ) (_ha : 0 < a) (b : ℝ) (hb : b ∈ Ioo (0:ℝ) (1/4)) : ∀ᶠ n in atTop,
      let T := interiorNeckAnnulus (c n) (ε n*a/4) (4*(ρ n*b))
      ∃ V' : Set R2, IsOpen V' ∧ V' ⊆ A ∧ ContMDiffOn IR I 3 (v n) V' ∧
        MapsTo (v n) V' univ ∧ MapsTo L T V' ∧
        (∀ z ∈ V', LocalContinuationEquation D' (v n) z) ∧
        IntegrableOn (localContinuationDensity D' (v n) ∘ L) T := by
    filter_upwards [hClearO,hData] with n hO' hn
    let T := interiorNeckAnnulus (c n) (ε n*a/4) (4*(ρ n*b))
    have hTO : T ⊆ O := by
      intro z hz
      apply hO'
      change dist z (c n) < ρ n
      rw [dist_eq_norm]
      nlinarith [hz.2,mul_pos (hρ n) (show 0 < 1-4*b by linarith [hb.2])]
    refine ⟨V,hV,hVA,((compact_bubble_window_smooth u σ s n).mono hVS).of_le (by simp),
      mapsTo_univ _ _,fun _ hz ↦ mem_image_of_mem _ (hTO hz),?_,?_⟩
    · rintro _ ⟨z,hz,rfl⟩
      exact (hn z hz).1
    · apply (selected_shifted_bubble_density_control u σ s n).1.integrableOn.congr_fun
      · exact fun z hz ↦ (hn z (hTO hz)).2
      · exact (isCompact_setOf_le_norm_sub_le _ _ _).measurableSet
  have he := compact_neck_euclidean_smoothEmbedding (E := E)
  obtain ⟨δ,hδ,τ,z,hτ,hz,_hLift,hd,hd₀,hSmall,hLarge,hMass⟩ :=
    exists_intermediate_original_neck_probe_of_attach_mismatch
      (sphereProductForm_isSymplectic (Dart E)) D' he.isEmbedding he.isImmersion hA
      (isCompact_univ : IsCompact (univ : Set X)) hpA (mem_univ x) (mem_univ y) hc
      hε hρ hε₀ hρ₀ hRatio (show (0:ℝ) < 1/4 by norm_num) hWide
      (fun _ ↦ mem_univ _) (fun _ ↦ mem_univ _) hParent hChild hrParent hOut hIn hxy
  let d (n : ℕ) := ‖z n-c (τ n)‖
  refine ⟨δ,hδ,τ,z,d,hτ,hz,fun n ↦ ⟨rfl,hd n⟩,hd₀,hSmall,hLarge,?_⟩
  have hdR : Tendsto (fun n ↦ (5/4)*(d n/ρ (τ n))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hLarge.const_mul (5/4)
  filter_upwards [hτ.tendsto_atTop.eventually hClearO,hτ.tendsto_atTop.eventually hData,
    hdR.eventually (Iio_mem_nhds one_pos)] with n hC hn hR
  have hB : ball (z n) (d n/4) ⊆ O := by
    intro a ha
    apply hC
    have hNear := mem_ball.1 ha
    have hTri := dist_triangle a (z n) (c (τ n))
    have heq : dist (z n) (c (τ n)) = d n := dist_eq_norm _ _
    rw [heq] at hTri
    change (5/4)*(d n/ρ (τ n)) < 1 at hR
    rw [show (5/4)*(d n/ρ (τ n)) = ((5/4)*d n)/ρ (τ n) by ring] at hR
    have hρ' := (div_lt_iff₀ (hρ (τ n))).1 hR
    apply mem_ball.2
    linarith
  have hStrip : MapsTo L (ball (z n) (d n/4)) closedStrip :=
    fun _ ha ↦ hVS (mem_image_of_mem _ (hB ha))
  have hRead : (∫ a in ball (z n) (d n/4), g (τ n) a) =
      ∫ a in ball (z n) (d n/4), localContinuationDensity D' (v (τ n)) (L a) :=
    setIntegral_congr_fun measurableSet_ball (fun a ha ↦ (hn a (hB ha)).2)
  have hShift : δ ≤ ∫ a in ball (z n) (d n/4), g (τ n) a :=
    (hMass n).trans_eq hRead.symm
  have hMeasure := integral_original_neck_probe u σ s (τ n) (A := fun a ↦ L a)
    Complex.volume_preserving_equiv_real_prod Complex.measurableEquivRealProd.measurableEmbedding hStrip
  have hPhys : (∫ a in ball (z n) (d n/4), g (τ n) a) =
      ∫ q in originalNeckProbeFootprint L (s (τ n)) (ball (z n) (d n/4)),
        continuationDensity D (u ((σ ∘ τ) n)).map q := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply,g,Function.comp_apply] using hMeasure
  exact ⟨originalNeckProbeFootprint_subset (s (τ n)) hStrip,hShift.trans_eq hPhys⟩


end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_selected_interior_mark_or_strict_diagonal_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_selected_interior_mark_or_strict_diagonal_charge
