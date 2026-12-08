module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableInteriorSmallerProbe
import all JainFirst.Unconditional.ContinuationBubbles.InteriorNeckComparableSmallerNative
import all JainFirst.StripBubble2Separation
import all JainFirst.Floer.Strip

/-! The unbounded original embedded gradients on a clean comparable compact window yield true smaller positive charges at a genuinely clean finite lens point. -/

@[expose] public noncomputable section

open Bornology Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable ContinuationCentralEquationPassage ContinuationCentralSmallEnergy StripCompactness

set_option autoImplicit false
set_option Elab.async false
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
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)
local notation "aff" => StableExtraction.planeRescale

variable {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval, Dart E → UnitSphere)}

/-- If the original compact graph derivative is not eventually
bounded on a fixed compact window avoiding F, the common analytic
concentration theorem yields literal prelimit smaller balls with
original positive mass and a limiting point still outside F. -/
theorem compact_selected_fenced_finite_comparable_unbounded_probe
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (s : ℕ → ℝ) (D' : ContinuationData Ω)
    {p : R2} (hData : CompactBubbleLocalDatum u σ s D' p)
    (F : Finset ℂ) (h0 : (0 : ℂ) ∈ F) {c : ℕ → ℂ} {d : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hc : Tendsto c atTop (𝓝 (LInv p))) (hd₀ : Tendsto d atTop (𝓝 0))
    (hSource : ∀ T : Set ℂ, IsCompact T →
      ∀ᶠ n in atTop, MapsTo (aff (c n) (d n)) T OpenC)
    {T : Set ℂ} (hT : IsCompact T) (hTF : T ⊆ (F : Set ℂ)ᶜ)
    (hBad : ¬∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ T,
      ‖fderiv ℝ (compactNeckEuclideanReadback ∘
        (fixedPhysicalGraph (selectedBubbleWindowMap u σ s n) ∘ L) ∘ aff (c n) (d n)) z‖ ≤ C) :
    ∃ η > 0, ∃ (κ : ℕ → ℕ) (q : ℂ) (y : ℕ → ℂ) (r : ℕ → ℝ),
      StrictMono κ ∧ q ∉ F ∧ Tendsto y atTop (𝓝 q) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        let U := originalNeckProbeFootprint L (s (κ n))
          (ball (aff (c (κ n)) (d (κ n)) (y n)) (d (κ n)*r n))
        U ⊆ closedStrip ∧ η ≤ ∫ z in U, continuationDensity D (u (σ (κ n))).map z := by
  classical
  let v := selectedBubbleWindowMap u σ s
  let g := selectedShiftedBubbleDensity u σ s
  let q := LInv p
  let O := OpenC ∩ ball q 1
  let V₀ := L '' O
  let A := L '' closedBall q 1
  let V (n : ℕ) := if
    ∀ z ∈ O, LocalContinuationEquation D' (v n) (L z) ∧
      g n z = localContinuationDensity D' (v n) (L z) then V₀ else ∅
  have hO : IsOpen O := (isOpen_Ioo.preimage Complex.continuous_im).inter isOpen_ball
  have hA : IsCompact A := (isCompact_closedBall _ _).image Complex.equivRealProdCLM.continuous
  have hV (n : ℕ) : IsOpen (V n) := by
    dsimp only [V]
    split
    · exact Complex.equivRealProdCLM.toHomeomorph.isOpenMap _ hO
    · exact isOpen_empty
  have hV₀ (n : ℕ) : V n ⊆ V₀ := by
    dsimp only [V]
    split
    · exact Subset.rfl
    · exact empty_subset _
  have hVA (n : ℕ) : V n ⊆ A :=
    (hV₀ n).trans (image_mono fun _ hz ↦ ball_subset_closedBall hz.2)
  have hVS (n : ℕ) : V n ⊆ closedStrip := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := hV₀ n hz
    exact Ioo_subset_Icc_self hw.1
  have hLocal (n : ℕ) (z : ℂ) (hz : L z ∈ V n) :
      LocalContinuationEquation D' (v n) (L z) ∧
        g n z = localContinuationDensity D' (v n) (L z) := by
    dsimp only [V] at hz
    split at hz
    next h =>
      obtain ⟨w,hw,heq⟩ := hz
      rw [Complex.equivRealProdCLM.injective heq] at hw
      exact h z hw
    next => exact (notMem_empty _ hz).elim
  have hEq (n : ℕ) (z : R2) (hz : z ∈ V n) : LocalContinuationEquation D' (v n) z := by
    simpa only [Complex.equivRealProdCLM.apply_symm_apply] using
      (hLocal n (LInv z) (by rwa [Complex.equivRealProdCLM.apply_symm_apply])).1
  have hE (T : Set ℂ) (hT : IsCompact T) (_ : T ⊆ ({0} : Set ℂ)ᶜ) :
      ∀ᶠ n in atTop, MapsTo (L ∘ aff (c n) (d n)) T (V n) := by
    filter_upwards [hSource T hT,compact_comparable_affine_eventually_maps
      (ball_mem_nhds q one_pos) hc hd hd₀ hT,hData] with n hSrc hn hData'
    have hData'' : ∀ z ∈ O, LocalContinuationEquation D' (v n) (L z) ∧
        g n z = localContinuationDensity D' (v n) (L z) := hData'
    intro z hz
    change L (aff (c n) (d n) z) ∈ V n
    rw [show V n = V₀ from ite_eq_left hData'']
    exact mem_image_of_mem _ ⟨hSrc hz,hn hz⟩
  let e := compact_neck_euclidean_smoothEmbedding (E := E)
  have hT0 : T ⊆ ({0} : Set ℂ)ᶜ := fun z hz hz0 ↦
    hTF hz ((Set.mem_singleton_iff.1 hz0).symm ▸ h0)
  have hAK : (A ×ˢ (univ : Set X)).Nonempty :=
    ⟨(L q,v 0 (L q)),mem_image_of_mem _ (mem_closedBall_self one_pos.le),mem_univ _⟩
  obtain ⟨η,hη,κ,z,y,r,hκ,hz,_,hY,_,hR,hMass⟩ :=
    exists_native_comparable_smaller_charge_of_unbounded hΩ D' (e := compactNeckEuclideanReadback)
      (A := A) (K := (univ : Set X)) (v := v) (V := V) (c := c) (d := d) (g := g) (S := T)
      e.isEmbedding e.isImmersion.contMDiff
      hA (isCompact_univ : IsCompact (univ : Set X)) hAK hV hVA
      (fun n ↦ (compact_bubble_window_smooth u σ s n).mono (hVS n)) (fun _ ↦ mapsTo_univ _ _)
      hEq hd hd₀ hE (fun n ↦ (selected_shifted_bubble_density_control u σ s n).1)
      (fun n z hz ↦ (hLocal n z hz).2) hT hT0 hBad
  refine ⟨η,hη,κ,z,y,r,hκ,hTF hz,hY,hR,?_⟩
  have hBall : ∀ᶠ n in atTop, ball (y n) (r n) ⊆ closedBall z 1 := by
    filter_upwards [hY.eventually (ball_mem_nhds z (by norm_num : (0 : ℝ) < 1/2)),
      hR.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/2))]
      with n hY' hR' w hw
    exact mem_closedBall.2 ((dist_triangle w (y n) z).trans (by
      linarith [mem_ball.1 hw,mem_ball.1 hY']))
  filter_upwards [hMass,hBall,hκ.tendsto_atTop.eventually (hSource (closedBall z 1) (isCompact_closedBall _ _))]
    with n hn hN hOpen
  let U := ball (aff (c (κ n)) (d (κ n)) (y n)) (d (κ n)*r n)
  have hU : MapsTo L U closedStrip := by
    intro w hw
    have hB := affine_footprint_ball_eq (c (κ n)) (y n) (hd (κ n)) (r n)
    have hw' : w ∈ StripCompactness.affineFootprint (c (κ n)) (d (κ n)) (ball (y n) (r n)) :=
      hB.symm ▸ hw
    rcases hw' with ⟨x,hx,rfl⟩
    exact Ioo_subset_Icc_self (hOpen (hN hx))
  refine ⟨originalNeckProbeFootprint_subset (s (κ n)) hU,?_⟩
  have hI := integral_original_neck_probe u (σ ∘ κ) (s ∘ κ) n
    (A := (L : ℂ → R2)) Complex.volume_preserving_equiv_real_prod
    Complex.equivRealProdCLM.toHomeomorph.measurableEmbedding hU
  exact hn.trans_eq (by simpa only [U,g,selectedShiftedBubbleDensity,Function.comp_apply,
    Complex.equivRealProdCLM.symm_apply_apply] using hI)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_selected_fenced_finite_comparable_unbounded_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_selected_fenced_finite_comparable_unbounded_probe
