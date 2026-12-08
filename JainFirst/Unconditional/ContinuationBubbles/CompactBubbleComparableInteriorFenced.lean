module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableInteriorFencedPacking
public import JainFirst.Unconditional.ContinuationBubbles.CompactActualFinitePlaneReadback
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckComparableFiniteContinuation
import all JainFirst.Floer.Strip

/-! The actual retained compact continuation datum gives a true comparable native sphere chart off all finite earlier intrusions, whenever one genuine compact off-intrusion test carries positive original mass and the derivative is locally bounded there. -/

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
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)
local notation "aff" => StableExtraction.planeRescale

variable {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval, Dart E → UnitSphere)}

/-- Bounded derivative at genuine comparable scale off the entire finite
marked set produces the literal retained compact terminal chart. No
area bound at the omitted points is used to certify nonconstancy. -/
theorem compact_selected_finite_comparable_sphere_actual_chart_of_source_fence
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (s : ℕ → ℝ) (D' : ContinuationData Ω)
    {p : R2} (hData : CompactBubbleLocalDatum u σ s D' p)
    (F : Finset ℂ) {c : ℕ → ℂ} {d : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hc : Tendsto c atTop (𝓝 (LInv p))) (hd₀ : Tendsto d atTop (𝓝 0))
    (hSource : ∀ T : Set ℂ, IsCompact T →
      ∀ᶠ n in atTop, MapsTo (aff (c n) (d n)) T OpenC)
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (σ n)).energy ≤ B)
    {δ : ℝ} (hδ : 0 < δ)
    {Q : Set ℂ} (hQ : IsCompact Q) (hQF : Q ⊆ (F : Set ℂ)ᶜ)
    (hCharge : ∀ᶠ n in atTop, δ ≤ ∫ z in Q, (d n)^2 *
      selectedShiftedBubbleDensity u σ s n (aff (c n) (d n) z))
    (hBound : ∀ T : Set ℂ, IsCompact T → T ⊆ (F : Set ℂ)ᶜ →
      ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ T,
        ‖fderiv ℝ (compactNeckEuclideanReadback ∘
          (fixedPhysicalGraph (selectedBubbleWindowMap u σ s n) ∘ L) ∘ aff (c n) (d n)) z‖ ≤ C) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧
      ∃ (S : HolomorphicSphere (D'.complexStructure.freezeSmooth p))
        (C : NativeTrimmedPayloadChart u (σ ∘ κ) D' p L₀ L₁ univ),
        C.center = (fun n ↦ (s (κ n) : ℂ) + c (κ n)) ∧ C.scale = d ∘ κ ∧
        C.domain = univ ∧ C.exceptional = F ∧
        C.map = (fun z : ℂ ↦ S.val (z : OnePoint ℂ)) ∧
        NativeAffineSourceFence C.center C.scale C.domain ∧
        δ ≤ C.terminal.payload.area ∧ C.terminal.payload.area ≤ B ∧
        NativePhysicalAffineMapReadback u (σ ∘ κ) C.center C.scale C.map C.domain C.exceptional := by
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
  have hE (T : Set ℂ) (hT : IsCompact T) (_ : T ⊆ (F : Set ℂ)ᶜ) :
      ∀ᶠ n in atTop, MapsTo (L ∘ aff (c n) (d n)) T (V n) := by
    filter_upwards [hSource T hT, compact_comparable_affine_eventually_maps
      (Metric.ball_mem_nhds q one_pos) hc hd hd₀ hT,hData] with n hn hBall hData'
    have hData'' : ∀ z ∈ O, LocalContinuationEquation D' (v n) (L z) ∧
        g n z = localContinuationDensity D' (v n) (L z) := hData'
    intro z hz
    change L (aff (c n) (d n) z) ∈ V n
    rw [show V n = V₀ from ite_eq_left hData'']
    exact mem_image_of_mem _ ⟨hn hz,hBall hz⟩
  have hBudget : ∀ᶠ n in atTop, ∫ z, g n z ≤ B := hB.mono fun n hn ↦
    (by simpa only [setIntegral_univ] using
      (selected_shifted_bubble_density_control u σ s n).2.2 univ |>.trans hn)
  let hEmb := compact_bubble_native_embedding (E := E)
  let he := compact_neck_euclidean_smoothEmbedding (E := E)
  obtain ⟨κ,w,S,hκ,hw,hRead,hNon,hLow,hHigh,hOut,_,_,hVal,hJets,hDensity⟩ :=
    exists_native_finite_comparable_sphere_if_locally_bounded hΩ D' F hEmb.isEmbedding hEmb.contMDiff
      he.isEmbedding he.isImmersion hA (isCompact_univ : IsCompact (univ : Set X))
      hV hVA (fun n ↦ (compact_bubble_window_smooth u σ s n).mono (hVS n))
      (fun _ ↦ mapsTo_univ _ _) hEq hd hc hd₀ hE
      (fun n ↦ (selected_shifted_bubble_density_control u σ s n).1)
      (fun n ↦ (selected_shifted_bubble_density_control u σ s n).2.1)
      (fun n z hz ↦ (hLocal n z hz).2) hBudget hδ hQ hQF hCharge hBound
  have hSOut : Tendsto (fun z : ℂ ↦ S.val (z : OnePoint ℂ)) (cocompact ℂ)
      (𝓝 (S.val OnePoint.infty)) := by
    apply hOut.congr'
    filter_upwards [F.finite_toSet.isCompact.compl_mem_cocompact] with z hz
    exact (hRead z hz).symm
  obtain ⟨C,hCenter,hScale,hDomain,hExceptional,hMap,_,hArea,hFence⟩ :=
    compact_finite_comparable_sphere_trimmed_chart_of_source_fence u (σ ∘ κ) (s ∘ κ) D'
      (fun n ↦ hd (κ n)) (fun T hT ↦ hκ.tendsto_atTop.eventually (hSource T hT))
      F S hNon (hδ.trans_le hLow) hSOut hDensity
  have hTest : NativeTrimmedFootprintReadback u (σ ∘ κ)
      (fun n ↦ (s (κ n) : ℂ)+c (κ n)) (d ∘ κ)
      (fun z : ℂ ↦ S.val (z : OnePoint ℂ)) univ F := by
    simpa only [hCenter,hScale,hDomain,hExceptional,hMap,Function.comp_def] using C.tests
  have hNative := compact_actual_finite_plane_of_graph_jets u (σ ∘ κ) (s ∘ κ)
    (c ∘ κ) (d ∘ κ) F (e := compactNeckEuclideanReadback) he.isEmbedding
    (Γ := w) (v := fun z ↦ S.val (z : OnePoint ℂ)) hTest (fun z hz ↦ (hRead z hz).symm)
    hw (by simpa only [compactSelectedPhysicalGraph,selectedBubbleWindowMap,Function.comp_def] using hVal)
    (fun q k ↦ by simpa only [compactSelectedPhysicalGraph,selectedBubbleWindowMap,Function.comp_def] using hJets q k)
  have hMap' : NativePhysicalAffineMapReadback u (σ ∘ κ) C.center C.scale C.map C.domain C.exceptional := by
    simpa only [hCenter,hScale,hDomain,hExceptional,hMap,Function.comp_def] using hNative
  exact ⟨κ,hκ,S,C,hCenter,hScale,hDomain,hExceptional,hMap,hFence,
    hArea.symm ▸ hLow,hArea.symm ▸ hHigh,hMap'⟩


end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_selected_finite_comparable_sphere_actual_chart_of_source_fence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_selected_finite_comparable_sphere_actual_chart_of_source_fence
