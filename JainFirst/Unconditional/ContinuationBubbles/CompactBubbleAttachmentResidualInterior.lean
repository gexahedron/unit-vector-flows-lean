module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentInterior
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentResidualSubsequence
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckResidualContinuation
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import all JainFirst.Floer.Strip
import all JainFirst.StripCompactnessRescaling

/-! The exact original native residual alternative on a selected compact interior neck. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable ContinuationCentralEquationPassage
  ContinuationCentralSmallEnergy StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7600000

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Y" => (Dart E → Vec3)
local notation "I" => sphereProductModel (Dart E)
local notation "Ω" => sphereProductForm (Dart E)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)
local notation "ι" => sphereProductInclusion (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IG" => ModelWithCorners.prod IR I
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

variable {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval, Dart E → UnitSphere)}

/-- Auxiliary ambient Euclidean readback is a smooth embedding; it
changes neither the actual selected map nor the native physical density. -/
theorem compact_neck_euclidean_smoothEmbedding :
    IsSmoothEmbedding IG 𝓘(ℝ, CompactNeckAmbient E) ∞ (compactNeckEuclideanReadback (E := E)) :=
  (compactNeckEuclideanEquiv (E := E)).toDiffeomorph.isSmoothEmbedding_comp
    (by simp) (compact_bubble_graph_embedding (E := E))

/-- A selected compact interior annulus either has eventually small
padded mass, or on one strict refinement it carries actual original
native positive ball charges at the stated relative radii. The
threshold is independent of its descendant's scales. -/
theorem compact_selected_interior_padded_mass_or_probe
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (s : ℕ → ℝ) (D' : ContinuationData Ω)
    {p : R2} (hp : p ∈ openStrip) (hData : CompactBubbleLocalDatum u σ s D' p)
    (x : X) {θ : ℝ} (hθ : 0 < θ) :
    let e := compactNeckEuclideanReadback (E := E)
    let w := selectedBubbleWindowMap u σ s
    ∃ η > 0, ∃ δ > 0,
      ∀ {c : ℕ → ℂ} {ε ρ : ℕ → ℝ},
      Tendsto c atTop (𝓝 (LInv p)) → (∀ n, 0 < ε n) → (∀ n, 0 < ρ n) →
      Tendsto ρ atTop (𝓝 0) → Tendsto (fun n ↦ ε n / ρ n) atTop (𝓝 0) →
      ∀ {a b : ℝ}, 0 < a → 0 < b →
      (∀ᶠ n in atTop, let z := L (c n + (ρ n*(2*b) : ℝ));
        dist (e (z,w n z)) (e (p,x)) < η) →
      (∀ᶠ n in atTop, compactSelectedInteriorPaddedMass u σ s n (c n) (ε n) (ρ n) a b < θ) ∨
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ z : ℕ → ℂ,
        (∀ n, z n ∈ interiorNeckAnnulus (c (τ n)) (ε (τ n)*a/2) (2*(ρ (τ n)*b)) ∧
          δ ≤ ∫ q in ball (z n) (‖z n-c (τ n)‖/4), selectedShiftedBubbleDensity u (σ ∘ τ) (s ∘ τ) n q) ∧
        (∀ᶠ n in atTop, ball (z n) (‖z n-c (τ n)‖/4) ⊆ OpenC) := by
  let q := LInv p
  let A := L '' closedBall q 1
  let O := OpenC ∩ ball q 1
  let V := L '' O
  let w := selectedBubbleWindowMap u σ s
  have hA : IsCompact A := (isCompact_closedBall _ _).image Complex.equivRealProdCLM.continuous
  have hP : p ∈ A := ⟨q,mem_closedBall_self zero_le_one,Complex.equivRealProdCLM.apply_symm_apply p⟩
  have hqO : q ∈ O := by
    have hq : (L q).2 ∈ Ioo (0 : ℝ) 1 := by rw [Complex.equivRealProdCLM.apply_symm_apply]; exact hp
    exact ⟨hq,mem_ball_self one_pos⟩
  have hOpen : IsOpen O := (isOpen_Ioo.preimage Complex.continuous_im).inter isOpen_ball
  have hV : IsOpen V := Complex.equivRealProdCLM.toHomeomorph.isOpenMap _ hOpen
  have hVA : V ⊆ A := image_mono (fun _ hz ↦ ball_subset_closedBall hz.2)
  have hVS : V ⊆ closedStrip := by
    rintro _ ⟨z,hz,rfl⟩
    exact Ioo_subset_Icc_self hz.1
  obtain ⟨η,hη,δ,hδ,hRes⟩ := exists_native_interior_neck_residual_small_or_charged hΩ D'
    (compact_neck_euclidean_smoothEmbedding (E := E)).isEmbedding
    (compact_neck_euclidean_smoothEmbedding (E := E)).isImmersion hA
    (isCompact_univ : IsCompact (univ : Set X)) hP (mem_univ x) hθ
  refine ⟨η,hη,δ/2,half_pos hδ,?_⟩
  intro c ε ρ hc hε hρ hρ₀ hRatio a b ha hb hAnchor
  let aa (n : ℕ) := ε n*a/2
  let bb (n : ℕ) := 2*(ρ n*b)
  let P (n : ℕ) := compactSelectedInteriorPaddedMass u σ s n (c n) (ε n) (ρ n) a b < θ
  let f (n : ℕ) := selectedShiftedBubbleDensity u σ s n
  have hbb₀ : Tendsto bb atTop (𝓝 0) :=
    by simpa only [zero_mul,mul_zero] using (hρ₀.mul_const b).const_mul 2
  have hGeom : ∀ᶠ n in atTop, aa n ≤ bb n := by
    have h0 : Tendsto (fun n ↦ (ε n/ρ n)*(a/2)) atTop (𝓝 0) :=
      by simpa only [zero_mul] using hRatio.mul_const (a/2)
    filter_upwards [h0.eventually (gt_mem_nhds (by positivity : 0 < 2*b))] with n hn
    rw [show (ε n/ρ n)*(a/2) = (ε n*a/2)/ρ n by ring] at hn
    change ε n*a/2 ≤ 2*(ρ n*b)
    linarith [(div_lt_iff₀ (hρ n)).1 hn]
  have hWide : ∀ᶠ n in atTop, interiorNeckAnnulus (c n) (aa n/2) (2*bb n) ⊆ O :=
    shrinking_interior_neck_annulus_eventually_subset (a := fun n ↦ aa n/2) (b := 1)
      (hOpen.mem_nhds hqO) hc hbb₀ |>.mono (by simpa only [mul_one] using fun _ h ↦ h)
  have hAlt : ∀ᶠ n in atTop, P n ∨
      ∃ z ∈ interiorNeckAnnulus (c n) (aa n) (bb n),
        δ ≤ volume.real (ball z (‖z-c n‖/4)) + ∫ q in ball z (‖z-c n‖/4), f n q := by
    filter_upwards [hWide,hData,hAnchor,hGeom] with n hT hn hAn hG
    have hT' : IntegrableOn (localContinuationDensity D' (w n) ∘ L)
        (interiorNeckAnnulus (c n) (aa n/2) (2*bb n)) :=
      (selected_shifted_bubble_density_control u σ s n).1.integrableOn.congr_fun
        (fun z hz ↦ (hn z (hT hz)).2) (isCompact_setOf_le_norm_sub_le _ _ _).measurableSet
    have hEq : ∀ z ∈ V, LocalContinuationEquation D' (w n) z := by
      rintro _ ⟨z,hz,rfl⟩
      exact (hn z hz).1
    have hAn' : dist (compactNeckEuclideanReadback (L (c n + (bb n : ℂ)),w n (L (c n + (bb n : ℂ)))))
        (compactNeckEuclideanReadback (p,x)) < η := by
      simpa only [bb,show 2*(ρ n*b) = ρ n*(2*b) by ring] using hAn
    have hApos : 0 < aa n := half_pos (mul_pos (hε n) ha)
    rcases hRes hV hVA ((compact_bubble_window_smooth u σ s n).mono hVS |>.of_le (by simp))
        (mapsTo_univ _ _) hEq hApos hG (fun z hz ↦ mem_image_of_mem _ (hT hz)) hT' hAn' with
      hSmall|⟨z,hz,hMass⟩
    · left
      change volume.real (interiorNeckAnnulus (c n) (aa n) (bb n)) +
        (∫ z in interiorNeckAnnulus (c n) (aa n) (bb n), f n z) < θ
      have hST : interiorNeckAnnulus (c n) (aa n) (bb n) ⊆
          interiorNeckAnnulus (c n) (aa n/2) (2*bb n) := by
        intro z hz
        exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
      have hM : MeasurableSet (interiorNeckAnnulus (c n) (aa n) (bb n)) :=
        (isCompact_setOf_le_norm_sub_le _ _ _).measurableSet
      have hEqSet : (∫ z in interiorNeckAnnulus (c n) (aa n) (bb n), f n z) =
          ∫ z in interiorNeckAnnulus (c n) (aa n) (bb n), localContinuationDensity D' (w n) (L z) :=
        setIntegral_congr_fun hM (fun z hz ↦ (hn z (hT (hST hz))).2)
      rw [hEqSet]
      exact hSmall
    · right
      refine ⟨z,hz,?_⟩
      rw [setIntegral_congr_fun measurableSet_ball
        (fun q hq ↦ (hn q (hT (interiorNeckProbe_subset_wide hz hq))).2)]
      exact hMass
  by_cases hSmall : ∀ᶠ n in atTop, P n
  · exact Or.inl hSmall
  · obtain ⟨τ,hτ,z,hz⟩ := exists_native_interior_neck_charge_subsequence hbb₀ hδ hAlt hSmall
    right
    refine ⟨τ,hτ,z,hz,?_⟩
    filter_upwards [hτ.tendsto_atTop.eventually hWide] with n hT q hq
    exact (hT (interiorNeckProbe_subset_wide (hz n).1 hq)).1

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_neck_euclidean_smoothEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_neck_euclidean_smoothEmbedding

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_selected_interior_padded_mass_or_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_selected_interior_padded_mass_or_probe
