module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleRootPackingSelected
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentContinuation
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentRayReadout
import all JainFirst.Floer.Strip
import all JainFirst.StripCompactnessRescaling

/-! The checked padded interior neck estimate on the actual compact
selected continuation strip. Only the native padded mass uncertainty is
left; the original local coefficient, map and source area are literal. -/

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

/-- Only the metric comparison at the outer anchor is computed in an
equivalent Euclidean ambient norm. The native map and its energy are
unchanged. -/
abbrev CompactNeckAmbient (E : Type) [Fintype E] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ ((ℝ × ℝ) × (Dart E → Vec3))))

def compactNeckEuclideanEquiv : (R2 × Y) ≃L[ℝ] CompactNeckAmbient E :=
  ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm

def compactNeckEuclideanReadback : R2 × X → CompactNeckAmbient E :=
  (compactNeckEuclideanEquiv (E := E) : R2 × Y → CompactNeckAmbient E) ∘ Prod.map id ι

theorem compact_neck_euclidean_embedding :
    IsEmbedding (compactNeckEuclideanReadback (E := E)) ∧
      ContMDiff IG 𝓘(ℝ, CompactNeckAmbient E) ∞ (compactNeckEuclideanReadback (E := E)) := by
  let e := compactNeckEuclideanEquiv (E := E)
  exact ⟨e.toHomeomorph.isEmbedding.comp (compact_bubble_graph_embedding (E := E)).isEmbedding,
    e.contDiff.contMDiff.comp (compact_bubble_graph_embedding (E := E)).isImmersion.contMDiff⟩

/-- An arbitrary padded annulus fits the fixed local source eventually,
as soon as its true child centre and outer scale have the required limits. -/
theorem shrinking_interior_neck_annulus_eventually_subset
    {c : ℕ → ℂ} {ρ a : ℕ → ℝ} {b : ℝ} {z₀ : ℂ} {O : Set ℂ}
    (hO : O ∈ 𝓝 z₀) (hc : Tendsto c atTop (𝓝 z₀)) (hρ : Tendsto ρ atTop (𝓝 0)) :
    ∀ᶠ n in atTop, interiorNeckAnnulus (c n) (a n) (2*(ρ n*b)) ⊆ O := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.1 hO
  have hρ' : Tendsto (fun n ↦ 2*(ρ n*b)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul,mul_zero] using (hρ.mul_const b).const_mul 2
  filter_upwards [hc.eventually (ball_mem_nhds z₀ (half_pos hr)),
    hρ'.eventually (Iio_mem_nhds (half_pos hr))] with n hn hn' z hz
  apply hsub
  apply mem_ball.2
  have hzn : dist z (c n) ≤ 2*(ρ n*b) := by
    rw [dist_eq_norm]
    exact hz.2
  exact (dist_triangle z (c n) z₀).trans_lt (by linarith [mem_ball.1 hn])

/-- The padded neck price in exactly the complex selected source:
Euclidean source area plus the translated actual physical native energy. -/
def compactSelectedInteriorPaddedMass
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (s : ℕ → ℝ) (n : ℕ) (c : ℂ) (ε ρ a b : ℝ) : ℝ :=
  let T := interiorNeckAnnulus c (ε*a/2) (2*(ρ*b))
  volume.real T + ∫ z in T, selectedShiftedBubbleDensity u σ s n z

/-- Exact interior matching for the original selected compact maps. All
analytic geometry besides actual small padded native mass and the outer
anchor is produced from the true compact target and the chosen local
datum. In particular a signed end is used only on its exact collar. -/
theorem exists_compact_selected_interior_neck_attachment
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (s : ℕ → ℝ) (D' : ContinuationData Ω)
    {p : R2} (hp : p ∈ openStrip) (hData : CompactBubbleLocalDatum u σ s D' p) (x : X) :
    let e := compactNeckEuclideanReadback (E := E)
    let w := selectedBubbleWindowMap u σ s
    ∃ η > 0, ∃ θ > 0,
      ∀ {c : ℕ → ℂ} {ε ρ : ℕ → ℝ},
      Tendsto c atTop (𝓝 (LInv p)) → (∀ n, 0 < ε n) → (∀ n, 0 < ρ n) →
      Tendsto ε atTop (𝓝 0) → Tendsto ρ atTop (𝓝 0) →
      Tendsto (fun n ↦ ε n / ρ n) atTop (𝓝 0) →
      ∀ {a b : ℝ}, 0 < a → 0 < b →
      (∀ᶠ n in atTop, compactSelectedInteriorPaddedMass u σ s n (c n) (ε n) (ρ n) a b < θ) →
      (∀ᶠ n in atTop, let z := L (c n + (ρ n*b : ℝ));
        dist (e (z,w n z)) (e (p,x)) < η) →
      ∀ {parent child : ℝ → X} {y : X},
      Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 x) → Tendsto child atTop (𝓝 y) →
      (∀ t ∈ Ioo 0 (2*b/3), Tendsto (fun n ↦ w n (L (c n + (ρ n*t : ℝ)))) atTop (𝓝 (parent t))) →
      (∀ R ≥ 2*a, Tendsto (fun n ↦ w n (L (c n + (ε n*R : ℝ)))) atTop (𝓝 (child R))) →
      x = y := by
  let q := LInv p
  let A := L '' closedBall q 1
  let O := OpenC ∩ ball q 1
  let V := L '' O
  let e := compactNeckEuclideanReadback (E := E)
  let w := selectedBubbleWindowMap u σ s
  have hA : IsCompact A := (isCompact_closedBall _ _).image Complex.equivRealProdCLM.continuous
  have hP : p ∈ A := ⟨q,mem_closedBall_self zero_le_one,Complex.equivRealProdCLM.apply_symm_apply p⟩
  have hqO : q ∈ O := by
    have hq : (L q).2 ∈ Ioo (0 : ℝ) 1 := by rw [Complex.equivRealProdCLM.apply_symm_apply]; exact hp
    exact ⟨hq,mem_ball_self one_pos⟩
  have hOpen : IsOpen O := ((isOpen_Ioo.preimage Complex.continuous_im).inter isOpen_ball)
  have hV : IsOpen V := Complex.equivRealProdCLM.toHomeomorph.isOpenMap _ hOpen
  have hVA : V ⊆ A := image_mono (fun _ hz ↦ ball_subset_closedBall hz.2)
  have hVS : V ⊆ closedStrip := by
    rintro _ ⟨z,hz,rfl⟩
    exact Ioo_subset_Icc_self hz.1
  obtain ⟨η,hη,θ,hθ,hMatch⟩ := exists_native_interior_neck_attachment hΩ D'
    (compact_neck_euclidean_embedding (E := E)).1
    (compact_neck_euclidean_embedding (E := E)).2 hA
    (isCompact_univ : IsCompact (univ : Set X)) hP (mem_univ x)
  refine ⟨η,hη,θ,hθ,?_⟩
  intro c ε ρ hc hε hρ hε₀ hρ₀ hRatio a b ha hb hMass hAnchor parent child y hParent hChild hOut hIn
  have hPadded : ∀ᶠ n in atTop,
      let T := interiorNeckAnnulus (c n) (ε n*a/2) (2*(ρ n*b))
      ∃ U : Set R2, IsOpen U ∧ U ⊆ A ∧ ContMDiffOn IR I 3 (w n) U ∧
        MapsTo (w n) U (univ : Set X) ∧ MapsTo L T U ∧
        (∀ z ∈ U, LocalContinuationEquation D' (w n) z) ∧
        IntegrableOn (localContinuationDensity D' (w n) ∘ L) T ∧
        volume.real T + (∫ z in T, localContinuationDensity D' (w n) (L z)) < θ := by
    filter_upwards [hData,hMass,shrinking_interior_neck_annulus_eventually_subset
      (a := fun n ↦ ε n*a/2) (b := b) (hOpen.mem_nhds hqO) hc hρ₀] with n hn hm hTO
    let T := interiorNeckAnnulus (c n) (ε n*a/2) (2*(ρ n*b))
    have hT : MeasurableSet T := (isCompact_setOf_le_norm_sub_le _ _ _).measurableSet
    have hEq (z : ℂ) (hz : z ∈ T) :
        selectedShiftedBubbleDensity u σ s n z = localContinuationDensity D' (w n) (L z) :=
      (hn z (hTO hz)).2
    have hInt := (selected_shifted_bubble_density_control u σ s n).1.integrableOn (s := T)
    refine ⟨V,hV,hVA,((compact_bubble_window_smooth u σ s n).mono hVS).of_le (by simp),
      mapsTo_univ _ _,fun z hz ↦ mem_image_of_mem _ (hTO hz),?_,?_,?_⟩
    · rintro _ ⟨z,hz,rfl⟩
      exact (hn z hz).1
    · exact hInt.congr_fun hEq hT
    · rw [← setIntegral_congr_fun hT hEq]
      exact hm
  exact hMatch hc hε hρ hε₀ hρ₀ hRatio ha hb hPadded hAnchor (mem_univ y)
    (fun _ ↦ mem_univ _) (fun _ ↦ mem_univ _) hParent hChild hOut hIn

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.shrinking_interior_neck_annulus_eventually_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.shrinking_interior_neck_annulus_eventually_subset

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_compact_selected_interior_neck_attachment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_compact_selected_interior_neck_attachment
