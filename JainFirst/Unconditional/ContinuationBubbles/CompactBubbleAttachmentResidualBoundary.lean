module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentBoundary
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentResidualInterior
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckResidualNative
import all JainFirst.Floer.Strip
import all JainFirst.StripCompactnessRescaling

/-! The selected compact half-annulus residual alternative, with actual fixed traces and signed source. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable ContinuationCentralEquationPassage
  ContinuationCentralSmallEnergy StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7900000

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
local notation "HP" => boundaryHalfPlane

variable {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval, Dart E → UnitSphere)}

/-- On an actual compact fixed edge, the alternative gives either
eventually small original padded mass, or actual positively charged
half-balls on a strict original refinement. The upper rotation is not
discarded, and the balls stay in the closed physical strip. -/
theorem compact_selected_boundary_padded_mass_or_probe
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (s : ℕ → ℝ) (D' : ContinuationData Ω)
    (upper : Bool) (hBrane : CompactRemovalBraneAt (if upper then L₁ else L₀))
    {p : R2} (hp : p.2 = if upper then 1 else 0)
    (hData : CompactBubbleLocalDatum u σ s D' p) {x : X}
    (hx : x ∈ (if upper then L₁ else L₀)) {θ : ℝ} (hθ : 0 < θ) :
    let e := compactNeckEuclideanReadback (E := E)
    let w := selectedBubbleWindowMap u σ s
    let B := boundarySourceAffine upper p
    ∃ η > 0, ∃ δ > 0,
      ∀ {c : ℕ → ℂ} {ε ρ : ℕ → ℝ},
      Tendsto c atTop (𝓝 0) → (∀ n, 0 < ε n) → (∀ n, 0 < ρ n) →
      Tendsto ρ atTop (𝓝 0) → Tendsto (fun n ↦ ε n / ρ n) atTop (𝓝 0) →
      (∀ n, (c n).im = 0) →
      ∀ {a b : ℝ}, 0 < a → 0 < b →
      (∀ᶠ n in atTop, let z := B (c n + (ρ n*(2*b) : ℝ)); dist (e (z,w n z)) (e (p,x)) < η) →
      (∀ᶠ n in atTop, compactSelectedBoundaryPaddedMass u σ s upper p n (c n) (ε n) (ρ n) a b < θ) ∨
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ z : ℕ → ℂ,
        ∀ n, z n ∈ boundaryNeckHalfAnnulus (c (τ n)) (ε (τ n)*a/2) (2*(ρ (τ n)*b)) ∧
          MapsTo B (boundaryNeckProbe (c (τ n)) (z n)) closedStrip ∧
          δ ≤ ∫ q in boundaryNeckProbe (c (τ n)) (z n),
            selectedShiftedBubbleDensity u (σ ∘ τ) (s ∘ τ) n (LInv (B q)) := by
  classical
  obtain ⟨Br,hM,hBr,hCmp,hLag,hRange⟩ := hBrane
  let _ := hM
  let _ := hBr
  let _ := hCmp
  let A := closedBall p 1
  let V := ball p 1 ∩ LInv ⁻¹' ball (LInv p) 1
  let O := ball (0 : ℂ) 1 ∩ (boundarySourceAffine upper p) ⁻¹' V
  let B := boundarySourceAffine upper p
  let w := selectedBubbleWindowMap u σ s
  let e := compactNeckEuclideanReadback (E := E)
  let G := Diffeomorph.refl IG (R2 × X) ∞
  let J := continuationPhysicalGraphACS (hΩ).isNondegenerate D'
  have hV : IsOpen V := isOpen_ball.inter (isOpen_ball.preimage Complex.equivRealProdCLM.symm.continuous)
  have hVA : V ⊆ A := fun _ hz ↦ ball_subset_closedBall hz.1
  have hpA : p ∈ A := mem_closedBall_self zero_le_one
  have hBcont : Continuous B := (boundarySourceAffine_smooth upper p).continuous
  have hOne : (0 : ℂ) ∈ O := ⟨mem_ball_self one_pos,by
    change B 0 ∈ V
    rw [show B 0 = p from boundarySourceAffine_zero upper p]
    exact ⟨mem_ball_self one_pos,mem_ball_self one_pos⟩⟩
  have hO : IsOpen O := isOpen_ball.inter (hV.preimage hBcont)
  have hA : IsCompact A := isCompact_closedBall _ _
  obtain ⟨C,hC,U,hKU,hTame⟩ := exists_tame_open_neighborhood_of_confined_graph Ω J
    (physicalGraph_horizontal (hΩ).isNondegenerate D')
    (physicalGraph_vertical_tame (hΩ).isNondegenerate D') (hA.prod (isCompact_univ : IsCompact (univ : Set X)))
  let formG := (graphPlaneForm C hC.ne').prod Ω
  have hΩG : formG.IsSymplectic := (SymplecticForm.isSymplectic_constSmooth _).prod hΩ
  let j := Prod.map (graphBoundaryLine p.2) Br.embedding
  have hj : hΩG.isNondegenerate.IsLagrangianEmbedding (𝓘(ℝ).prod Br.model) j :=
    graphProductLabel_isLagrangian C hC.ne' p.2 (hΩ).isNondegenerate hLag
  have hcj : IsClosed (range j) :=
    graphProductLabel_closed p.2 (isCompact_range hLag.isImmersion.contMDiff.continuous).isClosed
  have hrj : range j = {q : R2 | q.2 = p.2} ×ˢ (if upper then L₁ else L₀) := by
    rw [show j = _ from rfl,graphProductLabel_range]
    change _ ×ˢ Br.support = _
    rw [hRange]
  have hpL : G.symm (p,x) ∈ range j := by
    change (p,x) ∈ range j
    rw [hrj]
    exact ⟨rfl,hx⟩
  have hTame' : ∀ z ∈ U, ∀ v ≠ 0, 0 < formG.eval₂ z v
      (SmoothAlmostComplexStructure.pullback G J z v) := by
    simpa only [G,SmoothAlmostComplexStructure.pullback_refl] using hTame
  have hKU' : G.symm '' (A ×ˢ (univ : Set X)) ⊆ U := by
    rintro _ ⟨q,hq,rfl⟩
    exact hKU hq
  obtain ⟨η,hη,hAltNative⟩ := exists_native_boundary_neck_small_area_or_charged_ball
    (hΩ).isNondegenerate D' G hΩG U hTame' hj hcj
    (compact_neck_euclidean_smoothEmbedding (E := E)) hA isCompact_univ hKU' upper hp hpA
    (mem_univ x) hpL
  obtain ⟨δ,hδ,hAltNative'⟩ := hAltNative hθ
  refine ⟨η,hη,δ/2,half_pos hδ,?_⟩
  intro c ε ρ hc hε hρ hρ₀ hRatio hReal a b ha hb hAnchor
  let aa (n : ℕ) := ε n*a/2
  let bb (n : ℕ) := 2*(ρ n*b)
  let P (n : ℕ) := compactSelectedBoundaryPaddedMass u σ s upper p n (c n) (ε n) (ρ n) a b < θ
  let Ainv := Complex.measurableEquivRealProd.symm
  let g : ℂ → ℂ := Ainv ∘ B
  let f (n : ℕ) := selectedShiftedBubbleDensity u σ s n ∘ g
  have hMP : MeasurePreserving g :=
    Complex.volume_preserving_equiv_real_prod.symm.comp (measurePreserving_boundarySourceAffine upper p)
  have hMe : MeasurableEmbedding g :=
    Ainv.measurableEmbedding.comp (measurableEmbedding_boundarySourceAffine upper p)
  have hbb₀ : Tendsto bb atTop (𝓝 0) :=
    by simpa only [zero_mul,mul_zero] using (hρ₀.mul_const b).const_mul 2
  have hGeom : ∀ᶠ n in atTop, aa n ≤ bb n := by
    have h0 : Tendsto (fun n ↦ (ε n/ρ n)*(a/2)) atTop (𝓝 0) :=
      by simpa only [zero_mul] using hRatio.mul_const (a/2)
    filter_upwards [h0.eventually (gt_mem_nhds (by positivity : 0 < 2*b))] with n hn
    rw [show (ε n/ρ n)*(a/2) = (ε n*a/2)/ρ n by ring] at hn
    change ε n*a/2 ≤ 2*(ρ n*b)
    linarith [(div_lt_iff₀ (hρ n)).1 hn]
  have hWide : ∀ᶠ n in atTop, boundaryNeckHalfAnnulus (c n) (aa n/2) (2*bb n) ⊆ O := by
    filter_upwards [shrinking_interior_neck_annulus_eventually_subset
      (a := fun n ↦ aa n/2) (b := 1) (hO.mem_nhds hOne) hc hbb₀] with n hn z hz
    rw [mul_one] at hn
    exact hn hz.2
  have hAlt : ∀ᶠ n in atTop, P n ∨
      ∃ z ∈ boundaryNeckHalfAnnulus (c n) (aa n) (bb n),
        δ ≤ volume.real (boundaryNeckProbe (c n) z) + ∫ q in boundaryNeckProbe (c n) z, f n q := by
    filter_upwards [hWide,hData,hAnchor,hGeom] with n hT hn hAn hG
    let T := boundaryNeckHalfAnnulus (c n) (aa n/2) (2*bb n)
    have hTMeas : MeasurableSet T := (boundaryNeckHalfAnnulus_isCompact _ _ _).measurableSet
    have hEq (q : R2) (hq : q ∈ openStrip ∩ V) : LocalContinuationEquation D' (w n) q := by
      have hq' : LInv q ∈ (Complex.im ⁻¹' Ioo (0 : ℝ) 1) ∩ ball (LInv p) 1 := by
        refine ⟨?_,hq.2.2⟩
        change (L (LInv q)).2 ∈ Ioo (0 : ℝ) 1
        rw [Complex.equivRealProdCLM.apply_symm_apply]
        exact hq.1
      simpa only [Complex.equivRealProdCLM.apply_symm_apply] using (hn _ hq').1
    have hTr (q : R2) (_ : q ∈ V) (hqp : q.2 = p.2) : G.symm (q,w n q) ∈ range j := by
      change (q,w n q) ∈ range j
      rw [hrj]
      refine ⟨hqp,?_⟩
      have hz : (LInv q).im = if upper then 1 else 0 := by
        change (L (LInv q)).2 = _
        rw [Complex.equivRealProdCLM.apply_symm_apply,hqp,hp]
      simpa only [compactSelectedPhysicalGraph,Function.comp_apply,fixedPhysicalGraph,
        Complex.equivRealProdCLM.apply_symm_apply] using compact_bubble_window_trace u σ s n (LInv q) upper hz
    have hEqAE : f n =ᵐ[volume.restrict T] (localContinuationDensity D' (w n) ∘ B) := by
      have hNe : ∀ᵐ z ∂volume.restrict T, z.im ≠ 0 :=
        ae_mono Measure.restrict_le_self Complex.ae_im_ne_zero
      filter_upwards [ae_restrict_mem hTMeas,hNe] with z hz hne
      have hIm : 0 < z.im := lt_of_le_of_ne hz.1 (Ne.symm hne)
      have hz' : B z ∈ openStrip := boundarySourceAffine_mem_openStrip upper hp le_rfl (hT hz).1 hIm
      have hzB : LInv (B z) ∈ (Complex.im ⁻¹' Ioo (0 : ℝ) 1) ∩ ball (LInv p) 1 := by
        refine ⟨?_,(hT hz).2.2⟩
        change (L (LInv (B z))).2 ∈ Ioo (0 : ℝ) 1
        rw [Complex.equivRealProdCLM.apply_symm_apply]
        exact hz'
      change selectedShiftedBubbleDensity u σ s n (LInv (B z)) = localContinuationDensity D' (w n) (B z)
      simpa only [Complex.equivRealProdCLM.apply_symm_apply] using (hn _ hzB).2
    have hInt := (((hMP.integrable_comp_emb hMe).2
      (selected_shifted_bubble_density_control u σ s n).1).integrableOn (s := T)).congr hEqAE
    have hAn' : dist (compactNeckEuclideanReadback (B (c n + (bb n : ℂ)),w n (B (c n + (bb n : ℂ)))))
        (compactNeckEuclideanReadback (p,x)) < η := by
      simpa only [bb,show 2*(ρ n*b) = ρ n*(2*b) by ring] using hAn
    have hApos : 0 < aa n := half_pos (mul_pos (hε n) ha)
    have hAECmp (A' : Set ℂ) (hA' : A' ⊆ T) : f n =ᵐ[volume.restrict A']
        (localContinuationDensity D' (w n) ∘ B) := ae_mono (Measure.restrict_mono hA' le_rfl) hEqAE
    rcases hAltNative' hV hVA ((compact_bubble_window_smooth u σ s n).mono inter_subset_left)
        (mapsTo_univ _ _) hEq hTr (hReal n) hApos hG (fun z hz ↦ (hT hz).1)
        (fun z hz ↦ (hT hz).2) hInt hAn' with hSmall|⟨z,hz,hMass⟩
    · left
      let S := boundaryNeckHalfAnnulus (c n) (aa n) (bb n)
      change volume.real S + (∫ z in S, f n z) < θ
      have hST : S ⊆ T := by
        intro z hz
        exact ⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
      rw [integral_congr_ae (hAECmp S hST)]
      exact hSmall
    · right
      refine ⟨z,hz,?_⟩
      rw [integral_congr_ae (hAECmp _ (boundaryNeckProbe_subset_wide hz))]
      exact hMass
  by_cases hSmall : ∀ᶠ n in atTop, P n
  · exact Or.inl hSmall
  · obtain ⟨τ,hτ,z,hz⟩ := exists_native_boundary_neck_charge_subsequence hbb₀ hδ hWide hAlt hSmall
    right
    refine ⟨τ,hτ,z,?_⟩
    intro n
    have hCont : MapsTo B (boundaryNeckProbe (c (τ n)) (z n)) closedStrip := by
      intro q hq
      exact boundarySourceAffine_mem_strip upper hp le_rfl
        ⟨hq.1,((hz n).1 (boundaryNeckProbe_subset_wide (hz n).2.1 hq)).1⟩
    exact ⟨(hz n).2.1,hCont,(hz n).2.2⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_selected_boundary_padded_mass_or_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_selected_boundary_padded_mass_or_probe
