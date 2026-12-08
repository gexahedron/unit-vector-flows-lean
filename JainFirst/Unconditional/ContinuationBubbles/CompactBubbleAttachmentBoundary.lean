module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentInterior
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckAttachmentNative
import all JainFirst.Floer.Strip
import all JainFirst.StripCompactnessRescaling

/-! On a compact selected closed edge, the padded annulus is measured
in the actual signed coordinate (upper rotation retained). The true
fixed brane gives the exact product graph boundary. -/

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

/-- Signed original source area and translated native energy. Boundary
values do not change the integral, and the upper branch keeps the
orientation-preserving half-turn. -/
def compactSelectedBoundaryPaddedMass
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (s : ℕ → ℝ) (upper : Bool) (p : R2)
    (n : ℕ) (c : ℂ) (ε ρ a b : ℝ) : ℝ :=
  let T := boundaryNeckHalfAnnulus c (ε*a/2) (2*(ρ*b))
  volume.real T + ∫ z in T, selectedShiftedBubbleDensity u σ s n (LInv (boundarySourceAffine upper p z))

/-- The actual compact pair supplies all local analytic and brane inputs
for the boundary attachment. Only original padded mass and values on the
actual selected neck rays enter the no-neck comparison. -/
theorem exists_compact_selected_boundary_neck_attachment
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (s : ℕ → ℝ) (D' : ContinuationData Ω)
    (upper : Bool)
    (hBrane : CompactRemovalBraneAt (if upper then L₁ else L₀))
    {p : R2} (hp : p.2 = if upper then 1 else 0)
    (hData : CompactBubbleLocalDatum u σ s D' p) {x : X} (hx : x ∈ (if upper then L₁ else L₀)) :
    let e := compactNeckEuclideanReadback (E := E)
    let w := selectedBubbleWindowMap u σ s
    let B := boundarySourceAffine upper p
    ∃ η > 0, ∃ θ > 0,
      ∀ {c : ℕ → ℂ} {ε ρ : ℕ → ℝ},
      Tendsto c atTop (𝓝 0) → (∀ n, 0 < ε n) → (∀ n, 0 < ρ n) →
      Tendsto ε atTop (𝓝 0) → Tendsto ρ atTop (𝓝 0) →
      Tendsto (fun n ↦ ε n / ρ n) atTop (𝓝 0) → (∀ n, (c n).im = 0) →
      ∀ {a b : ℝ}, 0 < a → 0 < b →
      (∀ᶠ n in atTop, compactSelectedBoundaryPaddedMass u σ s upper p n (c n) (ε n) (ρ n) a b < θ) →
      (∀ᶠ n in atTop, let z := B (c n + (ρ n*b : ℝ)); dist (e (z,w n z)) (e (p,x)) < η) →
      ∀ {parent child : ℝ → X} {y : X},
      Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 x) → Tendsto child atTop (𝓝 y) →
      (∀ t ∈ Ioo 0 (2*b/3), Tendsto (fun n ↦ w n (B (c n + (ρ n*t : ℝ)))) atTop (𝓝 (parent t))) →
      (∀ R ≥ 2*a, Tendsto (fun n ↦ w n (B (c n + (ε n*R : ℝ)))) atTop (𝓝 (child R))) →
      x = y := by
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
  obtain ⟨η,hη,θ,hθ,hMatch⟩ := exists_native_signed_boundary_neck_attachment (hΩ).isNondegenerate D'
    G hΩG U hTame' hj hcj (compact_neck_euclidean_embedding (E := E)).1
    (compact_neck_euclidean_embedding (E := E)).2 hA isCompact_univ hKU' upper hp hpA (mem_univ x) hpL
  refine ⟨η,hη,θ,hθ,?_⟩
  intro c ε ρ hc hε hρ hε₀ hρ₀ hRatio hReal a b ha hb hMass hAnchor parent child y hParent hChild hOut hIn
  let Ainv := Complex.measurableEquivRealProd.symm
  let g : ℂ → ℂ := Ainv ∘ B
  have hMP : MeasurePreserving g :=
    Complex.volume_preserving_equiv_real_prod.symm.comp (measurePreserving_boundarySourceAffine upper p)
  have hMe : MeasurableEmbedding g :=
    Ainv.measurableEmbedding.comp (measurableEmbedding_boundarySourceAffine upper p)
  have hPadded : ∀ᶠ n in atTop,
      let T := boundaryNeckHalfAnnulus (c n) (ε n*a/2) (2*(ρ n*b))
      ∃ V' : Set R2, IsOpen V' ∧ V' ⊆ A ∧ ContMDiffOn IR I ∞ (w n) (closedStrip ∩ V') ∧
        MapsTo (w n) (closedStrip ∩ V') univ ∧ T ⊆ ball (0 : ℂ) 1 ∧ MapsTo B T V' ∧
        (∀ q ∈ openStrip ∩ V', LocalContinuationEquation D' (w n) q) ∧
        (∀ q ∈ V', q.2 = p.2 → G.symm (q,w n q) ∈ range j) ∧
        IntegrableOn (localContinuationDensity D' (w n) ∘ B) T ∧
        volume.real T + (∫ z in T,localContinuationDensity D' (w n) (B z)) < θ := by
    filter_upwards [hData,hMass,shrinking_interior_neck_annulus_eventually_subset
      (a := fun n ↦ ε n*a/2) (b := b) (hO.mem_nhds hOne) hc hρ₀] with n hn hm hTO
    let T := boundaryNeckHalfAnnulus (c n) (ε n*a/2) (2*(ρ n*b))
    have hT : MeasurableSet T := (boundaryNeckHalfAnnulus_isCompact _ _ _).measurableSet
    have hTO' : T ⊆ O := fun z hz ↦ hTO hz.2
    have hEq (q : R2) (hq : q ∈ openStrip ∩ V) : LocalContinuationEquation D' (w n) q := by
      have hq' : LInv q ∈ (Complex.im ⁻¹' Ioo (0 : ℝ) 1) ∩ ball (LInv p) 1 := by
        refine ⟨?_,hq.2.2⟩
        change (L (LInv q)).2 ∈ Ioo (0 : ℝ) 1
        rw [Complex.equivRealProdCLM.apply_symm_apply]
        exact hq.1
      simpa only [Complex.equivRealProdCLM.apply_symm_apply] using (hn _ hq').1
    have hEqAE : (selectedShiftedBubbleDensity u σ s n ∘ g) =ᵐ[volume.restrict T]
        (localContinuationDensity D' (w n) ∘ B) := by
      have hNe : ∀ᵐ z ∂volume.restrict T, z.im ≠ 0 :=
        ae_mono Measure.restrict_le_self Complex.ae_im_ne_zero
      filter_upwards [ae_restrict_mem hT,hNe] with z hz hne
      have hIm : 0 < z.im := lt_of_le_of_ne hz.1 (Ne.symm hne)
      have hz' : B z ∈ openStrip := boundarySourceAffine_mem_openStrip upper hp le_rfl (hTO' hz).1 hIm
      have hzB : LInv (B z) ∈ (Complex.im ⁻¹' Ioo (0 : ℝ) 1) ∩ ball (LInv p) 1 := by
        refine ⟨?_,(hTO' hz).2.2⟩
        change (L (LInv (B z))).2 ∈ Ioo (0 : ℝ) 1
        rw [Complex.equivRealProdCLM.apply_symm_apply]
        exact hz'
      change selectedShiftedBubbleDensity u σ s n (LInv (B z)) = localContinuationDensity D' (w n) (B z)
      simpa only [Complex.equivRealProdCLM.apply_symm_apply] using (hn _ hzB).2
    have hInt := ((hMP.integrable_comp_emb hMe).2
      (selected_shifted_bubble_density_control u σ s n).1).integrableOn (s := T)
    refine ⟨V,hV,hVA,(compact_bubble_window_smooth u σ s n).mono inter_subset_left,
      mapsTo_univ _ _,fun _ hz ↦ (hTO' hz).1,fun _ hz ↦ (hTO' hz).2,hEq,?_,hInt.congr hEqAE,?_⟩
    · intro q hq hqp
      change (q,w n q) ∈ range j
      rw [hrj]
      refine ⟨hqp,?_⟩
      have hz : (LInv q).im = if upper then 1 else 0 := by
        change (L (LInv q)).2 = _
        rw [Complex.equivRealProdCLM.apply_symm_apply,hqp,hp]
      simpa only [compactSelectedPhysicalGraph,Function.comp_apply,fixedPhysicalGraph,
        Complex.equivRealProdCLM.apply_symm_apply] using compact_bubble_window_trace u σ s n (LInv q) upper hz
    · change volume.real T + (∫ z in T, (localContinuationDensity D' (w n) ∘ B) z) < θ
      rw [← integral_congr_ae hEqAE]
      exact hm
  exact hMatch hc hε hρ hε₀ hρ₀ hRatio hReal ha hb hPadded hAnchor
    (mapsTo_univ _ _) (mapsTo_univ _ _) (mem_univ y) hParent hChild hOut hIn

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_compact_selected_boundary_neck_attachment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_compact_selected_boundary_neck_attachment
