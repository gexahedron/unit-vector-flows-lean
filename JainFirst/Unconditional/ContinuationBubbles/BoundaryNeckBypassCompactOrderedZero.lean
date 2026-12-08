module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassCompact
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassOrderedZero
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentResidualPhysical
import all JainFirst.StripBubble2Separation

/-! Compact fixed-brane adapter for a finite sequence of physically signed
boundary lenses. Their mark readout needs only zero original mass of
fixed compact tests off the finite old intrusion points. -/

@[expose] public noncomputable section

open Bornology Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable ContinuationCentralEquationPassage ContinuationCentralSmallEnergy
  StripCompactness StableExtraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10500000
set_option Elab.async false

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "IX" => sphereProductModel (Dart E)
local notation "Ω" => sphereProductForm (Dart E)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IG" => ModelWithCorners.prod IR IX
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}

theorem compact_selected_boundary_ordered_readout_of_zero_clean_mass
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (shift : ℕ → ℝ) (D' : ContinuationData Ω) (upper : Bool)
    (hBrane : CompactRemovalBraneAt (if upper then L₁ else L₀)) {p : R2}
    (hp : p.2 = if upper then 1 else 0)
    (hData : CompactBubbleLocalDatum u σ shift D' p)
    {x y : X} (hx : x ∈ (if upper then L₁ else L₀))
    {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 0)) (hcR : ∀ n, (c n).im = 0)
    {m : ℕ} (hmPos : 0 < m)
    (width : Fin (m+1) → ℕ → ℝ)
    (hw : ∀ i n, 0 < width i n) (hw₀ : ∀ i, Tendsto (width i) atTop (𝓝 0))
    (hRadial : ∀ i j, i < j → RadialBelow (width i) (width j))
    (F : SignedBoundaryNeckMiddleIndex m → Finset ℂ) :
    let B := boundarySourceAffine upper p
    let w := selectedBubbleWindowMap u σ shift
    (∀ i T, IsCompact T → T ⊆ HP \ (↑(F i) : Set ℂ) →
      Tendsto (fun n ↦ ∫ z in originalNeckProbeFootprint B (shift n)
        (planeRescale (c n) (width i.1 n) '' T),
          continuationDensity D (u (σ n)).map z) atTop (𝓝 0)) →
    ∀ {parent child : ℝ → X},
      Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 x) → Tendsto child atTop (𝓝 y) →
      ∀ {rParent rChild : ℝ}, 0 < rParent →
      (∀ t ∈ Ioo 0 rParent, Tendsto (fun n ↦ w n (B (c n + ((width (Fin.last m) n*t:ℝ):ℂ))))
        atTop (𝓝 (parent t))) →
      (∀ R ≥ rChild, Tendsto (fun n ↦ w n (B (c n + ((width 0 n*R:ℝ):ℂ)))) atTop (𝓝 (child R))) →
      ∃ (τ : ℕ → ℕ), StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
        Nonempty (NativeSignedBoundaryOrderedMarkReadout B (w ∘ τ) (c ∘ τ)
          (fun i ↦ width i ∘ τ) univ (if upper then L₁ else L₀) x y F) := by
  classical
  dsimp only
  intro hVoid parent child hParent hChild rParent rChild hrParent hOut hIn
  let ρ := width (Fin.last m)
  have hρ := hw (Fin.last m)
  have hρ₀ := hw₀ (Fin.last m)
  let A := closedBall p 1
  let B := boundarySourceAffine upper p
  let w := selectedBubbleWindowMap u σ shift
  let g (n : ℕ) := selectedShiftedBubbleDensity u σ shift n ∘ LInv ∘ B
  let G := Diffeomorph.refl IG (R2 × X) ∞
  let J := continuationPhysicalGraphACS (hΩ).isNondegenerate D'
  have hA : IsCompact A := isCompact_closedBall _ _
  obtain ⟨Br,hM,hBr,hCmp,hLag,hRange⟩ := hBrane
  let _ := hM
  let _ := hBr
  let _ := hCmp
  obtain ⟨V,hV,hVA,hW,hEq,hNative,hTrace,hFull,_⟩ :=
    exists_compact_comparable_boundary_native_windows u σ shift D'
      upper hp hData hc hρ hρ₀
  obtain ⟨C,hC,U,hKU,hTame⟩ := exists_tame_open_neighborhood_of_confined_graph Ω J
    (physicalGraph_horizontal (hΩ).isNondegenerate D')
    (physicalGraph_vertical_tame (hΩ).isNondegenerate D') (hA.prod (isCompact_univ : IsCompact (univ : Set X)))
  let formG := (graphPlaneForm C hC.ne').prod Ω
  have hΩG : formG.IsSymplectic := (SymplecticForm.isSymplectic_constSmooth _).prod hΩ
  have hTame' : (U : Set (R2 × X)) ⊆ graphTameLocus formG (SmoothAlmostComplexStructure.pullback G J) := by
    intro z hz a ha
    simpa only [G,SmoothAlmostComplexStructure.pullback_refl] using hTame z hz a ha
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
  have hTrace' (n : ℕ) (q : R2) (_hq : q ∈ V n) (hq₂ : q.2 = p.2) :
      G.symm (q,w n q) ∈ range j := by
    change (q,w n q) ∈ range j
    rw [hrj]
    exact ⟨hq₂,hTrace n q hq₂⟩
  have hKU' : G.symm '' (A ×ˢ (univ : Set X)) ⊆ U := by
    rintro _ ⟨q,hq,rfl⟩
    exact hKU hq
  have hPhysical : ∀ᶠ n in atTop,
      MapsTo B (HP ∩ ball (c n) (1*ρ n)) (V n) := by
    filter_upwards [hFull (closedBall (0:ℂ) 1) (isCompact_closedBall _ _)] with n hn z hz
    let z' : ℂ := (ρ n)⁻¹ • (z-c n)
    have hzNorm : ‖z-c n‖ < ρ n := by
      simpa only [one_mul,dist_eq_norm] using mem_ball.1 hz.2
    have hzC : z' ∈ closedBall (0:ℂ) 1 := by
      change (ρ n)⁻¹ • (z-c n) ∈ closedBall (0:ℂ) 1
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hρ n)),
        ← div_eq_inv_mul]
      exact (div_le_iff₀ (hρ n)).2 (by simpa only [one_mul] using hzNorm.le)
    have heq : planeRescale (c n) (ρ n) z' = z := by
      change c n + ρ n • ((ρ n)⁻¹ • (z-c n)) = z
      rw [smul_smul,mul_inv_cancel₀ (hρ n).ne',one_smul]
      abel
    have hh := (hn hzC).2
    change B (planeRescale (c n) (ρ n) z') ∈ V n at hh
    rw [heq] at hh
    exact hh
  have hHg : MeasurePreserving (LInv ∘ B) :=
    Complex.volume_preserving_equiv_real_prod.symm.comp (measurePreserving_boundarySourceAffine upper p)
  have hHE : MeasurableEmbedding (LInv ∘ B) :=
    Complex.measurableEquivRealProd.symm.measurableEmbedding.comp (measurableEmbedding_boundarySourceAffine upper p)
  have hg (n : ℕ) : Integrable (g n) :=
    (hHg.integrable_comp_emb hHE).2 (selected_shifted_bubble_density_control u σ shift n).1
  have hNative' (n : ℕ) (z : ℂ) (hz : B z ∈ openStrip ∩ V n) :
      g n z = localContinuationDensity D' (w n) (B z) := hNative n _ hz
  have hVoid' (i : SignedBoundaryNeckMiddleIndex m) (T : Set ℂ) (hTC : IsCompact T)
      (hTdom : T ⊆ HP \ (↑(F i) : Set ℂ)) :
      Tendsto (fun n ↦ ∫ z in StripCompactness.affineFootprint (c n) (width i.1 n) T,g n z)
        atTop (𝓝 0) := by
    obtain ⟨R,hR⟩ := hTC.isBounded.subset_closedBall (0:ℂ)
    have hScale : Tendsto (fun n ↦ width i.1 n * R) atTop (𝓝 0) := by
      simpa only [zero_mul] using (hw₀ i.1).mul_const R
    have hFoot : ∀ᶠ n in atTop,
        MapsTo B (StripCompactness.affineFootprint (c n) (width i.1 n) T) closedStrip := by
      filter_upwards [hScale.eventually (gt_mem_nhds (half_pos one_pos)),
        hc.eventually (ball_mem_nhds 0 (half_pos one_pos))] with n hnScale hnC z hz
      have hz' : z ∈ planeRescale (c n) (width i.1 n) '' T := by
        simpa only [StripCompactness.affineFootprint,planeRescale] using hz
      obtain ⟨q,hq,rfl⟩ := hz'
      have hnC' : ‖c n‖ < 1/2 := mem_ball_zero_iff.1 hnC
      have hNorm : ‖width i.1 n • q‖ ≤ width i.1 n * R := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hw _ _)]
        exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 (hR hq)) (hw _ _).le
      apply boundarySourceAffine_mem_strip upper hp (le_refl 1)
      refine ⟨?_,mem_ball_zero_iff.2 ((norm_add_le (c n) (width i.1 n • q)).trans_lt (by linarith))⟩
      change 0 ≤ (planeRescale (c n) (width i.1 n) q).im
      simp only [planeRescale,add_im,hcR,Complex.smul_im,smul_eq_mul,zero_add]
      exact mul_nonneg (hw _ _).le (hTdom hq).1
    have hVoidPhysical : Tendsto (fun n ↦ ∫ z in originalNeckProbeFootprint B (shift n)
        (StripCompactness.affineFootprint (c n) (width i.1 n) T),
          continuationDensity D (u (σ n)).map z) atTop (𝓝 0) := by
      simpa only [StripCompactness.affineFootprint,planeRescale] using hVoid i T hTC hTdom
    refine hVoidPhysical.congr' ?_
    filter_upwards [hFoot] with n hn
    exact (integral_original_neck_probe u σ shift n
      (measurePreserving_boundarySourceAffine upper p) (measurableEmbedding_boundarySourceAffine upper p) hn).symm
  obtain ⟨τ,hτ,hOrigin,⟨R⟩⟩ :=
    exists_native_signed_boundary_ordered_readout_of_zero_clean_mass hmPos hσ
      (hΩ).isNondegenerate D' G hΩG U hTame' hj hcj
      (compact_neck_euclidean_smoothEmbedding (E := E)) hA isCompact_univ hKU'
      upper hp (mem_closedBall_self zero_le_one) (mem_univ x) (mem_univ y) hpL
      hV hVA hW (fun _ ↦ mapsTo_univ _ _) hEq hTrace' hc hcR width hw hw₀ hRadial one_pos
      hPhysical hg hNative' F hVoid' (mapsTo_univ _ _) (mapsTo_univ _ _)
      hParent hChild hrParent hOut hIn
  refine ⟨τ,hτ,hOrigin,⟨⟨R.mark,R.first,R.last,R.confined,?_,R.ghost,R.outer,R.inner⟩⟩⟩
  have hLabel {z : X} (hh : G.symm (p,z) ∈ range j) : z ∈ (if upper then L₁ else L₀) := by
    change (p,z) ∈ range j at hh
    rw [hrj] at hh
    exact hh.2
  exact fun i hi ↦ hLabel (R.label i hi)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_selected_boundary_ordered_readout_of_zero_clean_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_selected_boundary_ordered_readout_of_zero_clean_mass
