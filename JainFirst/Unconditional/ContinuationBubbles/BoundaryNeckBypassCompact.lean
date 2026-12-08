module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableBoundaryData
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassPaid
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassPaidPhysical
import all JainFirst.StripCompactnessRescaling

/-! The fixed compact original selected pair realizes the signed paid
boundary bypass using the same selected central/autonomous window,
same strip sequence and same already paid finite physical packing. -/

@[expose] public noncomputable section

open Bornology Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable ContinuationCentralEquationPassage ContinuationCentralSmallEnergy
  StripCompactness StableExtraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10500000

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

theorem compact_selected_boundary_bypass_of_original_paid_cores
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    {δ : ℝ} {N : ℕ} (P : PhysicalAffinePacking u δ N)
    {τ m : ℕ → ℕ} (hτ : StrictMono τ) (hm : Tendsto m atTop atTop)
    (hPaidClosed : ∀ᶠ n in atTop, P.covered (m n) (τ n) ⊆ closedStrip)
    (hPaid : Tendsto (fun n ↦ P.coveredMass (m n) (τ n)) atTop (𝓝 P.physicalArea))
    {Region : ℕ → Set R2} (hRegion : ∀ n, Region n ⊆ closedStrip)
    (hResidual : Tendsto (fun n ↦ ∫ z in Region n \ P.covered (m n) (τ n),
      continuationDensity D (u (P.subsequence (τ n))).map z) atTop (𝓝 0))
    (shift : ℕ → ℝ) (D' : ContinuationData Ω) (upper : Bool)
    (hBrane : CompactRemovalBraneAt (if upper then L₁ else L₀)) {p : R2}
    (hp : p.2 = if upper then 1 else 0)
    (hData : CompactBubbleLocalDatum u (P.subsequence ∘ τ) shift D' p)
    {x y : X} (hx : x ∈ (if upper then L₁ else L₀))
    {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 0)) (hcR : ∀ n, (c n).im = 0)
    {ε d ρ : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hd : ∀ n, 0 < d n) (hρ : ∀ n, 0 < ρ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hd₀ : Tendsto d atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hI : Tendsto (fun n ↦ ε n/d n) atTop (𝓝 0))
    (hO : Tendsto (fun n ↦ d n/ρ n) atTop (𝓝 0))
    (F₀ : Finset ℂ) :
    let B := boundarySourceAffine upper p
    let w := selectedBubbleWindowMap u (P.subsequence ∘ τ) shift
    let Bc := LInv ∘ B
    let allowed (n : ℕ) := Bc ⁻¹' ((fun z : ℂ ↦ z + (shift n : ℂ)) ⁻¹' (L ⁻¹' Region n))
    let core (k n : ℕ) := Bc ⁻¹' ((fun z : ℂ ↦ z + (shift n : ℂ)) ⁻¹' (L ⁻¹' P.covered k (τ n)))
    (∀ T : Set ℂ, IsCompact T → T ⊆ HP \ (↑F₀ : Set ℂ) →
      (∀ᶠ n in atTop, StripCompactness.affineFootprint (c n) (d n) T ⊆ allowed n) ∧
      (∀ k, ∀ᶠ n in atTop, Disjoint (StripCompactness.affineFootprint (c n) (d n) T) (core k n))) →
    (∀ k, ∃ a₀ b₀ : ℝ, 0 < b₀ ∧ ∀ a ≥ a₀, ∀ b ∈ Ioo 0 b₀,
      (∀ᶠ n in atTop, boundaryNeckHalfAnnulus (c n) (ε n*a/2) (2*(d n*b)) ⊆ allowed n) ∧
      (∀ᶠ n in atTop, Disjoint (boundaryNeckHalfAnnulus (c n) (ε n*a/2) (2*(d n*b))) (core k n))) →
    (∀ k, ∃ a₀ b₀ : ℝ, 0 < b₀ ∧ ∀ a ≥ a₀, ∀ b ∈ Ioo 0 b₀,
      (∀ᶠ n in atTop, boundaryNeckHalfAnnulus (c n) (d n*a/2) (2*(ρ n*b)) ⊆ allowed n) ∧
      (∀ᶠ n in atTop, Disjoint (boundaryNeckHalfAnnulus (c n) (d n*a/2) (2*(ρ n*b))) (core k n))) →
    ∀ {parent child : ℝ → X},
      Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 x) → Tendsto child atTop (𝓝 y) →
      ∀ {rParent rChild : ℝ}, 0 < rParent →
      (∀ t ∈ Ioo 0 rParent, Tendsto (fun n ↦ w n (B (c n + ((ρ n*t : ℝ) : ℂ)))) atTop (𝓝 (parent t))) →
      (∀ R ≥ rChild, Tendsto (fun n ↦ w n (B (c n + ((ε n*R : ℝ) : ℂ)))) atTop (𝓝 (child R))) →
      x = y := by
  classical
  dsimp only
  intro hLens hInnerGeom hOuterGeom parent child hParent hChild rParent rChild hrParent hOut hIn
  let A := closedBall p 1
  let B := boundarySourceAffine upper p
  let w := selectedBubbleWindowMap u (P.subsequence ∘ τ) shift
  let g (n : ℕ) := selectedShiftedBubbleDensity u (P.subsequence ∘ τ) shift n ∘ LInv ∘ B
  let G := Diffeomorph.refl IG (R2 × X) ∞
  let J := continuationPhysicalGraphACS (hΩ).isNondegenerate D'
  have hA : IsCompact A := isCompact_closedBall _ _
  obtain ⟨Br,hM,hBr,hCmp,hLag,hRange⟩ := hBrane
  let _ := hM
  let _ := hBr
  let _ := hCmp
  obtain ⟨V,hV,hVA,hW,hEq,hNative,hTrace,hFull,_⟩ :=
    exists_compact_comparable_boundary_native_windows u (P.subsequence ∘ τ) shift D'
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
    (hHg.integrable_comp_emb hHE).2 (selected_shifted_bubble_density_control u (P.subsequence ∘ τ) shift n).1
  have hg₀ (n : ℕ) (z : ℂ) : 0 ≤ g n z :=
    (selected_shifted_bubble_density_control u (P.subsequence ∘ τ) shift n).2.1 _
  have hNative' (n : ℕ) (z : ℂ) (hz : B z ∈ openStrip ∩ V n) :
      g n z = localContinuationDensity D' (w n) (B z) := hNative n _ hz
  have hCore := P.nativeSignedBoundaryNeckPaidCoreControl hτ hm hPaidClosed hPaid hRegion hResidual shift upper p
  exact native_boundary_attachment_through_finite_old_lens_bypass_of_paid_core (hΩ).isNondegenerate D' G
    hΩG U hTame' hj hcj (compact_neck_euclidean_smoothEmbedding (E := E)) hA isCompact_univ hKU'
    upper hp (mem_closedBall_self zero_le_one) (mem_univ x) (mem_univ y) hpL
    hV hVA hW (fun _ ↦ mapsTo_univ _ _) hEq hTrace' hc hcR hε hd hρ hε₀ hd₀ hρ₀ hI hO one_pos
    hPhysical hg hg₀ hNative' F₀ hCore hLens hInnerGeom hOuterGeom (mapsTo_univ _ _) (mapsTo_univ _ _)
    hParent hChild hrParent hOut hIn

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_selected_boundary_bypass_of_original_paid_cores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_selected_boundary_bypass_of_original_paid_cores
