module

public import JainFirst.Pairwise.NativeTrineSliceClosenessPhysicalWindows
public import JainFirst.Pairwise.NativeTrineSliceClosenessWeightedReadback
public import JainFirst.Pairwise.NativeTrineSliceClosenessEquation
public import JainFirst.Pairwise.NativeBaseStageOriginalPacket
public import JainFirst.Unconditional.TrineCoherentCorrections.Interfaces
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Sobolev
import all JainFirst.NativeInterface.Sobolev

/-!
Reverse sliced coverage for the original local-S broken pair, with
the exact retained packet, restored offset section and two original
physical phase functionals at the unchanged positive weight.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open Floer Floer.V4 Floer.SplitProduct NativeInterface NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.Gluing JainFirst.Unconditional.TrineCoherentCorrections
open JainFirst.Pairwise.NativeBaseStage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => (ℝ × ℝ)
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Functional
variable {D : StripData trineProductForm} {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  {I : TrineHeightGluingInverseFamily L R ψ B}
  {S : TrineHeightGluingSplicedSourceData I} {hδ : 0 ≤ δ}

/-- The two retained scalar phase readouts on the original source. -/
def originalLocalS_phasePair (C : TrinePhysicalTwoPhaseSlices I S hδ) (ℓ : ℝ) :
    Source I ℓ →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi ![C.left.test.sourceFunctional hδ ℓ I.left_alignment,
    C.right.test.sourceFunctional hδ (-ℓ) I.right_alignment]

end Functional

section Selected

variable {ε rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
  {F : TrineKleinHilbertHeightFamily ε} {a : HilbertParameters}
  (A : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate)
  (b : TrineHeightBrokenConfigurations (F.data a))
  {hδ : 0 ≤ δ}
  (C : TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ)

set_option quotPrecheck false in
local notation "I" => (A.branches b).inverse
set_option quotPrecheck false in
local notation "L" => (A.branches b).left
set_option quotPrecheck false in
local notation "R" => (A.branches b).right

/-- Exact local-S `SliceCloseness` for the original selected packet and
phase slice. The neck is evaluated at `max R N` in the same total family
used by the retained collar consumer. -/
theorem originalLocalS_sliceCloseness
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F a)
    (N : ℝ) (hN : A.neck ≤ N) :
    let h (s : ℝ) : A.neck ≤ max s N := hN.trans (le_max_right s N)
    SliceCloseness (F.data a)
      (fun s ↦ (originalPacket A b (max s N) (h s)).tube)
      (fun s ↦ offsetSection I (originalPacket A b (max s N) (h s))
        (originalOffset A b (max s N) (h s)))
      (fun s ↦ originalLocalS_phasePair C (max s N))
      (L).representative (R).representative := by
  intro h w hw ν hν N₁
  let Good (n : ℕ) : Prop := ∃ s : ℝ, N₁ < s ∧ ∃ t : ℝ, ∃ x : Source I (max s N),
    x ∈ (originalPacket A b (max s N) (h s)).tube.region ∧
    originalLocalS_phasePair C (max s N) x = 0 ∧
    ‖(originalPacket A b (max s N) (h s)).tube.fullBoundedValue x‖ ≤ ν ∧
    offsetSection I (originalPacket A b (max s N) (h s)) (originalOffset A b (max s N) (h s)) x = 0 ∧
    ∀ z ∈ Floer.closedStrip,
      stripMap ((originalPacket A b (max s N) (h s)).tube.map x) z = stripMap (w n).map (z+(t,0))
  change ∀ᶠ n in atTop, Good n
  by_contra hNo
  have hBad := not_eventually.mp hNo
  choose k hk hkg using fun n ↦ frequently_atTop.mp hBad n
  have hkTop : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  let w₀ := w ∘ k
  have hw₀ : StripBrokenConverges (F.data a) w₀ (L).representative (R).representative := by
    obtain ⟨c,σ,hσ,hWin,hE⟩ := hw
    refine ⟨c ∘ k,σ ∘ k,hσ.comp hkTop,?_,hE.comp hkTop⟩
    intro K hK hKS
    obtain ⟨hl,hr⟩ := hWin K hK hKS
    exact ⟨Metric.tendstoUniformlyOn_iff.2 fun d hd ↦ hkTop.eventually (Metric.tendstoUniformlyOn_iff.mp hl d hd),
      Metric.tendstoUniformlyOn_iff.2 fun d hd ↦ hkTop.eventually (Metric.tendstoUniformlyOn_iff.mp hr d hd)⟩
  obtain ⟨τ,c,ℓ,hτ,hℓ,hNear,hPhases⟩ := exists_trine_recentered_physical_windows ε hε hπ
    (F.height a) C.left C.right (I).radius_pos w₀ hw₀
  obtain ⟨η,hη,N₂,hReader⟩ := exists_trine_weighted_readback I ε hε hπ (F.height a)
    (A.branches b).splice.center_mem (A.branches b).splice.centered
    (A.branches b).splice.lower (A.branches b).splice.upper hν
  obtain ⟨gap,hAcc,_⟩ := hPacket
  obtain ⟨_,hδpos,_,_,_,_,_,hGap,hDecay,_⟩ := hAcc
  let κ := min (gap b.1) (min (gap b.2.1) (gap b.2.2.1))
  have hδκ : δ < κ := lt_min ((hGap _).1.2) (lt_min ((hGap _).1.2) ((hGap _).1.2))
  let γ := (δ+κ)/2
  have hδγ : δ < γ := by dsimp [γ]; linarith only [hδκ]
  have hγ : 0 < γ := hδpos.trans hδγ
  have hγκ : γ < κ := by dsimp [γ]; linarith only [hδκ]
  have hg₀ : γ < gap b.1 := hγκ.trans_le (min_le_left _ _)
  have hg₁ : γ < gap b.2.1 := hγκ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hg₂ : γ < gap b.2.2.1 := hγκ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let threshold := max N₁ (max N (max N₂ C.neck))
  have hLarge := hℓ.eventually (eventually_gt_atTop threshold)
  obtain ⟨n,hLargeN,hNearN,hP⟩ := (hLarge.and ((hNear η hη).and hPhases)).exists
  let s := ℓ n
  have hsN : N ≤ s := ((le_max_left N _).trans (le_max_right _ _)).trans hLargeN.le
  have hs₁ : N₁ < s := (le_max_left _ _).trans_lt hLargeN
  have hs₂ : N₂ ≤ s := ((le_max_left N₂ _).trans ((le_max_right N _).trans (le_max_right _ _))).trans hLargeN.le
  have hsC : C.neck ≤ s := ((le_max_right N₂ _).trans ((le_max_right N _).trans (le_max_right _ _))).trans hLargeN.le
  have hMax : max s N = s := max_eq_left hsN
  let W := (w₀ (τ n)).longitudinalShift (c n)
  let Z := originalPacket A b s (hN.trans hsN)
  have hsMap (x : ℝ) (t : ChordInterval) : W.slice x t = (w₀ (τ n)).slice (c n+x) t := by
    change W.map (stripParameter x,t) = (w₀ (τ n)).map (stripParameter (c n+x),t)
    simp only [W,Strip.longitudinalShift_map,compactStripShift_finite,add_comm]
  obtain ⟨x,hx,hMap,hVal,hSmooth⟩ := hReader s hs₂ Z W
    (fun x hx t ↦ by rw [hsMap]; exact hNearN.1 x hx t)
    (fun x hx t ↦ by rw [hsMap]; exact hNearN.2.1 x hx t)
    (fun x hx t ↦ by rw [hsMap]; exact hNearN.2.2 x hx t)
    γ hδγ hγ ((hDecay _ _).2 γ hδγ (lt_min hg₀ hg₁) W)
      ((hDecay _ _).2 γ hδγ (lt_min hg₂ hg₁) ((L).representative.longitudinalShift s))
      ((hDecay _ _).2 γ hδγ (lt_min hg₀ hg₂) ((R).representative.longitudinalShift (-s)))
  have hP₀ := (C.pullback_left s hsC Z x hx).2
  have hP₁ := (C.pullback_right s hsC Z x hx).2
  rw [hMap] at hP₀ hP₁
  have hz₀ := hP₀.symm.trans hP.2.1
  have hz₁ := hP₁.symm.trans hP.2.2.2
  have hZeroPhase : originalLocalS_phasePair C s x = 0 := by
    ext j
    fin_cases j
    · simpa [originalLocalS_phasePair] using hz₀
    · simpa [originalLocalS_phasePair] using hz₁
  have hEquation : offsetSection I Z (originalOffset A b s (hN.trans hsN)) x = 0 :=
    trine_retainedOffset_eq_zero_of_actual_strip I Z hδ _ (originalOffset_isOriginal A b s _)
      W hx hMap hSmooth
  let Claim (j : ℝ) : Prop := ∀ hj : A.neck ≤ j, ∃ y : Source I j,
    y ∈ (originalPacket A b j hj).tube.region ∧
    originalLocalS_phasePair C j y = 0 ∧
    ‖(originalPacket A b j hj).tube.fullBoundedValue y‖ ≤ ν ∧
    offsetSection I (originalPacket A b j hj) (originalOffset A b j hj) y = 0 ∧
    ∀ z ∈ Floer.closedStrip,
      stripMap ((originalPacket A b j hj).tube.map y) z =
        stripMap (w (k (τ n))).map (z+(c n,0))
  have hFit : Claim s := by
    intro hj
    refine ⟨x,hx,hZeroPhase,hVal,hEquation,?_⟩
    intro z _
    change stripMap (Z.tube.map x) z = _
    rw [hMap]
    simp only [W,Strip.longitudinalShift_map,stripMap_compactStripShift,w₀,Function.comp_apply]
    rw [show z+(c n,0) = (z.1+c n,z.2) from Prod.ext rfl (add_zero z.2)]
  have hFit' : Claim (max s N) := hMax.symm ▸ hFit
  exact hkg (τ n) ⟨s,hs₁,c n,hFit' (h s)⟩

end Selected

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

/-- info: 'JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.originalLocalS_sliceCloseness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.originalLocalS_sliceCloseness
