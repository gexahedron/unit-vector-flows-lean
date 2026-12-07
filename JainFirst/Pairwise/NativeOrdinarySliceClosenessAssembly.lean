module

public import JainFirst.Pairwise.NativeOrdinarySliceClosenessPhysicalWindows
public import JainFirst.Pairwise.NativeOrdinarySliceClosenessPreglueValues
public import JainFirst.Pairwise.NativeOrdinarySliceClosenessPhaseFit
import all JainFirst.Floer.StripLongitudinalShift

/-! Consumer-level assembly of actual ordinary slice closeness.
The outstanding uniform weighted readback premise is stated literally;
once supplied, physical recentering gives the eventual full-family result. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinarySliceCoverage

open Floer Floer.V4 NativeInterface.V2 Unconditional.OrdinaryStage
open Unconditional.SelectedWeight Unconditional.StageGluing.Frames
open Unconditional.StageGluing.Frames.NeckContinuity Unconditional.Gluing
open NativeOrdinaryPhysicalPhaseSlices TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11000000
set_option synthInstance.maxHeartbeats 240000
 
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL}
  {δ : ℝ} {hw : StageWeight G φ P δ} {s : Finset E}
  {i m o : mixedStageChord G (P.data s) s}
  {u : Strip (P.data s) m o} {v : Strip (P.data s) i m}
  {W : RetainedFrames G φ hw u v}

local notation "Pt" => (Dart E → UnitSphere)
local notation "CI" => ChordInterval
local notation "Square" => (CI × CI)
local notation "D" => P.data s
local notation "B" R:max => W.restored (R : ℝ) (Subtype.property R)
set_option quotPrecheck false in
local notation "Tube" R:max => (B R).coefficientSection.tube
set_option quotPrecheck false in
local notation "Sec" R:max => (B R).coefficientSection.equation (B R).offset
set_option quotPrecheck false in
local notation "Planes" R:max =>
  mixedStageCompatibleCoreSpatialPlanes G φ (B R).auxiliaryAxes
    (OrdinaryStagePreglue.FullPhysicalPreglue.core G ((B R).construction.physical G φ P))
      (B R).transport

variable (W) in
/-- Uniform physical readback into the original restored equation.
The smallness promise is for continuous values, not the weighted norm. -/
def RetainedOrdinaryUniformReadback : Prop :=
  ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ N : ℝ,
    ∀ R : NeckRay W, N ≤ R.val → ∀ w : Strip D i o,
      (∀ q : Square, dist (w.map q) ((B R).map q) < η) →
      ∃ x : StripW1p δ (Planes R) 4,
        x ∈ (Tube R).region ∧ (Tube R).map x = w.map ∧
        ‖(Tube R).fullBoundedValue x‖ ≤ ε ∧ (Sec R) x = 0

/-- On the exact total families evaluated at max(R,N), the published
original phase tests and uniform readback give genuine SliceCloseness. -/
theorem ordinary_sliceCloseness_of_uniform_readback
    (C : OriginalPairPhysicalPhaseSlices W) (hRead : RetainedOrdinaryUniformReadback W)
    (N : ℝ) (hN : W.frames.start ≤ N) :
    let ray (r : ℝ) : NeckRay W := ⟨max r N, hN.trans (le_max_right r N)⟩
    SliceCloseness D (fun r ↦ Tube (ray r)) (fun r ↦ Sec (ray r))
      (fun r ↦ C.coefficientPhasePair (ray r)) u v := by
  intro ray w hw₀ η hη N₁
  let Good (n : ℕ) : Prop := ∃ r : ℝ, N₁ < r ∧ ∃ a : ℝ,
    ∃ x : StripW1p δ (Planes (ray r)) 4,
      x ∈ (Tube (ray r)).region ∧ C.coefficientPhasePair (ray r) x = 0 ∧
      ‖(Tube (ray r)).fullBoundedValue x‖ ≤ η ∧ (Sec (ray r)) x = 0 ∧
      ∀ z ∈ Floer.closedStrip,
        stripMap ((Tube (ray r)).map x) z = stripMap (w n).map (z + (a,0))
  change ∀ᶠ n in atTop, Good n
  by_contra hNo
  choose k hk hBad using fun n ↦ frequently_atTop.mp (not_eventually.mp hNo) n
  have hkTop : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  let w₀ := w ∘ k
  have hb₀ : StripBrokenConverges D w₀ u v := by
    obtain ⟨c,σ,hσ,hWin,hE⟩ := hw₀
    refine ⟨c ∘ k,σ ∘ k,hσ.comp hkTop,?_,hE.comp hkTop⟩
    intro K hK hKS
    obtain ⟨hl,hr⟩ := hWin K hK hKS
    exact ⟨Metric.tendstoUniformlyOn_iff.2 fun d hd ↦ hkTop.eventually (Metric.tendstoUniformlyOn_iff.mp hl d hd),
      Metric.tendstoUniformlyOn_iff.2 fun d hd ↦ hkTop.eventually (Metric.tendstoUniformlyOn_iff.mp hr d hd)⟩
  obtain ⟨τ,c,ℓ,hτ,hℓ,hNear,hPhase⟩ := exists_ordinary_recentered_physical_windows G φ C w₀ hb₀
  obtain ⟨ρ,hρ,K,hFit⟩ := hRead η hη
  have hMiddle := OrdinaryStagePreglue.OriginalConstruction.eventually_middle_values u v (half_pos hρ)
  have hLarge := hℓ.eventually (eventually_gt_atTop (max N₁ (max N (max K C.neck))))
  obtain ⟨n,hBig,hCore,hWin,hPh⟩ :=
    (hLarge.and ((hℓ.eventually hMiddle).and ((hNear (ρ / 2) (half_pos hρ)).and hPhase))).exists
  let r := ℓ n
  have hNn : N ≤ r := ((le_max_left N _).trans (le_max_right _ _)).trans hBig.le
  have hR₁ : N₁ < r := (le_max_left _ _).trans_lt hBig
  have hK : K ≤ r := (le_max_left K _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hBig.le))
  have hC : C.neck ≤ r := (le_max_right K _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hBig.le))
  have hr : max r N = r := max_eq_left hNn
  let R : NeckRay W := ⟨r,hN.trans hNn⟩
  let a := c n
  let U := (w₀ (τ n)).longitudinalShift a
  have hSlice (x : ℝ) (t : CI) : U.slice x t = (w₀ (τ n)).slice (a+x) t := by
    change U.map (stripParameter x,t) = (w₀ (τ n)).map (stripParameter (a+x),t)
    simp only [U,Strip.longitudinalShift_map,compactStripShift_finite,add_comm]
  have hBm := hCore _ (B R).construction
  have hClose : ∀ q : Square, dist (U.map q) ((B R).map q) < ρ :=
    (B R).global_physical_closeness_of_windows U hρ
      (fun x hx t ↦ by rw [hSlice]; exact hWin.1 x hx t)
      (fun x hx t ↦ by rw [hSlice]; exact hWin.2.1 x hx t)
      (fun x hx t ↦ by rw [hSlice]; exact hWin.2.2 x (abs_le.2 ⟨by linarith [hx.1],by linarith [hx.2]⟩) t)
      hBm
  obtain ⟨x,hx,hxMap,hxValue,hxSec⟩ := hFit R hK U hClose
  have hxPhase := C.coefficientPhasePair_eq_zero_of_actual_phases R hC U x hx hxMap hPh.2.1 hPh.2.2.2
  have hRay : ray r = R := Subtype.ext hr
  apply hBad (τ n)
  refine ⟨r,hR₁,a,?_⟩
  rw [hRay]
  refine ⟨x,hx,hxPhase,hxValue,hxSec,?_⟩
  intro z _
  rw [hxMap,Strip.longitudinalShift_map,stripMap_compactStripShift]
  exact congrArg (stripMap (w₀ (τ n)).map) (by ext <;> simp)

end JainFirst.Pairwise.NativeOrdinarySliceCoverage

/-- info: 'JainFirst.Pairwise.NativeOrdinarySliceCoverage.ordinary_sliceCloseness_of_uniform_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinarySliceCoverage.ordinary_sliceCloseness_of_uniform_readback
