module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableInterior
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckAttachmentSignedData

/-! Fixed-brane compact signed comparable data. At every step the target and side come from the selected original compact continuation member. -/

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
local notation "HP" => boundaryHalfPlane
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)
local notation "aff" => StableExtraction.planeRescale

variable {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval, Dart E → UnitSphere)}

/-- Local smooth source, actual two real branes and signed density
readback. Any early parameter not yet in the exact autonomous collar
has an empty domain; every fixed comparable test is eventually in it. -/
theorem exists_compact_comparable_boundary_native_windows
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (s : ℕ → ℝ) (D' : ContinuationData Ω)
    (top : Bool) {p : R2} (hp : p.2 = if top then 1 else 0)
    (hData : CompactBubbleLocalDatum u σ s D' p)
    {c : ℕ → ℂ} {d : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 0)) (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0)) :
    let w := selectedBubbleWindowMap u σ s
    let B := boundarySourceAffine top p
    ∃ (V : ℕ → Set R2), let O := fun n ↦ ball (0 : ℂ) 1 ∩ B ⁻¹' V n
      (∀ n, IsOpen (V n)) ∧ (∀ n, V n ⊆ closedBall p 1) ∧
      (∀ n, ContMDiffOn IR I ∞ (w n) (closedStrip ∩ V n)) ∧
      (∀ n q, q ∈ openStrip ∩ V n → LocalContinuationEquation D' (w n) q) ∧
      (∀ n q, q ∈ openStrip ∩ V n → selectedShiftedBubbleDensity u σ s n (LInv q) =
        localContinuationDensity D' (w n) q) ∧
      (∀ n q, q.2 = p.2 → w n q ∈ (if top then L₁ else L₀)) ∧
      (∀ T : Set ℂ, IsCompact T → ∀ᶠ n in atTop, MapsTo (aff (c n) (d n)) T (O n)) ∧
      (∀ {x : ℕ → ℂ}, Tendsto x atTop (𝓝 0) →
        ∀ᶠ n in atTop, boundaryNeckProbe (c n) (x n) ⊆ O n) := by
  classical
  let w := selectedBubbleWindowMap u σ s
  let g := selectedShiftedBubbleDensity u σ s
  let V₀ := ball p 1 ∩ LInv ⁻¹' ball (LInv p) 1
  let V (n : ℕ) := if ∀ z ∈ OpenC ∩ ball (LInv p) 1,
    LocalContinuationEquation D' (w n) (L z) ∧ g n z = localContinuationDensity D' (w n) (L z)
    then V₀ else ∅
  let B := boundarySourceAffine top p
  let O (n : ℕ) := ball (0 : ℂ) 1 ∩ B ⁻¹' V n
  let O₀ := ball (0 : ℂ) 1 ∩ B ⁻¹' V₀
  have hV0 : IsOpen V₀ := isOpen_ball.inter (isOpen_ball.preimage Complex.equivRealProdCLM.symm.continuous)
  have hOp : IsOpen O₀ := isOpen_ball.inter (hV0.preimage (boundarySourceAffine_smooth top p).continuous)
  have hOrigin : (0 : ℂ) ∈ O₀ := by
    refine ⟨mem_ball_self one_pos,?_⟩
    change B 0 ∈ V₀
    rw [show B 0 = p from boundarySourceAffine_zero top p]
    exact ⟨mem_ball_self one_pos,mem_ball_self one_pos⟩
  have hVN : ∀ᶠ n in atTop, V n = V₀ := hData.mono fun n hn ↦ ite_eq_left hn
  have hON : ∀ᶠ n in atTop, O n = O₀ := hVN.mono fun _ hn ↦ congrArg (fun V ↦ ball (0 : ℂ) 1 ∩ B ⁻¹' V) hn
  have hV (n : ℕ) : IsOpen (V n) := by
    dsimp only [V]
    split
    · exact hV0
    · exact isOpen_empty
  have hA (n : ℕ) : V n ⊆ closedBall p 1 := by
    dsimp only [V]
    split
    · exact fun _ hz ↦ ball_subset_closedBall hz.1
    · exact empty_subset _
  have hEq (n : ℕ) (q : R2) (hq : q ∈ openStrip ∩ V n) :
      LocalContinuationEquation D' (w n) q ∧
      g n (LInv q) = localContinuationDensity D' (w n) q := by
    have hz1 : (LInv q).im ∈ Ioo (0 : ℝ) 1 := by
      change (L (LInv q)).2 ∈ Ioo (0 : ℝ) 1
      rw [Complex.equivRealProdCLM.apply_symm_apply]
      exact hq.1
    obtain ⟨hqo,hqV⟩ := hq
    dsimp only [V] at hqV
    split at hqV
    next h => simpa only [Complex.equivRealProdCLM.apply_symm_apply] using h (LInv q) ⟨hz1,hqV.2⟩
    next => exact (notMem_empty _ hqV).elim
  refine ⟨V,hV,hA,fun n ↦ (compact_bubble_window_smooth u σ s n).mono inter_subset_left,
    fun n q hq ↦ (hEq n q hq).1,fun n q hq ↦ (hEq n q hq).2,?_,?_,?_⟩
  · intro n q hqp
    have hz : (LInv q).im = if top then 1 else 0 := by
      change (L (LInv q)).2 = _
      rw [Complex.equivRealProdCLM.apply_symm_apply,hqp,hp]
    simpa only [compactSelectedPhysicalGraph,Function.comp_apply,fixedPhysicalGraph,
      Complex.equivRealProdCLM.apply_symm_apply] using compact_bubble_window_trace u σ s n (LInv q) top hz
  · intro T hT
    filter_upwards [compact_comparable_affine_eventually_maps (hOp.mem_nhds hOrigin) hc hd hd₀ hT,
      hON] with n hn hO'
    change MapsTo (aff (c n) (d n)) T (O n)
    exact hO'.symm ▸ hn
  · intro x hx
    have hRadius : Tendsto (fun n ↦ ‖x n-c n‖/2) atTop (𝓝 0) :=
      by simpa only [sub_zero,norm_zero,zero_div] using ((hx.sub hc).norm.div_const 2)
    obtain ⟨r,hr,hSub⟩ := Metric.mem_nhds_iff.1 (hOp.mem_nhds hOrigin)
    filter_upwards [hON,hx.eventually (ball_mem_nhds 0 (half_pos hr)),
      hRadius.eventually (Iio_mem_nhds (half_pos hr))] with n hn hx' hR z hz
    rw [show (ball (0 : ℂ) 1 ∩ B ⁻¹' V n) = O₀ from hn]
    exact hSub (mem_ball.2 ((dist_triangle _ (x n) 0).trans_lt
      (by linarith [mem_closedBall.1 hz.2,mem_ball.1 hx'])))

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_compact_comparable_boundary_native_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_compact_comparable_boundary_native_windows
