module

public import JainFirst.Pairwise.NativeTrineSliceClosenessPhysicalSup
public import JainFirst.Pairwise.NativeTrineSliceClosenessPhysicalNecks
public import JainFirst.Pairwise.NativeTrineSliceClosenessNeckMass
public import JainFirst.Pairwise.NativeTrineSliceClosenessCentres
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReversePhaseWindows
import Mathlib.Topology.Order.LiminfLimsup

/-!
Physical reverse collar windows and the original phase returns are
attached to the same prescribed nominal pair of centres. These are
pointwise physical estimates on both entire exteriors and the middle
band; no smallness in a growing weighted norm is claimed.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2
open JainFirst.Unconditional.Gluing JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 180000

local notation "CI" => ChordInterval

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle}
  {δ r : ℝ} {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}

/-- A further cofinal subsequence of every prescribed breaking has the
exact original phases zero and has uniform physical closeness to the
component maps and the full middle chord. -/
theorem exists_trine_recentered_physical_windows
    (ε₀ : ℝ) (hε₀ : 0 < ε₀) (hπ : ε₀ < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε₀ p)
    (K₀ : OriginalComponentPhase L r) (K₁ : OriginalComponentPhase R r) (hr : 0 < r)
    (w : ℕ → Strip D input output)
    (h : StripBrokenConverges D w L.representative R.representative) :
    ∃ (τ : ℕ → ℕ) (c ℓ : ℕ → ℝ), StrictMono τ ∧ Tendsto ℓ atTop atTop ∧
      (∀ ε > (0:ℝ), ∀ᶠ n in atTop,
        (∀ s ≤ -1, ∀ t : CI,
          dist ((w (τ n)).slice (c n+s) t) (L.representative.slice (s+ℓ n) t) < ε) ∧
        (∀ s ≥ 1, ∀ t : CI,
          dist ((w (τ n)).slice (c n+s) t) (R.representative.slice (s-ℓ n) t) < ε) ∧
        ∀ s : ℝ, |s| ≤ 2 → ∀ t : CI, dist ((w (τ n)).slice (c n+s) t) (middle.val t) < ε) ∧
      ∀ᶠ n in atTop,
        let m := ((w (τ n)).longitudinalShift (c n)).map
        shiftedPhysicalMap (ℓ n) m ∈ K₀.domain ∧ K₀.phase (shiftedPhysicalMap (ℓ n) m) = 0 ∧
        shiftedPhysicalMap (-ℓ n) m ∈ K₁.domain ∧ K₁.phase (shiftedPhysicalMap (-ℓ n) m) = 0 := by
  obtain ⟨c,σ,hσ,hWin,hE⟩ := h
  let a (n : ℕ) := c n - σ n
  let b (n : ℕ) := c n + σ n
  have hsep : Tendsto (fun n ↦ b n - a n) atTop atTop := by
    have he : (fun n ↦ b n - a n) = fun n ↦ 2 * σ n := by
      funext n
      dsimp [a,b]
      ring
    rw [he]
    exact hσ.const_mul_atTop (by norm_num)
  obtain ⟨tL,tR,htL,htR,hPhase⟩ := exists_trine_broken_original_phase_centres K₀ K₁ hr w c σ hWin
  obtain ⟨τ,W,hτ,hW,hOrd,hBL,hBR,hMass⟩ :=
    exists_trine_broken_neckMass w L.representative R.representative a b hsep hWin hE
  obtain ⟨bound,hbound⟩ := hE.bddAbove_range
  have hEnergy (n : ℕ) : (w (τ n)).energy ≤ bound := hbound (mem_range_self (τ n))
  obtain ⟨hLeft,hRight,hMid⟩ := eventually_trine_prescribed_physical_necks ε₀ hε₀ hπ hH
    (w ∘ τ) L.representative hEnergy (a ∘ τ) (b ∘ τ) W hW hOrd hBL hMass
  have hPhysical := reverseTwoProfilePhysicalSupClose_of_ordered_windows
    (w ∘ τ) L.representative R.representative (a ∘ τ) (b ∘ τ) W hW hOrd
    rfl rfl rfl hBL hBR hLeft hRight hMid
  let sL (n : ℕ) := -tL (τ n)
  let sR (n : ℕ) := -tR (τ n)
  have hsL : Tendsto sL atTop (𝓝 0) := by simpa only [sL,Function.comp_apply,neg_zero] using (htL.comp hτ.tendsto_atTop).neg
  have hsR : Tendsto sR atTop (𝓝 0) := by simpa only [sR,Function.comp_apply,neg_zero] using (htR.comp hτ.tendsto_atTop).neg
  let c' (n : ℕ) := c (τ n) - (tL (τ n) + tR (τ n)) / 2
  let σ' (n : ℕ) := σ (τ n) + (tL (τ n) - tR (τ n)) / 2
  have hcp : (fun n ↦ ((a ∘ τ) n + (b ∘ τ) n)/2 + (sL n+sR n)/2) = c' := by
    funext n
    dsimp [a,b,sL,sR,c']
    ring
  have hsp : (fun n ↦ ((b ∘ τ) n - (a ∘ τ) n)/2 + (sR n-sL n)/2) = σ' := by
    funext n
    dsimp [a,b,sL,sR,σ']
    ring
  have h := reversePhase_recentered_physicalWindows hPhysical rfl sL sR hsL hsR
  change Tendsto (fun n ↦ ((b ∘ τ) n - (a ∘ τ) n)/2 + (sR n-sL n)/2) atTop atTop ∧ _ at h
  refine ⟨τ,c',σ',hτ,?_,?_,hτ.tendsto_atTop.eventually hPhase⟩
  · simpa only [hsp] using h.1
  · intro ε hε
    filter_upwards [h.2 ε hε] with n hn
    have hc := congrFun hcp n
    have hs := congrFun hsp n
    simp only [Function.comp_apply] at hc hs
    simpa only [Function.comp_apply,hc,hs] using hn

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

/-- info: 'JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.exists_trine_recentered_physical_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.exists_trine_recentered_physical_windows
