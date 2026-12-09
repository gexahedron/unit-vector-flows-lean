module

public import JainFirst.Pairwise.CobordismFixedBoundaryActualExponentialJets
public import JainFirst.Pairwise.CobordismFixedBoundaryAmbientEndJets
public import JainFirst.Pairwise.CobordismFixedBoundaryTranslationDecay
public import JainFirst.Native.StripAnalysis.StripLongitudinalJet
import all JainFirst.Native.BlockF2TraceBound

/-!
# Actual physical zero-H end profiles

The actual strip yields a common positive rate for all smooth ambient
readouts and both ends. In particular its physical translation, and the
derivative of that very translation, decay without a separate jet input.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise

open Floer Floer.V4
open Native.StripAnalysis
open Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "F" out => ite (out = true) (atBot : Filter ℝ) atTop

section Readout

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

/-- Every genuine finite-dimensional or normed ambient readout has the stated
rate in the original closed-strip derivative, at every order. -/
def CobordismFixedBoundaryEndReadoutJets (v : Point → M) (x : M) (out : Bool) (rate : ℝ) : Prop :=
  ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] (ι : M → W),
    ContMDiff I 𝓘(ℝ, W) ∞ ι → ∀ k : ℕ, ∃ B ≥ (0 : ℝ),
      ∀ᶠ s in F out, ∀ t ∈ Width,
        ‖iteratedFDerivWithin ℝ k (fun z ↦ ι (v z) - ι x) closedStrip (s, t)‖ ≤
          B * Real.exp (-rate * |s|)

variable {I}

/-- Both the value relative to the limiting point and the actual ambient
first derivative have the same quantitative rate. -/
theorem CobordismFixedBoundaryEndReadoutJets.firstJet
    {v : Point → M} {x : M} {out : Bool} {rate : ℝ}
    (h : CobordismFixedBoundaryEndReadoutJets I v x out rate)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (ι : M → W)
    (hι : ContMDiff I 𝓘(ℝ, W) ∞ ι)
    (hv : ContMDiffOn 𝓘(ℝ, Point) I ∞ v closedStrip) :
    ∃ B > (0 : ℝ), ∀ᶠ s in F out, ∀ t ∈ Width,
      DifferentiableWithinAt ℝ (ι ∘ v) closedStrip (s, t) ∧
      ‖ι (v (s, t)) - ι x‖ + ‖fderivWithin ℝ (ι ∘ v) closedStrip (s, t)‖ ≤
        B * Real.exp (-rate * |s|) := by
  obtain ⟨B₀, hB₀, h₀⟩ := h W ι hι 0
  obtain ⟨B₁, hB₁, h₁⟩ := h W ι hι 1
  let f := ι ∘ v
  have hf : ContDiffOn ℝ ∞ f closedStrip := contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn hv)
  refine ⟨1 + B₀ + B₁, by linarith, ?_⟩
  filter_upwards [h₀, h₁] with s h₀s h₁s t ht
  have hz : (s, t) ∈ closedStrip := ht
  have h₀s := h₀s t ht
  have h₁s := h₁s t ht
  rw [norm_iteratedFDerivWithin_zero] at h₀s
  rw [norm_iteratedFDerivWithin_one _ (uniqueDiffOn_closedStrip _ hz), fderivWithin_sub_const] at h₁s
  exact ⟨(hf.differentiableOn (by simp)) _ hz, by
    change ‖ι (v (s, t)) - ι x‖ + ‖fderivWithin ℝ f closedStrip (s, t)‖ ≤ _
    let ρ := Real.exp (-rate * |s|)
    have h₁' : ‖fderivWithin ℝ f closedStrip (s, t)‖ ≤ B₁ * ρ := h₁s
    calc
      _ ≤ B₀ * ρ + B₁ * ρ := add_le_add h₀s h₁'
      _ = (B₀ + B₁) * ρ := (add_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)⟩

/-- Decreasing the common rate keeps the exact same geometric readouts. -/
theorem CobordismFixedBoundaryEndReadoutJets.of_le
    {v : Point → M} {x : M} {out : Bool} {r r' : ℝ}
    (h : CobordismFixedBoundaryEndReadoutJets I v x out r) (hr : r' ≤ r) :
    CobordismFixedBoundaryEndReadoutJets I v x out r' := by
  intro W _ _ ι hι k
  obtain ⟨B, hB, hJet⟩ := h W ι hι k
  refine ⟨B, hB, hJet.mono fun s hs t ht ↦ (hs t ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hr) (abs_nonneg _))) hB

end Readout

section Actual

variable {E H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M} {A : StripData form} {j₀ : N₀ → M} {j₁ : N₁ → M}
  {input output : HamiltonianChord A (range j₀) (range j₁)}

/-- An actual transverse constant zero-H end determines a positive rate
valid simultaneously for every smooth physical readout. -/
theorem exists_cobordismFixedBoundary_actualEndReadoutJets
    (hω : form.IsSymplectic) (hJ₀ : form.Compatible (A.complexStructure.freezeSmooth 0))
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (u : Strip A input output) (hZero : ∀ t y, A.hamiltonian (t, y) = 0)
    (out : Bool) {p : N₀} {q : N₁}
    (h₀ : j₀ p = (if out then output else input).val chordStart)
    (h₁ : j₁ q = (if out then output else input).val chordStart)
    (htrans : IsCompl (LinearMap.range (mfderiv I₀ I j₀ p).toLinearMap)
      (LinearMap.range (mfderiv I₁ I j₁ q).toLinearMap)) :
    ∃ rate > (0 : ℝ), CobordismFixedBoundaryEndReadoutJets I (stripMap u.map)
      ((if out then output else input).val chordStart) out rate := by
  obtain ⟨ψ, hx, hzero, r, hr, hjets⟩ :=
    exists_cobordismFixedBoundary_actualExponentialEndJets hω hJ₀ hL₀ hL₁ u hZero out h₀ h₁ htrans
  refine ⟨r, hr, ?_⟩
  intro W _ _ ι hι k
  have hS : closedStrip = (univ : Set ℝ) ×ˢ Width := Set.ext fun z ↦
    ⟨fun hz ↦ ⟨mem_univ _, hz⟩, fun hz ↦ hz.2⟩
  have hs := exists_cobordismFixedBoundary_centeredReadoutJets (ψ := ψ) ι hι hx hzero
    (u.smooth.mono (fun _ hz ↦ hz.2)) out (cobordismFixedBoundary_tendsto_actualEnd u hZero out)
    hr.le (Subset.rfl : Width ⊆ Width) k (fun i _ ↦ hjets i)
  rw [hS]
  exact hs

end Actual

section Velocity

variable {E H M W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]

/-- The actual ambient longitudinal field and its first derivative at a
constant end, not a renormalized or auxiliary velocity. -/
theorem CobordismFixedBoundaryEndReadoutJets.ambientTranslation
    {u : C(ChordInterval × ChordInterval, M)} {x : M} {out : Bool} {rate : ℝ}
    (h : CobordismFixedBoundaryEndReadoutJets I (stripMap u) x out rate)
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W)
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) closedStrip) :
    ∃ B > (0 : ℝ), ∀ᶠ s in F out, ∀ t ∈ Width,
      ‖cobordismFixedBoundary_ambientVelocity i u (s, t)‖ ≤ B * Real.exp (-rate * |s|) ∧
      ‖fderivWithin ℝ (cobordismFixedBoundary_ambientVelocity i u) closedStrip (s, t)‖ ≤
        B * Real.exp (-rate * |s|) := by
  let f := i ∘ stripMap u
  let g (z : Point) := f z - i x
  have hf : ContDiffOn ℝ ∞ f closedStrip :=
    contMDiffOn_iff_contDiffOn.1 (i.contMDiff.comp_contMDiffOn hu)
  have hg : ContDiffOn ℝ 2 g closedStrip := (hf.sub contDiffOn_const).of_le (by simp)
  have hEq : stripLongitudinal g = cobordismFixedBoundary_ambientVelocity i u := by
    funext z
    unfold stripLongitudinal cobordismFixedBoundary_ambientVelocity
    rw [show g = (fun z ↦ f z - i x) from rfl, fderivWithin_sub_const]
  obtain ⟨B₁, hB₁, h₁⟩ := h W i i.contMDiff 1
  obtain ⟨B₂, hB₂, h₂⟩ := h W i i.contMDiff 2
  let B := 1 + B₁ + B₂
  have hB : 0 < B := by dsimp [B]; linarith
  refine ⟨B, hB, ?_⟩
  filter_upwards [h₁, h₂] with s h₁s h₂s t ht
  have hB₁' : B₁ ≤ B := by dsimp [B]; linarith
  have hB₂' : B₂ ≤ B := by dsimp [B]; linarith
  constructor
  · rw [← hEq]
    exact (norm_stripLongitudinal_le_firstJet g ht).trans ((h₁s t ht).trans
      (mul_le_mul_of_nonneg_right hB₁' (Real.exp_nonneg _)))
  · rw [← hEq]
    exact (norm_fderivWithin_stripLongitudinal_le_secondJet hg ht).trans ((h₂s t ht).trans
      (mul_le_mul_of_nonneg_right hB₂' (Real.exp_nonneg _)))

end Velocity

end JainFirst.Pairwise
