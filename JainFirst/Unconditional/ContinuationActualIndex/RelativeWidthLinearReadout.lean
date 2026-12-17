module

public import JainFirst.Unconditional.ContinuationActualIndex.RelativeWidthFeatureProductJet

/-! A bounded linear readout preserves the two physical closed-strip derivatives
at the same rate or a pointwise larger nonnegative comparison profile. -/

@[expose] public noncomputable section

open Filter Function Set
open scoped Topology

namespace JainFirst.Unconditional.ContinuationActualIndex

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1100000

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Scl" => Floer.closedStrip

/-- A positive constant on the literal value-plus-within-derivative comparison.
In particular no compactness or choice of a new source profile is needed. -/
theorem RelativeWidthJetBound.exists_positive_linearReadout
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) {f a : Point → X} {l : Filter ℝ} {ρ₀ ρ : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f Scl) (ha : DifferentiableOn ℝ a Scl)
    (h : RelativeWidthJetBound l ρ₀ f a)
    (hρ₀ : ∀ s, 0 ≤ ρ₀ s) (hρ : ∀ s, ρ₀ s ≤ ρ s) :
    ∃ K > (0 : ℝ), ∀ᶠ s in l, ∀ t ∈ Width,
      ‖(L ∘ f) (s,t) - (L ∘ a) (s,t)‖ +
      ‖fderivWithin ℝ (L ∘ f) Scl (s,t) -
        fderivWithin ℝ (L ∘ a) Scl (s,t)‖ ≤ K * ρ s := by
  obtain ⟨B,hB,hTail⟩ := h
  have hUnique : UniqueDiffOn ℝ Scl := by
    have hS : Scl = (univ : Set ℝ) ×ˢ Width := Set.ext fun z ↦ by simp
    rw [hS]
    exact UniqueDiffOn.prod (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set ℝ)) uniqueDiffOn_Icc_zero_one
  let K := 1 + ‖L‖ * B
  have hK : 0 < K := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (norm_nonneg _) hB)
  refine ⟨K,hK,?_⟩
  filter_upwards [hTail] with s hs
  intro t ht
  let z : Point := (s,t)
  have hz : z ∈ Scl := ht
  let U := fderivWithin ℝ f Scl z
  let V := fderivWithin ℝ a Scl z
  have hfD : fderivWithin ℝ (L ∘ f) Scl z = L.comp U :=
    (L.hasFDerivAt.comp_hasFDerivWithinAt z (hf z hz).hasFDerivWithinAt).fderivWithin (hUnique z hz)
  have haD : fderivWithin ℝ (L ∘ a) Scl z = L.comp V :=
    (L.hasFDerivAt.comp_hasFDerivWithinAt z (ha z hz).hasFDerivWithinAt).fderivWithin (hUnique z hz)
  have hSub : L.comp U - L.comp V = L.comp (U-V) := by
    apply ContinuousLinearMap.ext
    intro w
    simp
  have hVal : ‖(L ∘ f) z-(L ∘ a) z‖ ≤ ‖L‖ * ‖f z-a z‖ := by
    change ‖L (f z)-L (a z)‖ ≤ _
    rw [← map_sub]
    exact L.le_opNorm _
  change ‖(L ∘ f) z-(L ∘ a) z‖ +
    ‖fderivWithin ℝ (L ∘ f) Scl z-fderivWithin ℝ (L ∘ a) Scl z‖ ≤ _
  rw [hfD,haD,hSub]
  calc
    _ ≤ ‖L‖ * ‖f z-a z‖ + ‖L‖ * ‖U-V‖ :=
      add_le_add hVal (ContinuousLinearMap.opNorm_comp_le _ _)
    _ = ‖L‖ * (‖f z-a z‖ + ‖U-V‖) := (mul_add _ _ _).symm
    _ ≤ ‖L‖ * (B * ρ₀ s) :=
      mul_le_mul_of_nonneg_left (hs t ht) (norm_nonneg _)
    _ = (‖L‖ * B) * ρ₀ s := (mul_assoc _ _ _).symm
    _ ≤ K * ρ s :=
      mul_le_mul (le_add_of_nonneg_left zero_le_one) (hρ s)
        (hρ₀ s) hK.le

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.RelativeWidthJetBound.exists_positive_linearReadout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RelativeWidthJetBound.exists_positive_linearReadout

end JainFirst.Unconditional.ContinuationActualIndex
