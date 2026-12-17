module

public import JainFirst.Native.BlockF2ScalarPartition
public import JainFirst.Native.BlockF2CutoffDerivativeDecay
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# A normalized strip partition with decaying derivatives

When each far tail meets only its own cutoff support, the normalized
cutoffs take discrete values there and hence are constant on each tail.
-/

public noncomputable section

open Function Set
open scoped BigOperators ContDiff

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

local notation "Point" => (ℝ × ℝ)

/-- A finite smooth covering whose supports have one active index at each far
tail normalizes to an exact partition with bounded values and exponentially
decaying derivatives in the cylindrical coordinate. -/
theorem exists_normalized_strip_cutoffs_with_derivative_decay
    {ι : Type} [Fintype ι] (φ : ι → Point → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hcover : ∀ z ∈ Floer.closedStrip, ∃ i, φ i z ≠ 0)
    (leftIndex rightIndex : ι) (R κ : ℝ) (hκ : 0 < κ)
    (hleft : ∀ z ∈ Floer.openStrip, z.1 < -R → ∀ i ≠ leftIndex, z ∉ tsupport (φ i))
    (hright : ∀ z ∈ Floer.openStrip, R < z.1 → ∀ i ≠ rightIndex, z ∉ tsupport (φ i)) :
    ∃ χ : ι → Point → ℝ,
      (∀ i, ContDiff ℝ ∞ (χ i) ∧ tsupport (χ i) ⊆ tsupport (φ i)) ∧
      (∀ z ∈ Floer.closedStrip, ∑ i, (χ i z)^2 = 1) ∧
      (∀ i, ∀ z ∈ Floer.closedStrip, |χ i z| ≤ 1) ∧
      ∀ i, ∃ K ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip,
        ‖fderiv ℝ (χ i) z‖ ≤ K * Real.exp (-κ * |z.1|) := by
  classical
  obtain ⟨χ, hχ, hpart⟩ := exists_normalized_strip_cutoffs φ hφ hcover
  have hnorm (i : ι) (z : Point) (hz : z ∈ Floer.closedStrip) : |χ i z| ≤ 1 := by
    have hsq : (χ i z)^2 ≤ 1 :=
      (Finset.single_le_sum (f := fun j ↦ (χ j z)^2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i)).trans_eq (hpart z hz)
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    simpa only [sq_abs, one_pow] using hsq
  let T : Set ℝ := {0, 1, -1}
  have hT : IsDiscrete T := (show T.Finite by simp [T]).isDiscrete
  have hTN : T.Nonempty := ⟨0, by simp [T]⟩
  have hdiscrete (a i : ι) (z : Point) (hz : z ∈ Floer.openStrip)
      (htail : ∀ j ≠ a, z ∉ tsupport (φ j)) : χ i z ∈ T := by
    have hzero (j : ι) (hj : j ≠ a) : χ j z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h ↦ htail j hj ((hχ j).2 h))
    by_cases hi : i = a
    · subst i
      have hs := hpart z (Ioo_subset_Icc_self hz)
      rw [Finset.sum_eq_single a (fun j _ hj ↦ by
        rw [hzero j hj, zero_pow two_ne_zero]) (fun h ↦ (h (Finset.mem_univ _)).elim)] at hs
      have hs' : χ a z = 1 ∨ χ a z = -1 :=
        sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa only [one_pow] using hs)
      rcases hs' with h | h <;> simp [T, h]
    · simp [T, hzero i hi]
  refine ⟨χ, hχ, hpart, hnorm, fun i ↦ ?_⟩
  let SLeft : Set Point := Iio (-R) ×ˢ Ioo 0 1
  let SRight : Set Point := Ioi R ×ˢ Ioo 0 1
  have hL : IsPreconnected SLeft := isPreconnected_Iio.prod isPreconnected_Ioo
  have hR : IsPreconnected SRight := isPreconnected_Ioi.prod isPreconnected_Ioo
  have hLmap : MapsTo (χ i) SLeft T := fun z hz ↦
    hdiscrete leftIndex i z hz.2 (hleft z hz.2 hz.1)
  have hRmap : MapsTo (χ i) SRight T := fun z hz ↦
    hdiscrete rightIndex i z hz.2 (hright z hz.2 hz.1)
  obtain ⟨cLeft, -, hcLeft⟩ :=
    hL.eqOn_const_of_mapsTo hT (hχ i).1.continuous.continuousOn hLmap hTN
  obtain ⟨cRight, -, hcRight⟩ :=
    hR.eqOn_const_of_mapsTo hT (hχ i).1.continuous.continuousOn hRmap hTN
  exact exists_expDecay_fderiv_of_constant_strip_tails (χ i) ((hχ i).1.of_le (by simp)) hκ
    (fun z hz h↦ hcLeft ⟨h, hz⟩) (fun z hz h ↦ hcRight ⟨h, hz⟩)

end JainFirst.Native.Slice.Block
