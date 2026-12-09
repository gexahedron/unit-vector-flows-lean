module

public import JainFirst.NativeInterface.V2.ConsecutiveBlockClusterReadback
public import JainFirst.NativeInterface.V2.ConsecutiveBlockSeparation
public import JainFirst.NativeInterface.V2.AffineProjectiveBlockRatios
import all JainFirst.NativeInterface.V2.ConsecutiveBlockClusterReadback
import all JainFirst.NativeInterface.V2.AffineProjectiveBlockRatios
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.Floer.ConsecutiveMarkBlockMasks
import all JainFirst.Floer.V4.Coherence
import JainFirst.NativeInterface.V2.AffineRealMarkSides

/-! Masks whose interval does not consist of whole finite clusters vanish
in a neighborhood of the projective boundary marking data. -/

open Complex Filter Function Set
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice ProjectiveBlock

set_option backward.isDefEq.respectTransparency false

namespace ProjectiveBlock

def radialPolynomial (w u v : ℂ) : ℝ := normSq (radialDiff w u) * normSq (denominator v)

def gapPolynomial (u v : ℂ) : ℝ := normSq (markDiff u v)

private theorem continuous_radialPolynomial :
    Continuous (fun q : ℂ × ℂ × ℂ ↦ radialPolynomial q.1 q.2.1 q.2.2) := by
  unfold radialPolynomial radialDiff numerator denominator
  exact (contDiff_normSq.continuous.comp (by fun_prop)).mul
    (contDiff_normSq.continuous.comp (by fun_prop))

private theorem continuous_gapPolynomial : Continuous (fun q : ℂ × ℂ ↦ gapPolynomial q.1 q.2) := by
  simp only [gapPolynomial,markDiff_eq]
  exact contDiff_normSq.continuous.comp (by fun_prop)

private theorem radialPolynomial_real (w : ℂ) (x y : ℝ) :
    radialPolynomial w (realBoundaryPoint x) (realBoundaryPoint y) =
      (‖w - (x : ℂ)‖ ^ 2) * (normSq (denominator (realBoundaryPoint x)) *
        normSq (denominator (realBoundaryPoint y))) := by
  rw [radialPolynomial,radialDiff_real,Complex.normSq_mul,normSq_eq_norm_sq (w - (x : ℂ)),mul_assoc]

private theorem gapPolynomial_real (x y : ℝ) :
    gapPolynomial (realBoundaryPoint x) (realBoundaryPoint y) =
      (y-x)^2 * (normSq (denominator (realBoundaryPoint x)) * normSq (denominator (realBoundaryPoint y))) := by
  rw [gapPolynomial,markDiff_real,Complex.normSq_mul,normSq_mul,normSq_real]

private theorem denominator_normSq_pos {u : ℂ} (hu : u ≠ 1) : 0 < normSq (denominator u) := by
  rw [normSq_eq_norm_sq]
  exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hu.symm)) 2

private theorem gapPolynomial_pos {u v : ℂ} (h : u ≠ v) : 0 < gapPolynomial u v := by
  rw [gapPolynomial,normSq_eq_norm_sq]
  exact pow_pos (norm_pos_iff.mpr (markDiff_ne h)) 2

private theorem radialPolynomial_left_output (w v : ℂ) : radialPolynomial w 1 v = gapPolynomial 1 v := by
  have h : markDiff 1 v = (-2 * I) * denominator v := by
    rw [markDiff_eq,denominator]
    ring
  have hR : radialDiff w 1 = -2 * I := by
    unfold radialDiff numerator denominator
    ring
  simp only [radialPolynomial,gapPolynomial,h,hR,normSq_mul]

private theorem radialPolynomial_right_output (w u : ℂ) : radialPolynomial w u 1 = 0 := by
  simp [radialPolynomial,denominator]

private theorem gapPolynomial_self (u : ℂ) : gapPolynomial u u = 0 := by
  simp [gapPolynomial,markDiff_eq]

private theorem radialPolynomial_pos_of_finite (w : ℂ) (x y : ℝ) (hw : w ≠ (x : ℂ)) :
    0 < radialPolynomial w (realBoundaryPoint x) (realBoundaryPoint y) := by
  rw [radialPolynomial_real]
  exact mul_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw)) 2)
    (mul_pos (denominator_normSq_pos (realBoundaryPoint_ne_one x))
      (denominator_normSq_pos (realBoundaryPoint_ne_one y)))

end ProjectiveBlock

variable {n : ℕ} {B : ConsecutiveMarkBlock n} {x : Fin n → ℝ} {w : ℂ}

private theorem blockMask_exterior_polynomial (hx : StrictMono x)
    (h : blockMask x B w ≠ 0) {j : Fin n} (hj : j ∉ Icc B.first B.last) :
    4 * radialPolynomial w (realBoundaryPoint (x B.first)) (realBoundaryPoint (x j)) <
      gapPolynomial (realBoundaryPoint (x B.first)) (realBoundaryPoint (x j)) := by
  have hA := blockMask_exterior_lt hx h hj
  have hR : 0 ≤ 2 * B.radius x w := mul_nonneg (by norm_num) (norm_nonneg _)
  have hSq := (sq_lt_sq₀ hR (abs_nonneg _)).mpr hA
  rw [sq_abs] at hSq
  have hSq' : 4 * ‖w - (x B.first : ℂ)‖ ^ 2 < (x j - x B.first)^2 := by
    unfold ConsecutiveMarkBlock.radius at hSq
    nlinarith only [hSq]
  have hm := mul_lt_mul_of_pos_right hSq' (mul_pos
    (denominator_normSq_pos (realBoundaryPoint_ne_one (x B.first)))
    (denominator_normSq_pos (realBoundaryPoint_ne_one (x j))))
  simpa only [radialPolynomial_real,gapPolynomial_real,mul_assoc] using hm

private theorem blockMask_interior_polynomial (hx : StrictMono x)
    (hw : w ≠ (x B.first : ℂ)) (h : blockMask x B w ≠ 0)
    {j : Fin n} (hj : j ∈ Icc B.first B.last) :
    9 * gapPolynomial (realBoundaryPoint (x B.first)) (realBoundaryPoint (x j)) <
      4 * radialPolynomial w (realBoundaryPoint (x B.first)) (realBoundaryPoint (x j)) := by
  have hxj : 0 ≤ x j - x B.first := sub_nonneg.mpr (hx.monotone hj.1)
  have hW : x j - x B.first ≤ B.width x := sub_le_sub_right (hx.monotone hj.2) _
  have hw' : 0 < B.radius x w := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
  have hW' := blockMask_width_lt hx hw' h
  have hmul : 0 ≤ (3 / 2 : ℝ) * (x j - x B.first) := by positivity
  have hR : (3 / 2 : ℝ) * (x j - x B.first) < B.radius x w := by
    linarith only [hW,hW']
  have hSq := (sq_lt_sq₀ hmul hw'.le).mpr hR
  have hSq' : 9 * (x j - x B.first)^2 < 4 * ‖w - (x B.first : ℂ)‖ ^ 2 := by
    unfold ConsecutiveMarkBlock.radius at hSq
    nlinarith only [hSq]
  have hm := mul_lt_mul_of_pos_right hSq' (mul_pos
    (denominator_normSq_pos (realBoundaryPoint_ne_one (x B.first)))
    (denominator_normSq_pos (realBoundaryPoint_ne_one (x j))))
  simpa only [radialPolynomial_real,gapPolynomial_real,mul_assoc] using hm

private def MaskVanishesNear (B : ConsecutiveMarkBlock n) (u : Fin n → ℂ) (w : ℂ) : Prop :=
  ∀ᶠ p : (Fin n → ℂ) × ℂ in 𝓝 (u,w),
    ∀ x : Fin n → ℝ, StrictMono x → (∀ j, p.1 j = realBoundaryPoint (x j)) →
      p.2 ≠ (x B.first : ℂ) → blockMask x B p.2 = 0

private theorem maskVanishesNear_of_exterior (u : Fin n → ℂ) (w : ℂ) {j : Fin n}
    (hj : j ∉ Icc B.first B.last)
    (h : gapPolynomial (u B.first) (u j) < 4 * radialPolynomial w (u B.first) (u j)) :
    MaskVanishesNear B u w := by
  have hU (i : Fin n) : Continuous (fun p : (Fin n → ℂ) × ℂ ↦ p.1 i) :=
    (continuous_apply i).comp continuous_fst
  have hL := continuous_gapPolynomial.comp ((hU B.first).prodMk (hU j))
  have hR := (continuous_const (y := (4 : ℝ))).mul (continuous_radialPolynomial.comp
    (continuous_snd.prodMk ((hU B.first).prodMk (hU j))))
  have H : ∀ᶠ p : (Fin n → ℂ) × ℂ in 𝓝 (u,w),
      gapPolynomial (p.1 B.first) (p.1 j) < 4 * radialPolynomial p.2 (p.1 B.first) (p.1 j) :=
    hL.continuousAt.tendsto.eventually_lt hR.continuousAt.tendsto h
  unfold MaskVanishesNear
  filter_upwards [H] with p hp
  intro x hx hU' _
  rw [hU' B.first,hU' j] at hp
  by_contra hA
  exact (blockMask_exterior_polynomial hx hA hj).not_gt hp

private theorem maskVanishesNear_of_interior (u : Fin n → ℂ) (w : ℂ) {j : Fin n}
    (hj : j ∈ Icc B.first B.last)
    (h : 4 * radialPolynomial w (u B.first) (u j) < 9 * gapPolynomial (u B.first) (u j)) :
    MaskVanishesNear B u w := by
  have hU (i : Fin n) : Continuous (fun p : (Fin n → ℂ) × ℂ ↦ p.1 i) :=
    (continuous_apply i).comp continuous_fst
  have hL := (continuous_const (y := (4 : ℝ))).mul (continuous_radialPolynomial.comp
    (continuous_snd.prodMk ((hU B.first).prodMk (hU j))))
  have hR := (continuous_const (y := (9 : ℝ))).mul (continuous_gapPolynomial.comp ((hU B.first).prodMk (hU j)))
  have H : ∀ᶠ p : (Fin n → ℂ) × ℂ in 𝓝 (u,w),
      4 * radialPolynomial p.2 (p.1 B.first) (p.1 j) < 9 * gapPolynomial (p.1 B.first) (p.1 j) :=
    hL.continuousAt.tendsto.eventually_lt hR.continuousAt.tendsto h
  unfold MaskVanishesNear
  filter_upwards [H] with p hp
  intro x hx hU' hw
  rw [hU' B.first,hU' j] at hp
  by_contra hA
  exact (blockMask_interior_polynomial hx hw hA hj).not_gt hp

variable {O : Type} {m : ℕ}
  {X : Fin (n+2) → O} {Y : Fin (m+2) → O}
  {ds : ℕ → Domain (n+1)} {d : Domain (m+1)} {φ : ℕ → DiscAutomorphism}
  {π : Fin (n+2) → Fin (m+2)}

set_option maxHeartbeats 1800000 in
/-- An unexpanded parent block vanishes locally under the actual finite
cluster assignment of a marked component limit. -/
theorem componentLimit_unexpandedMask_eventually_eq_zero (hm : 1 ≤ m)
    (hφ : V4.ComponentLimit X Y ds d φ π) (B : ConsecutiveMarkBlock (n+1))
    (hB : B ∉ range (componentLimit_blockLayout hm hφ).expandBlock)
    (w : ℂ) (hw : ∀ i, w ≠ (finiteCoordinate d i : ℂ)) :
    let u (i : Fin (n+1)) := (outputFrame d).toFun (d.puncture (π i.succ))
    ∀ᶠ p : (Fin (n+1) → ℂ) × ℂ in 𝓝 (u,w),
      ∀ x : Fin (n+1) → ℝ, StrictMono x → (∀ j, p.1 j = realBoundaryPoint (x j)) →
        p.2 ≠ (x B.first : ℂ) → blockMask x B p.2 = 0 := by
  let u (i : Fin (n+1)) := (outputFrame d).toFun (d.puncture (π i.succ))
  change MaskVanishesNear B u w
  have hf {i : Fin (n+1)} {k : Fin (m+1)} (h : π i.succ = k.succ) :
      u i = realBoundaryPoint (finiteCoordinate d k) := by simp only [u,h,outputFrame_input]
  have hOut {i : Fin (n+1)} (h : π i.succ = 0) : u i = 1 := by simp only [u,h,outputFrame_output]
  rcases Fin.eq_zero_or_eq_succ (π B.first.succ) with h0 | ⟨i,hi⟩
  · let a := (componentLimit_blockLayout hm hφ).first 0
    have ha : π a.succ = (0 : Fin (m+1)).succ := cluster_firstFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ) _
    have hA := hf ha
    have hPos : 0 < gapPolynomial (u B.first) (u a) := by
      rw [hOut h0,hA]
      exact gapPolynomial_pos (realBoundaryPoint_ne_one _).symm
    have hEq : radialPolynomial w (u B.first) (u a) = gapPolynomial (u B.first) (u a) := by
      rw [hOut h0,radialPolynomial_left_output]
    by_cases h : a ∈ Icc B.first B.last
    · exact maskVanishesNear_of_interior u w h (by linarith only [hEq,hPos])
    · exact maskVanishesNear_of_exterior u w h (by linarith only [hEq,hPos])
  rcases Fin.eq_zero_or_eq_succ (π B.last.succ) with h0 | ⟨j,hj⟩
  · apply maskVanishesNear_of_interior u w (show B.last ∈ Icc B.first B.last from ⟨B.first_le_last,le_rfl⟩)
    rw [hOut h0,radialPolynomial_right_output,mul_zero]
    exact mul_pos (by norm_num) (gapPolynomial_pos (by rw [hf hi]; exact realBoundaryPoint_ne_one _))
  have hPos : 0 < radialPolynomial w (u B.first) (u B.last) := by
    rw [hf hi,hf hj]
    exact radialPolynomial_pos_of_finite _ _ _ (hw i)
  rcases componentLimit_unexpanded_splits hm hφ B hi hj hB with ⟨a,ha,hπ⟩ | ⟨a,ha,hπ⟩
  · apply maskVanishesNear_of_exterior u w (ConsecutiveMarkBlock.neighbor_outside (Or.inl ha))
    rw [hf hi,hf hπ,gapPolynomial_self]
    exact mul_pos (by norm_num) (radialPolynomial_pos_of_finite _ _ _ (hw i))
  · by_cases h : 4 * radialPolynomial w (u B.first) (u B.last) < 9 * gapPolynomial (u B.first) (u B.last)
    · exact maskVanishesNear_of_interior u w ⟨B.first_le_last,le_rfl⟩ h
    · have hA : u a = u B.last := (hf hπ).trans (hf hj).symm
      apply maskVanishesNear_of_exterior u w (ConsecutiveMarkBlock.neighbor_outside (Or.inr ha))
      rw [hA]
      linarith only [le_of_not_gt h,hPos]

end JainFirst.NativeInterface.V2
