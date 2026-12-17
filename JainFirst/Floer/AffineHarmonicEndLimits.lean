module

public import JainFirst.Floer.AffineHarmonicEndRadii
public import JainFirst.NativeInterface.V2.AffineRealMarkSides
import all JainFirst.Floer.AffineHarmonicEndRadii
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineSpliceLimits
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-! Full input cutoff limits at singleton clusters, including neighbors escaping at the output. -/

public noncomputable section

open Complex Filter Finset Function Set TauCeti
open scoped Topology

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {n m : ℕ}

/-- The finite affine readback of a mark, with the shared output at one. -/
def affineReadbackMark (d : Domain n) (a b : ℝ) : Fin (n + 1) → ℂ :=
  Fin.cases 1 (fun i ↦ realBoundaryPoint ((finiteCoordinate d i - b) / a))

@[simp] theorem affineReadbackMark_zero (d : Domain n) (a b : ℝ) :
    affineReadbackMark d a b 0 = 1 := by
  simp only [affineReadbackMark,Fin.cases_zero]

@[simp] theorem affineReadbackMark_succ (d : Domain n) (a b : ℝ) (i : Fin n) :
    affineReadbackMark d a b i.succ = realBoundaryPoint ((finiteCoordinate d i - b) / a) := by
  simp only [affineReadbackMark,Fin.cases_succ]

theorem affineReadbackMark_one_zero (d : Domain n) (j : Fin (n + 1)) :
    affineReadbackMark d 1 0 j = (outputFrame d).toFun (d.puncture j) := by
  cases j using Fin.cases with
  | zero => simp only [affineReadbackMark_zero,outputFrame_output]
  | succ i => simp only [affineReadbackMark_succ,sub_zero,div_one,outputFrame_input]

/-- Finite marked convergence can be read directly as convergence in real coordinates. -/
theorem affineReadback_finiteCoordinate_tendsto (ds : ℕ → Domain n) (d : Domain m)
    (a b : ℕ → ℝ) (i : Fin n) (l : Fin m)
    (h : Tendsto (fun k ↦ affineReadbackMark (ds k) (a k) (b k) i.succ) atTop
      (𝓝 (affineReadbackMark d 1 0 l.succ))) :
    Tendsto (fun k ↦ (finiteCoordinate (ds k) i - b k) / a k) atTop (𝓝 (finiteCoordinate d l)) := by
  apply tendsto_real_of_tendsto_realBoundaryPoint
  simpa only [affineReadbackMark_succ,Function.comp_def,sub_zero,div_one] using h

private def markGapDenominator (x : ℝ) (z : ℂ) : ℂ :=
  (x : ℂ) * (1 - z) - Complex.I * (1 + z)

private def markReciprocal (x : ℝ) (z : ℂ) : ℝ := ((1 - z) / markGapDenominator x z).re

private theorem markGapDenominator_real (x y : ℝ) :
    markGapDenominator x (realBoundaryPoint y) = ((x : ℂ) - (y : ℂ)) * (1 - realBoundaryPoint y) := by
  let z := realBoundaryPoint y
  have hD : 1 - z ≠ 0 := sub_ne_zero.mpr (realBoundaryPoint_ne_one y).symm
  have hW : inverseCayley z = (y : ℂ) := inverseCayley_cayley (by simp)
  unfold markGapDenominator
  rw [← hW]
  change (x : ℂ) * (1 - z) - I * (1 + z) = ((x : ℂ) - I * (1 + z) / (1 - z)) * (1 - z)
  rw [sub_mul, div_mul_cancel₀ _ hD]

private theorem markGapDenominator_real_ne {x y : ℝ} (h : x ≠ y) :
    markGapDenominator x (realBoundaryPoint y) ≠ 0 := by
  rw [markGapDenominator_real, ← Complex.ofReal_sub]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr h))
    (sub_ne_zero.mpr (realBoundaryPoint_ne_one y).symm)

private theorem markGapDenominator_one_ne (x : ℝ) : markGapDenominator x 1 ≠ 0 := by
  simp only [markGapDenominator,sub_self,mul_zero,zero_sub,neg_ne_zero,mul_ne_zero_iff]
  exact ⟨Complex.I_ne_zero,by norm_num⟩

private theorem markReciprocal_one (x : ℝ) : markReciprocal x 1 = 0 := by
  simp only [markReciprocal,sub_self,zero_div,zero_re]

private theorem markReciprocal_real (x y : ℝ) :
    markReciprocal x (realBoundaryPoint y) = (x - y)⁻¹ := by
  have hD : 1 - realBoundaryPoint y ≠ 0 := sub_ne_zero.mpr (realBoundaryPoint_ne_one y).symm
  rw [markReciprocal, markGapDenominator_real, div_eq_mul_inv,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ hD,one_mul,
    ← Complex.ofReal_sub,← Complex.ofReal_inv,Complex.ofReal_re]

private theorem markReciprocal_continuousAt {x : ℝ} {z : ℂ} (h : markGapDenominator x z ≠ 0) :
    ContinuousAt (fun p : ℝ × ℂ ↦ markReciprocal p.1 p.2) (x,z) := by
  have hg : Continuous (fun p : ℝ × ℂ ↦ markGapDenominator p.1 p.2) := by
    unfold markGapDenominator
    fun_prop
  have hf : Continuous (fun p : ℝ × ℂ ↦ (1 : ℂ) - p.2) := continuous_const.sub continuous_snd
  exact (Complex.continuous_re.continuousAt).comp (hf.continuousAt.div hg.continuousAt h)

private def fullReciprocal (d : Domain n) (i : Fin n) : Fin (n + 1) → ℝ :=
  Fin.cases 0 (fun j ↦ (finiteCoordinate d i - finiteCoordinate d j)⁻¹)

private theorem fullReciprocal_preceding (d : Domain n) (i : Fin n) :
    finiteUpper 0 (fullReciprocal d i) = precedingReciprocal d i := by
  apply le_antisymm
  · apply (finiteUpper_le_iff 0).mpr
    intro j
    cases j using Fin.cases with
    | zero => exact precedingReciprocal_nonneg d i
    | succ j =>
      simpa only [fullReciprocal,Fin.cases_succ,precedingReciprocal] using
        le_finiteUpper i (fun k ↦ (finiteCoordinate d i - finiteCoordinate d k)⁻¹) j
  · apply (finiteUpper_le_iff i).mpr
    intro j
    exact le_finiteUpper 0 (fullReciprocal d i) j.succ

private theorem fullReciprocal_following (d : Domain n) (i : Fin n) :
    finiteUpper 0 (fun j ↦ -fullReciprocal d i j) = followingReciprocal d i := by
  have h (j : Fin n) : -fullReciprocal d i j.succ = (finiteCoordinate d j - finiteCoordinate d i)⁻¹ := by
    change -(finiteCoordinate d i - finiteCoordinate d j)⁻¹ = _
    rw [← inv_neg,neg_sub]
  apply le_antisymm
  · apply (finiteUpper_le_iff 0).mpr
    intro j
    cases j using Fin.cases with
    | zero =>
      change -(0 : ℝ) ≤ followingReciprocal d i
      rw [neg_zero]
      exact followingReciprocal_nonneg d i
    | succ j =>
      rw [h]
      simpa only [followingReciprocal] using le_finiteUpper i (fun k ↦ (finiteCoordinate d k - finiteCoordinate d i)⁻¹) j
  · apply (finiteUpper_le_iff i).mpr
    intro j
    rw [← h j]
    exact le_finiteUpper 0 (fun k ↦ -fullReciprocal d i k) j.succ

private theorem markReciprocal_affineReadbackMark (d : Domain n) (a b : ℝ) (i : Fin n) (j : Fin (n + 1)) :
    markReciprocal ((finiteCoordinate d i - b) / a) (affineReadbackMark d a b j) = a * fullReciprocal d i j := by
  cases j using Fin.cases with
  | zero => change markReciprocal _ 1 = a * 0; rw [markReciprocal_one,mul_zero]
  | succ j =>
    change markReciprocal ((finiteCoordinate d i - b) / a) (realBoundaryPoint ((finiteCoordinate d j - b) / a)) =
      a * (finiteCoordinate d i - finiteCoordinate d j)⁻¹
    rw [markReciprocal_real, ← sub_div, sub_sub_sub_cancel_right, inv_div, div_eq_mul_inv]

set_option maxHeartbeats 800000 in
/-- The complete input cutoff converges in the actual affine readback at any singleton
finite cluster. Other marks may escape to the output or have coincident finite limits. -/
theorem harmonicAffineEndRadii_input_div_tendsto (ds : ℕ → Domain n) (d : Domain m)
    (hn : 2 ≤ n) (hm : 2 ≤ m) (i : Fin n) (l : Fin m) (a b : ℕ → ℝ) (ha : ∀ k, 0 < a k)
    (π : Fin (n + 1) → Fin (m + 1)) (hπ : Surjective π)
    (hL : π i.succ = l.succ) (hsingle : ∀ j, π j = π i.succ → j = i.succ)
    (hMarks : ∀ j, Tendsto (fun k ↦ affineReadbackMark (ds k) (a k) (b k) j) atTop
      (𝓝 (affineReadbackMark d 1 0 (π j)))) :
    Tendsto (fun k ↦ (harmonicAffineEndRadii (ds k) hn).input i / a k) atTop
      (𝓝 ((harmonicAffineEndRadii d hm).input l)) := by
  let x (k : ℕ) := (finiteCoordinate (ds k) i - b k) / a k
  let y := finiteCoordinate d l
  have hx : Tendsto x atTop (𝓝 y) := by
    have h := hMarks i.succ
    rw [hL] at h
    exact affineReadback_finiteCoordinate_tendsto ds d a b i l h
  have hSeq (j : Fin (n + 1)) : Tendsto (fun k ↦ a k * fullReciprocal (ds k) i j) atTop
      (𝓝 (fullReciprocal d l (π j))) := by
    by_cases hj : j = i.succ
    · subst j
      change Tendsto (fun k ↦ a k * (finiteCoordinate (ds k) i - finiteCoordinate (ds k) i)⁻¹) atTop _
      rw [hL]
      change Tendsto _ atTop (𝓝 ((finiteCoordinate d l - finiteCoordinate d l)⁻¹))
      simp only [sub_self,inv_zero,mul_zero]
      exact tendsto_const_nhds
    · have hDen : markGapDenominator y (affineReadbackMark d 1 0 (π j)) ≠ 0 := by
        rcases Fin.eq_zero_or_eq_succ (π j) with h0 | ⟨l',hl'⟩
        · rw [h0]
          exact markGapDenominator_one_ne y
        · rw [hl']
          change markGapDenominator y (realBoundaryPoint ((finiteCoordinate d l' - 0) / 1)) ≠ 0
          rw [sub_zero,div_one]
          apply markGapDenominator_real_ne
          intro hEq
          have he := (coordinate_strictMono d).injective hEq
          exact hj (hsingle j (hl'.trans (he ▸ hL.symm)))
      have ht := (markReciprocal_continuousAt hDen).tendsto.comp (hx.prodMk_nhds (hMarks j))
      change Tendsto (fun k ↦ markReciprocal (x k) (affineReadbackMark (ds k) (a k) (b k) j)) atTop
        (𝓝 (markReciprocal y (affineReadbackMark d 1 0 (π j)))) at ht
      rw [show markReciprocal y (affineReadbackMark d 1 0 (π j)) = fullReciprocal d l (π j) by
        simpa only [y,sub_zero,div_one,one_mul] using markReciprocal_affineReadbackMark d 1 0 l (π j)] at ht
      simpa only [x, markReciprocal_affineReadbackMark] using ht
  have hP := tendsto_finiteUpper 0 hSeq
  have hN := tendsto_finiteUpper (0 : Fin (n + 1)) (fun j ↦ (hSeq j).neg)
  have hLimP : finiteUpper 0 (fun j ↦ fullReciprocal d l (π j)) = precedingReciprocal d l :=
    (finiteUpper_comp_surj 0 0 hπ _).trans (fullReciprocal_preceding d l)
  have hLimN : finiteUpper 0 (fun j ↦ -fullReciprocal d l (π j)) = followingReciprocal d l :=
    (finiteUpper_comp_surj 0 0 hπ _).trans (fullReciprocal_following d l)
  have hNP (k : ℕ) : finiteUpper 0 (fun j ↦ -(a k * fullReciprocal (ds k) i j)) = a k * followingReciprocal (ds k) i := by
    simp only [← mul_neg, finiteUpper_mul _ _ (ha k), fullReciprocal_following]
  have hPP (k : ℕ) : finiteUpper 0 (fun j ↦ a k * fullReciprocal (ds k) i j) = a k * precedingReciprocal (ds k) i := by
    simp only [finiteUpper_mul _ _ (ha k), fullReciprocal_preceding]
  have hTP : Tendsto (fun k ↦ a k * precedingReciprocal (ds k) i) atTop (𝓝 (precedingReciprocal d l)) := by
    simpa only [hLimP,hPP] using hP
  have hTN : Tendsto (fun k ↦ a k * followingReciprocal (ds k) i) atTop (𝓝 (followingReciprocal d l)) := by
    simpa only [hLimN,hNP] using hN
  have hC : Tendsto (fun k ↦ a k * harmonicClearance (ds k) i) atTop (𝓝 (harmonicClearance d l)) := by
    simpa only [harmonicClearance, mul_add] using hTP.add hTN
  have h := ((tendsto_const_nhds (x := (8 : ℝ))).mul hC).inv₀
    (mul_ne_zero (by norm_num) (harmonicClearance_pos d hm l).ne')
  change Tendsto (fun k ↦ (8 * (a k * harmonicClearance (ds k) i))⁻¹) atTop
    (𝓝 ((harmonicAffineEndRadii d hm).input l)) at h
  have he (k : ℕ) : (8 * (a k * harmonicClearance (ds k) i))⁻¹ =
      (harmonicAffineEndRadii (ds k) hn).input i / a k := by
    change (8 * (a k * harmonicClearance (ds k) i))⁻¹ = (8 * harmonicClearance (ds k) i)⁻¹ / a k
    rw [show 8 * (a k * harmonicClearance (ds k) i) = a k * (8 * harmonicClearance (ds k) i) by ring,
      mul_inv_rev,div_eq_mul_inv]
  simpa only [he] using h

/-- The ordered width is the difference of the largest and smallest
finite coordinates, which is insensitive to multiplicities in a limit. -/
private theorem coordinateWidth_eq_extrema {n : ℕ} (x : Fin n → ℝ) (hn : 1 ≤ n) (hx : Monotone x) :
    coordinateWidth x hn = finiteUpper ⟨0,hn⟩ x + finiteUpper ⟨0,hn⟩ (fun j ↦ -x j) := by
  let i : Fin n := ⟨0,hn⟩
  let j : Fin n := ⟨n-1,by omega⟩
  have hmax : finiteUpper i x = x j := le_antisymm
    ((finiteUpper_le_iff i).mpr (fun k ↦ hx (by have hk := k.isLt; change k.val ≤ n-1; omega)))
    (le_finiteUpper i x j)
  have hmin : finiteUpper i (fun k ↦ -x k) = -x i := le_antisymm
    ((finiteUpper_le_iff i).mpr (fun k ↦ neg_le_neg (hx (Nat.zero_le k.val))))
    (le_finiteUpper i (fun k ↦ -x k) i)
  rw [hmax,hmin]
  rfl

set_option maxHeartbeats 800000 in
/-- The output center and full cutoff converge when the output cluster is a singleton.
Every finite mark then has a finite limit in the observed output frame. -/
theorem harmonicAffineEndRadii_output_readback_tendsto (ds : ℕ → Domain n) (d : Domain m)
    (hn : 2 ≤ n) (hm : 2 ≤ m) (a b : ℕ → ℝ) (ha : ∀ k, 0 < a k)
    (π : Fin (n + 1) → Fin (m + 1)) (hπ : Surjective π) (h0 : π 0 = 0)
    (hsingle : ∀ j, π j = 0 → j = 0)
    (hMarks : ∀ j, Tendsto (fun k ↦ affineReadbackMark (ds k) (a k) (b k) j) atTop
      (𝓝 (affineReadbackMark d 1 0 (π j)))) :
    Tendsto (fun k ↦ (affineOutputAnchor (ds k) ((by decide : 1 ≤ 2).trans hn) - b k) / a k) atTop
      (𝓝 (affineOutputAnchor d ((by decide : 1 ≤ 2).trans hm))) ∧
      Tendsto (fun k ↦ (harmonicAffineEndRadii (ds k) hn).output / a k) atTop
        (𝓝 ((harmonicAffineEndRadii d hm).output)) := by
  let hn₁ : 1 ≤ n := (by decide : 1 ≤ 2).trans hn
  let hm₁ : 1 ≤ m := (by decide : 1 ≤ 2).trans hm
  let i : Fin n := ⟨0,hn₁⟩
  let l : Fin m := ⟨0,hm₁⟩
  have hNe (j : Fin n) : π j.succ ≠ 0 := fun h ↦ j.succ_ne_zero (hsingle j.succ h)
  let τ (j : Fin n) : Fin m := (π j.succ).pred (hNe j)
  have hτ (j : Fin n) : (τ j).succ = π j.succ := Fin.succ_pred _ _
  have hSurj : Surjective τ := by
    intro l'
    obtain ⟨k,hk⟩ := hπ l'.succ
    cases k using Fin.cases with
    | zero => exact (l'.succ_ne_zero (hk.symm.trans h0)).elim
    | succ k => exact ⟨k,Fin.succ_injective _ ((hτ k).trans hk)⟩
  let x (k : ℕ) (j : Fin n) : ℝ := (finiteCoordinate (ds k) j - b k) / a k
  let y := finiteCoordinate d
  have hx (j : Fin n) : Tendsto (fun k ↦ x k j) atTop (𝓝 (y (τ j))) := by
    have h := hMarks j.succ
    rw [← hτ j] at h
    exact affineReadback_finiteCoordinate_tendsto ds d a b j (τ j) h
  have hM (k : ℕ) : Monotone (x k) := fun j j' hj ↦
    div_le_div_of_nonneg_right (sub_le_sub_right ((coordinate_strictMono (ds k)).monotone hj) _) (ha k).le
  have hP := tendsto_finiteUpper i hx
  have hN := tendsto_finiteUpper i (fun j ↦ (hx j).neg)
  have hLimP : finiteUpper i (fun j ↦ y (τ j)) = finiteUpper l y := finiteUpper_comp_surj i l hSurj y
  have hLimN : finiteUpper i (fun j ↦ -y (τ j)) = finiteUpper l (fun j ↦ -y j) :=
    finiteUpper_comp_surj i l hSurj (fun j ↦ -y j)
  have hMin (k : ℕ) : finiteUpper i (fun j ↦ -x k j) = -x k i :=
    le_antisymm ((finiteUpper_le_iff i).mpr (fun j ↦ neg_le_neg (hM k (Nat.zero_le j.val))))
      (le_finiteUpper i (fun j ↦ -x k j) i)
  have hMin' : finiteUpper l (fun j ↦ -y j) = -y l :=
    le_antisymm ((finiteUpper_le_iff l).mpr (fun j ↦ neg_le_neg ((coordinate_strictMono d).monotone (Nat.zero_le j.val))))
      (le_finiteUpper l (fun j ↦ -y j) l)
  constructor
  · have h := hN
    rw [hLimN,hMin'] at h
    simp only [hMin] at h
    simpa only [neg_neg,x,y,affineOutputAnchor,i,l] using h.neg
  · have hX (k : ℕ) := coordinateWidth_eq_extrema (x k) hn₁ (hM k)
    have hW : Tendsto (fun k ↦ coordinateWidth (x k) hn₁) atTop (𝓝 (coordinateWidth y hm₁)) := by
      simpa only [hX,coordinateWidth_eq_extrema y hm₁ (coordinate_strictMono d).monotone,hLimP,hLimN] using hP.add hN
    have hEq (k : ℕ) : (harmonicAffineEndRadii (ds k) hn).output / a k = 2 * coordinateWidth (x k) hn₁ := by
      rw [harmonicAffineEndRadii_output, inputWidth_eq_coordinateWidth, mul_div_assoc]
      congr 1
      dsimp only [x,coordinateWidth]
      rw [← sub_div,sub_sub_sub_cancel_right]
    have hE : (harmonicAffineEndRadii d hm).output = 2 * coordinateWidth y hm₁ := by
      rw [harmonicAffineEndRadii_output,inputWidth_eq_coordinateWidth]
    simpa only [hEq,hE] using (tendsto_const_nhds (x := (2 : ℝ))).mul hW

end JainFirst.NativeInterface.V2.MarkedAffineSplice

