module

public import JainFirst.Floer.ConsecutiveBlockCoreMasks
public import JainFirst.NativeInterface.V2.ConsecutiveBlockClusterVanishing
public import JainFirst.NativeInterface.V2.ConsecutiveBlockClusterSmoothModel
import all JainFirst.Floer.ConsecutiveMarkBlockMasks
import all JainFirst.Floer.ConsecutiveBlockCoreMasks
import all JainFirst.NativeInterface.V2.ConsecutiveBlockSeparation
import all JainFirst.NativeInterface.V2.ConsecutiveBlockClusterVanishing
import all JainFirst.NativeInterface.V2.AffineProjectiveBlockRatios

/-! Compact source-body perturbations and exact disappearance of unobserved block terms. -/

open Complex Filter Function Set
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice ProjectiveBlock

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {x : Fin n → ℝ} {B : ConsecutiveMarkBlock n} {w : ℂ}

/-- The spatial body bump of an actual block, with the collar guard at both exterior marks. -/
def blockBodyWeight (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (w : ℂ) : ℝ :=
  blockExteriorWeight x B w * blockCoreBump (blockCoreCoordinate x B w)

private theorem blockBodyWeight_support (hx : StrictMono x) (h : blockBodyWeight x B w ≠ 0) :
    0 < B.width x ∧ B.width x < 2 * w.im ∧
      9 * B.width x ^ 2 < 16 * B.radius x w ^ 2 ∧ 16 * B.radius x w ^ 2 < 25 * B.width x ^ 2 := by
  have hb : blockCoreBump (blockCoreCoordinate x B w) ≠ 0 := fun hz ↦ h (by rw [blockBodyWeight,hz,mul_zero])
  have h₀ : B.width x ≠ 0 := by
    intro hz
    apply hb
    simp only [blockCoreCoordinate,hz,ofReal_zero,div_zero,blockCoreBump_zero]
  have hW := lt_of_le_of_ne (B.width_nonneg hx.monotone) h₀.symm
  let q := blockCoreCoordinate x B w
  have hBall : ‖q - I‖ < 1 / 4 := blockCoreBump_support hb
  have him : 3 / 4 < q.im := by
    have him' := Complex.abs_im_le_norm (q - I)
    rw [sub_im,I_im] at him'
    linarith only [hBall,(abs_le.mp him').1]
  have him' : q.im = w.im / B.width x := by
    simp only [q,blockCoreCoordinate,div_ofReal_im,sub_im,ofReal_im,sub_zero]
  have hNorm : ‖q‖ = B.radius x w / B.width x := by
    change ‖(w - (x B.first : ℂ)) / (B.width x : ℂ)‖ = ‖w - (x B.first : ℂ)‖ / B.width x
    rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hW]
  have hLow : (3 / 4 : ℝ) < ‖q‖ := him.trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm q))
  have hHigh : ‖q‖ < 5 / 4 := by
    calc
      ‖q‖ = ‖(q-I)+I‖ := by rw [sub_add_cancel]
      _ ≤ ‖q-I‖ + ‖I‖ := norm_add_le _ _
      _ < 5 / 4 := by rw [norm_I]; linarith
  rw [him'] at him
  rw [hNorm] at hLow hHigh
  have hHeight := (lt_div_iff₀ hW).mp him
  have hRadLow := (lt_div_iff₀ hW).mp hLow
  have hRadHigh := (div_lt_iff₀ hW).mp hHigh
  have hRad : 0 ≤ B.radius x w := norm_nonneg _
  have hSL := (sq_lt_sq₀ (by positivity : 0 ≤ 3 / 4 * B.width x) hRad).2 hRadLow
  have hSH := (sq_lt_sq₀ hRad (by positivity : 0 ≤ 5 / 4 * B.width x)).2 hRadHigh
  exact ⟨hW,by linarith,by nlinarith only [hSL],by nlinarith only [hSH]⟩

theorem blockBodyWeight_eq_zero_of_im_nonpos (hx : StrictMono x) (hw : w.im ≤ 0) :
    blockBodyWeight x B w = 0 := by
  by_contra h
  obtain ⟨hW,hHeight,_,_⟩ := blockBodyWeight_support hx h
  linarith

theorem blockBodyWeight_zero_on_entireBlockCore (hn : 1 ≤ n) (x : Fin n → ℝ)
    (hx : StrictMono x) (hWidth : 0 < (ConsecutiveMarkBlock.entire hn).width x)
    {w : ℂ} (hw : w ∈ entireBlockCore hn x) (B : ConsecutiveMarkBlock n)
    (hB : B ≠ ConsecutiveMarkBlock.entire hn) : blockBodyWeight x B w = 0 := by
  rw [blockBodyWeight,blockExteriorWeight_zero_on_entireBlockCore hn x hx hWidth hw B hB,zero_mul]

private theorem bodySupport_exterior_polynomial (hx : StrictMono x) (h : blockBodyWeight x B w ≠ 0)
    {j : Fin n} (hj : j ∉ Icc B.first B.last) :
    4 * radialPolynomial w (realBoundaryPoint (x B.first)) (realBoundaryPoint (x j)) <
      gapPolynomial (realBoundaryPoint (x B.first)) (realBoundaryPoint (x j)) := by
  have hExt : blockExteriorWeight x B w ≠ 0 := fun hz ↦ h (by rw [blockBodyWeight,hz,zero_mul])
  obtain ⟨i,hi,hGap⟩ := B.exists_neighbor_dist_le hx.monotone hj
  have hA := (blockExteriorWeight_neighbor_lt hx hExt hi).trans_le hGap
  have hSq := (sq_lt_sq₀ (mul_nonneg (by norm_num) (norm_nonneg _)) (abs_nonneg _)).mpr hA
  rw [sq_abs] at hSq
  have hSq' : 4 * ‖w - (x B.first : ℂ)‖ ^ 2 < (x j - x B.first)^2 := by
    nlinarith only [hSq]
  have hm := mul_lt_mul_of_pos_right hSq' (mul_pos
    (denominator_normSq_pos (realBoundaryPoint_ne_one (x B.first)))
    (denominator_normSq_pos (realBoundaryPoint_ne_one (x j))))
  simpa only [radialPolynomial_real,gapPolynomial_real,mul_assoc] using hm

private def bodyFiniteFactor (u v : ℂ) : ℝ := normSq (denominator u) * normSq (denominator v)

private theorem bodyFiniteFactor_pos (a b : ℝ) :
    0 < bodyFiniteFactor (realBoundaryPoint a) (realBoundaryPoint b) :=
  mul_pos (denominator_normSq_pos (realBoundaryPoint_ne_one a))
    (denominator_normSq_pos (realBoundaryPoint_ne_one b))

private theorem bodySupport_height_polynomial (hx : StrictMono x) (h : blockBodyWeight x B w ≠ 0)
    {j : Fin n} (hj : j ∈ Icc B.first B.last) :
    gapPolynomial (realBoundaryPoint (x B.first)) (realBoundaryPoint (x j)) <
      (2 * w.im)^2 * bodyFiniteFactor (realBoundaryPoint (x B.first)) (realBoundaryPoint (x j)) := by
  have hBW := (blockBodyWeight_support hx h).2.1
  have hGap := (sub_le_sub_right (hx.monotone hj.2) (x B.first)).trans_lt hBW
  have hNonneg : 0 ≤ x j - x B.first := sub_nonneg.mpr (hx.monotone hj.1)
  have hSq := (sq_lt_sq₀ hNonneg (hNonneg.trans hGap.le)).mpr hGap
  rw [gapPolynomial_real,← bodyFiniteFactor]
  exact mul_lt_mul_of_pos_right hSq (bodyFiniteFactor_pos _ _)

private theorem bodySupport_radial_polynomial (hx : StrictMono x) (h : blockBodyWeight x B w ≠ 0) :
    let a := realBoundaryPoint (x B.first)
    let b := realBoundaryPoint (x B.last)
    9 * gapPolynomial a b < 16 * radialPolynomial w a b ∧
      16 * radialPolynomial w a b < 25 * gapPolynomial a b := by
  dsimp only
  rw [gapPolynomial_real,radialPolynomial_real,← bodyFiniteFactor]
  simp only [← mul_assoc]
  obtain ⟨_,_,hLow,hHigh⟩ := blockBodyWeight_support hx h
  exact ⟨mul_lt_mul_of_pos_right hLow (bodyFiniteFactor_pos _ _),
    mul_lt_mul_of_pos_right hHigh (bodyFiniteFactor_pos _ _)⟩

private def BodyVanishesNear (B : ConsecutiveMarkBlock n) (u : Fin n → ℂ) (w : ℂ) : Prop :=
  ∀ᶠ q : (Fin n → ℂ) × ℂ in 𝓝 (u,w),
    ∀ x : Fin n → ℝ, StrictMono x → (∀ j, q.1 j = realBoundaryPoint (x j)) →
      blockBodyWeight x B q.2 = 0

private theorem bodyVanishesNear_test {u : Fin n → ℂ} {w : ℂ} {F : (Fin n → ℂ) × ℂ → ℝ}
    (hF : Continuous F) (h : 0 < F (u,w))
    (hTest : ∀ (x : Fin n → ℝ) (w : ℂ), StrictMono x → blockBodyWeight x B w ≠ 0 →
      F ((fun i ↦ realBoundaryPoint (x i)),w) ≤ 0) : BodyVanishesNear B u w := by
  have hNear := hF.continuousAt.eventually ((isOpen_lt continuous_const continuous_id).mem_nhds h)
  unfold BodyVanishesNear
  filter_upwards [hNear] with q hq
  intro x hx hMarks
  by_contra hActive
  have hq' : ((fun i ↦ realBoundaryPoint (x i)),q.2) = q := Prod.ext (funext hMarks).symm rfl
  have hPos := hTest x q.2 hx hActive
  rw [hq'] at hPos
  exact (not_lt_of_ge hPos) hq

private theorem continuous_bodyGap (i j : Fin n) :
    Continuous (fun q : (Fin n → ℂ) × ℂ ↦ gapPolynomial (q.1 i) (q.1 j)) := by
  let H (q : (Fin n → ℂ) × ℂ) : ℂ × ℂ := (q.1 i,q.1 j)
  have hH : Continuous H := ((continuous_apply i).comp continuous_fst).prodMk
    ((continuous_apply j).comp continuous_fst)
  exact continuous_gapPolynomial.comp hH

private theorem continuous_bodyRadial (i j : Fin n) :
    Continuous (fun q : (Fin n → ℂ) × ℂ ↦ radialPolynomial q.2 (q.1 i) (q.1 j)) := by
  let H (q : (Fin n → ℂ) × ℂ) : ℂ × ℂ × ℂ := (q.2,q.1 i,q.1 j)
  have hH : Continuous H := continuous_snd.prodMk (((continuous_apply i).comp continuous_fst).prodMk
    ((continuous_apply j).comp continuous_fst))
  exact continuous_radialPolynomial.comp hH

private theorem continuous_bodyFiniteFactor (i j : Fin n) :
    Continuous (fun q : (Fin n → ℂ) × ℂ ↦ bodyFiniteFactor (q.1 i) (q.1 j)) := by
  have hD : Continuous (fun z : ℂ ↦ normSq (denominator z)) := by
    unfold denominator
    exact contDiff_normSq.continuous.comp (continuous_const.sub continuous_id)
  exact (hD.comp ((continuous_apply i).comp continuous_fst)).mul
    (hD.comp ((continuous_apply j).comp continuous_fst))

private theorem bodyVanishesNear_of_exterior {u : Fin n → ℂ} {w : ℂ} {j : Fin n}
    (hj : j ∉ Icc B.first B.last)
    (h : gapPolynomial (u B.first) (u j) < 4 * radialPolynomial w (u B.first) (u j)) :
    BodyVanishesNear B u w := by
  let F (q : (Fin n → ℂ) × ℂ) :=
    4 * radialPolynomial q.2 (q.1 B.first) (q.1 j) - gapPolynomial (q.1 B.first) (q.1 j)
  refine bodyVanishesNear_test (F := F)
    ((continuous_const.mul (continuous_bodyRadial B.first j)).sub (continuous_bodyGap B.first j))
    (sub_pos.mpr h) ?_
  intro x w hx ha
  exact (sub_neg.mpr (bodySupport_exterior_polynomial hx ha hj)).le

private theorem bodyVanishesNear_of_height {u : Fin n → ℂ} {w : ℂ} {j : Fin n}
    (hj : j ∈ Icc B.first B.last)
    (h : (2 * w.im)^2 * bodyFiniteFactor (u B.first) (u j) < gapPolynomial (u B.first) (u j)) :
    BodyVanishesNear B u w := by
  let F (q : (Fin n → ℂ) × ℂ) :=
    gapPolynomial (q.1 B.first) (q.1 j) - (2 * q.2.im)^2 * bodyFiniteFactor (q.1 B.first) (q.1 j)
  have hIm : Continuous (fun q : (Fin n → ℂ) × ℂ ↦ (2 * q.2.im)^2) :=
    (continuous_const.mul (continuous_im.comp continuous_snd)).pow _
  refine bodyVanishesNear_test (F := F)
    ((continuous_bodyGap B.first j).sub (hIm.mul (continuous_bodyFiniteFactor B.first j)))
    (sub_pos.mpr h) ?_
  intro x w hx ha
  exact (sub_neg.mpr (bodySupport_height_polynomial hx ha hj)).le

private theorem bodyVanishesNear_of_below {u : Fin n → ℂ} {w : ℂ}
    (h : 16 * radialPolynomial w (u B.first) (u B.last) < 9 * gapPolynomial (u B.first) (u B.last)) :
    BodyVanishesNear B u w := by
  let F (q : (Fin n → ℂ) × ℂ) :=
    9 * gapPolynomial (q.1 B.first) (q.1 B.last) - 16 * radialPolynomial q.2 (q.1 B.first) (q.1 B.last)
  refine bodyVanishesNear_test (F := F)
    ((continuous_const.mul (continuous_bodyGap B.first B.last)).sub
      (continuous_const.mul (continuous_bodyRadial B.first B.last))) (sub_pos.mpr h) ?_
  intro x w hx ha
  exact (sub_neg.mpr (bodySupport_radial_polynomial hx ha).1).le

private theorem bodyVanishesNear_of_above {u : Fin n → ℂ} {w : ℂ}
    (h : 25 * gapPolynomial (u B.first) (u B.last) < 16 * radialPolynomial w (u B.first) (u B.last)) :
    BodyVanishesNear B u w := by
  let F (q : (Fin n → ℂ) × ℂ) :=
    16 * radialPolynomial q.2 (q.1 B.first) (q.1 B.last) - 25 * gapPolynomial (q.1 B.first) (q.1 B.last)
  refine bodyVanishesNear_test (F := F)
    ((continuous_const.mul (continuous_bodyRadial B.first B.last)).sub
      (continuous_const.mul (continuous_bodyGap B.first B.last))) (sub_pos.mpr h) ?_
  intro x w hx ha
  exact (sub_neg.mpr (bodySupport_radial_polynomial hx ha).2).le

variable {O : Type} {m : ℕ}
  {X : Fin (n+2) → O} {Y : Fin (m+2) → O}
  {ds : ℕ → Domain (n+1)} {d : Domain (m+1)} {φ : ℕ → DiscAutomorphism}
  {π : Fin (n+2) → Fin (m+2)}

set_option maxHeartbeats 1800000 in
/-- Every unexpanded body bump vanishes in an open neighborhood of the actual cluster limit. -/
theorem componentLimit_unexpandedBodyWeight_eventually_eq_zero (hm : 1 ≤ m)
    (hφ : V4.ComponentLimit X Y ds d φ π) (B : ConsecutiveMarkBlock (n+1))
    (hB : B ∉ range (componentLimit_blockLayout hm hφ).expandBlock)
    (w : ℂ) (hw : ∀ i, w ≠ (finiteCoordinate d i : ℂ)) :
    ∀ᶠ q : (Fin (n+1) → ℂ) × ℂ in 𝓝 (componentProjectiveMarks d π,w),
      ∀ x : Fin (n+1) → ℝ, StrictMono x → (∀ j, q.1 j = realBoundaryPoint (x j)) →
        blockBodyWeight x B q.2 = 0 := by
  let u := componentProjectiveMarks d π
  change BodyVanishesNear B u w
  have hf {i : Fin (n+1)} {k : Fin (m+1)} (h : π i.succ = k.succ) :
      u i = realBoundaryPoint (finiteCoordinate d k) := by simp only [u,componentProjectiveMarks,h,outputFrame_input]
  have hOut {i : Fin (n+1)} (h : π i.succ = 0) : u i = 1 := by
    simp only [u,componentProjectiveMarks,h,outputFrame_output]
  rcases Fin.eq_zero_or_eq_succ (π B.first.succ) with h0 | ⟨i,hi⟩
  · let a := (componentLimit_blockLayout hm hφ).first 0
    have ha : π a.succ = (0 : Fin (m+1)).succ :=
      cluster_firstFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ) _
    have hA := hf ha
    have hPos : 0 < gapPolynomial (u B.first) (u a) := by
      rw [hOut h0,hA]
      exact gapPolynomial_pos (realBoundaryPoint_ne_one _).symm
    by_cases haB : a ∈ Icc B.first B.last
    · apply bodyVanishesNear_of_height haB
      have hFactor : bodyFiniteFactor (u B.first) (u a) = 0 := by
        simp only [bodyFiniteFactor,hOut h0,denominator,sub_self,normSq_zero,zero_mul]
      simpa only [hFactor,mul_zero] using hPos
    · apply bodyVanishesNear_of_exterior haB
      have hEq : radialPolynomial w (u B.first) (u a) = gapPolynomial (u B.first) (u a) := by
        rw [hOut h0,radialPolynomial_left_output]
      linarith only [hPos,hEq]
  rcases Fin.eq_zero_or_eq_succ (π B.last.succ) with h0 | ⟨j,hj⟩
  · apply bodyVanishesNear_of_height (show B.last ∈ Icc B.first B.last from ⟨B.first_le_last,le_rfl⟩)
    have hPos : 0 < gapPolynomial (u B.first) (u B.last) := by
      rw [hf hi,hOut h0]
      exact gapPolynomial_pos (realBoundaryPoint_ne_one _)
    have hFactor : bodyFiniteFactor (u B.first) (u B.last) = 0 := by
      simp only [bodyFiniteFactor,hOut h0,denominator,sub_self,normSq_zero,mul_zero]
    simpa only [hFactor,mul_zero] using hPos
  have hPos : 0 < radialPolynomial w (u B.first) (u B.last) := by
    rw [hf hi,hf hj]
    exact radialPolynomial_pos_of_finite _ _ _ (hw i)
  rcases componentLimit_unexpanded_splits hm hφ B hi hj hB with ⟨a,ha,hπ⟩ | ⟨a,ha,hπ⟩
  · apply bodyVanishesNear_of_exterior (ConsecutiveMarkBlock.neighbor_outside (Or.inl ha))
    rw [hf hi,hf hπ,gapPolynomial_self]
    exact mul_pos (by norm_num) (radialPolynomial_pos_of_finite _ _ _ (hw i))
  · by_cases h : 16 * radialPolynomial w (u B.first) (u B.last) < 9 * gapPolynomial (u B.first) (u B.last)
    · exact bodyVanishesNear_of_below h
    · have hA : u a = u B.last := (hf hπ).trans (hf hj).symm
      apply bodyVanishesNear_of_exterior (ConsecutiveMarkBlock.neighbor_outside (Or.inr ha))
      rw [hA]
      linarith only [le_of_not_gt h,hPos]

/-- An expanded singleton can contain several parent marks, but its perturbation body
disappears locally as they collapse to the one actual mark. -/
theorem componentLimit_expandedSingletonBodyWeight_eventually_eq_zero (hm : 1 ≤ m)
    (hφ : V4.ComponentLimit X Y ds d φ π) (i : Fin (m+1))
    (w : ℂ) (hw : w ≠ (finiteCoordinate d i : ℂ)) :
    let B := (componentLimit_blockLayout hm hφ).expandBlock (ConsecutiveMarkBlock.singleton i)
    ∀ᶠ q : (Fin (n+1) → ℂ) × ℂ in 𝓝 (componentProjectiveMarks d π,w),
      ∀ x : Fin (n+1) → ℝ, StrictMono x → (∀ j, q.1 j = realBoundaryPoint (x j)) →
        blockBodyWeight x B q.2 = 0 := by
  let C := ConsecutiveMarkBlock.singleton i
  let B := (componentLimit_blockLayout hm hφ).expandBlock C
  let u := componentProjectiveMarks d π
  change BodyVanishesNear B u w
  have hFirst : u B.first = realBoundaryPoint (finiteCoordinate d i) :=
    componentLimit_expandedBlock_first_mark hm hφ C
  have hLast : u B.last = realBoundaryPoint (finiteCoordinate d i) :=
    componentLimit_expandedBlock_last_mark hm hφ C
  apply bodyVanishesNear_of_above
  rw [hFirst,hLast,gapPolynomial_self,mul_zero]
  exact mul_pos (by norm_num) (radialPolynomial_pos_of_finite _ _ _ hw)

end JainFirst.NativeInterface.V2

