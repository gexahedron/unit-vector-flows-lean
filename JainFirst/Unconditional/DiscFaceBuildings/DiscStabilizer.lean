module

public import JainFirst.Unconditional.Extraction.ComponentStability
public import JainFirst.Unconditional.Extraction.StripGauge
public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import all JainFirst.NativeInterface.V2.Boundary

/-!
# Finite stabilizers of a disc component with one boundary node

Blueprint action `ordinary-low-dimensional-compactification--disc-face-buildings`.

The validity predicate `NativeInterface.V2.FullBuildingData.Valid` requires every component to have a
finite group of actual automorphisms (`NativeInterface.V2.ComponentAutomorphisms`). For the disc vertex
of a minimal-disc face building, with its single node flag `1`, this is proved here for every disc
that is NONCONSTANT on the closed disc; only continuity of the disc is used.

* `eq_refl_of_disc_stabilizer`: a sphere automorphism `r` with `r '' closedDisc = closedDisc`,
  `r 1 = 1` and `u ∘ r = u` on the closed disc, for `u` continuous and not constant on the closed disc,
  is the identity. Conjugated by the Cayley matrix (`cayleyGL`, sending `∞` to `1`), `r` becomes an
  affine map `w ↦ λ w + β` of the closed upper half-plane onto itself, so `λ > 0` and `β` is real
  (`real_of_preserves_halfPlane`). If it is not the identity, iterating it (or its inverse) sends
  every point of the closed upper half-plane to one fixed point (a real point, or `∞`, which is the
  point `1` of the disc), so `u` is constant (`const_of_affine_invariant`).
* `finite_disc_automorphisms_of_mark_one`: the corresponding finiteness clause of `Valid` for a disc
  component `.disc l δ` with a nonconstant `δ` and a node flag `1` among its marks.
-/

@[expose] public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscFaceBuildings

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! ### The Cayley transform of the closed upper half-plane -/

/-- The Cayley transform `w ↦ (w - i) / (w + i)`, from the closed upper half-plane onto the closed
unit disc minus `1`. -/
def cayleyMap (w : ℂ) : ℂ := (w - I) / (w + I)

/-- The Cayley transform of a point of the closed upper half-plane lies in the closed disc and is not
`1`. -/
theorem cayleyMap_mem {w : ℂ} (hw : 0 ≤ w.im) : cayleyMap w ∈ closedDisc ∧ cayleyMap w ≠ 1 :=
  bijOn_sub_I_div_add_I_im_nonneg.mapsTo hw

/-- Every point of the closed disc other than `1` is the Cayley transform of a point of the closed
upper half-plane. -/
theorem exists_cayleyMap_eq {z : ℂ} (hz : z ∈ closedDisc) (h1 : z ≠ 1) :
    ∃ w : ℂ, 0 ≤ w.im ∧ cayleyMap w = z :=
  bijOn_sub_I_div_add_I_im_nonneg.surjOn ⟨hz, h1⟩

/-- The Cayley matrix acts on the closed upper half-plane by `cayleyMap`. -/
theorem cayleyGL_smul_coe' {w : ℂ} (hw : 0 ≤ w.im) :
    cayleyGL • (w : OnePoint ℂ) = ((cayleyMap w : ℂ) : OnePoint ℂ) :=
  cayleyGL_smul_coe hw

/-- If the Cayley matrix sends a point of the plane into the closed disc, that point lies in the
closed upper half-plane. -/
theorem im_nonneg_of_cayleyGL_smul_mem {y : ℂ}
    (h : cayleyGL • (y : OnePoint ℂ) ∈ (fun w : ℂ ↦ (w : OnePoint ℂ)) '' closedDisc) :
    0 ≤ y.im := by
  by_cases hy : y + I = 0
  · exfalso
    have hden : cayleyGL 1 0 * y + cayleyGL 1 1 = 0 := by
      change 1 * y + I = 0
      rw [one_mul]
      exact hy
    rw [OnePoint.smul_some_eq_ite, ite_eq_left hden] at h
    obtain ⟨w, -, hw⟩ := h
    exact OnePoint.coe_ne_infty w hw
  · have hden : cayleyGL 1 0 * y + cayleyGL 1 1 ≠ 0 := by
      change 1 * y + I ≠ 0
      rw [one_mul]
      exact hy
    rw [gl_smul_coe hden] at h
    obtain ⟨w, hw, hwe⟩ := h
    have he : w = (y - I) / (y + I) := by
      have h' := OnePoint.coe_injective hwe
      rw [h']
      change (1 * y + -I) / (1 * y + I) = (y - I) / (y + I)
      rw [one_mul, ← sub_eq_add_neg]
    rw [← norm_sub_I_div_add_I_le_one_iff hy, ← he]
    exact mem_closedBall_zero_iff.1 hw

/-- The Cayley transform tends to `1` along any sequence of the closed upper half-plane tending to
infinity; composed with a disc continuous on the closed disc, the values tend to its value at `1`. -/
theorem tendsto_comp_cayleyMap_one {M : Type*} [TopologicalSpace M] (u : ℂ → M)
    (hu : ContinuousOn u closedDisc) {s : ℕ → ℂ} (hs : ∀ n, 0 ≤ (s n).im)
    (hcob : Tendsto s atTop (Bornology.cobounded ℂ)) :
    Tendsto (fun n ↦ u (cayleyMap (s n))) atTop (𝓝 (u 1)) := by
  have h1 : (1 : ℂ) ∈ closedDisc := by simp
  have hC : Tendsto (fun n ↦ cayleyMap (s n)) atTop (𝓝[closedDisc] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_sub_I_div_add_I_cobounded.comp hcob,
      Eventually.of_forall fun n ↦ (cayleyMap_mem (hs n)).1⟩
  exact (hu 1 h1).tendsto.comp hC

/-- Composed with a disc continuous on the closed disc, the Cayley transform is continuous at every
real point, along sequences of the closed upper half-plane. -/
theorem tendsto_comp_cayleyMap_real {M : Type*} [TopologicalSpace M] (u : ℂ → M)
    (hu : ContinuousOn u closedDisc) (p : ℝ) {s : ℕ → ℂ} (hs : ∀ n, 0 ≤ (s n).im)
    (hlim : Tendsto s atTop (𝓝 (p : ℂ))) :
    Tendsto (fun n ↦ u (cayleyMap (s n))) atTop (𝓝 (u (cayleyMap p))) := by
  have hp : cayleyMap p ∈ closedDisc := (cayleyMap_mem (by simp)).1
  have hC : Tendsto (fun n ↦ cayleyMap (s n)) atTop (𝓝[closedDisc] (cayleyMap p)) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuousAt_sub_I_div_add_I p).tendsto.comp hlim,
      Eventually.of_forall fun n ↦ (cayleyMap_mem (hs n)).1⟩
  exact (hu _ hp).tendsto.comp hC

/-! ### Affine self-maps of the closed upper half-plane -/

/-- A Möbius matrix fixing `∞` acts on the plane as an affine map `w ↦ λ w + β`, `λ ≠ 0`. -/
theorem exists_affine_of_smul_infty {h : GL (Fin 2) ℂ}
    (hinf : h • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty) :
    ∃ lam bet : ℂ, lam ≠ 0 ∧
      ∀ w : ℂ, h • (w : OnePoint ℂ) = ((lam * w + bet : ℂ) : OnePoint ℂ) := by
  have h10 : h 1 0 = 0 := OnePoint.smul_infty_eq_self_iff.1 hinf
  have hdet : h 0 0 * h 1 1 ≠ 0 := by
    have hd := h.det_ne_zero
    rwa [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hd
  have h11 : h 1 1 ≠ 0 := right_ne_zero_of_mul hdet
  refine ⟨h 0 0 / h 1 1, h 0 1 / h 1 1, div_ne_zero (left_ne_zero_of_mul hdet) h11, fun w ↦ ?_⟩
  have hden : h 1 0 * w + h 1 1 ≠ 0 := by rw [h10, zero_mul, zero_add]; exact h11
  rw [gl_smul_coe hden, h10, zero_mul, zero_add]
  congr 1
  field_simp

/-- An affine map `w ↦ λ w + β` of the closed upper half-plane into itself that reaches the real
point `0` from the closed upper half-plane has `λ > 0` real and `β` real. -/
theorem real_of_preserves_halfPlane {lam bet : ℂ} (hlam : lam ≠ 0)
    (hmaps : ∀ w : ℂ, 0 ≤ w.im → 0 ≤ (lam * w + bet).im)
    (hzero : ∃ w : ℂ, 0 ≤ w.im ∧ lam * w + bet = 0) :
    lam.im = 0 ∧ 0 < lam.re ∧ bet.im = 0 := by
  have him : lam.im = 0 := by
    by_contra hne
    have h := hmaps ((-(bet.im + 1) / lam.im : ℝ) : ℂ) (by simp)
    rw [add_im, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add, mul_div_cancel₀ _ hne] at h
    linarith
  have hb0 : 0 ≤ bet.im := by simpa using hmaps 0 le_rfl
  have hre0 : 0 ≤ lam.re := by
    by_contra hlt'
    have hlt : lam.re < 0 := not_le.1 hlt'
    set s : ℝ := (bet.im + 1) / -lam.re with hs
    have hpos : 0 ≤ s := div_nonneg (by linarith) (by linarith)
    have hsI_im : ((s : ℂ) * I).im = s := by
      rw [mul_im, ofReal_re, ofReal_im, I_re, I_im]
      ring
    have hsI_re : ((s : ℂ) * I).re = 0 := by
      rw [mul_re, ofReal_re, ofReal_im, I_re, I_im]
      ring
    have h := hmaps ((s : ℂ) * I) (by rw [hsI_im]; exact hpos)
    have hne : lam.re ≠ 0 := hlt.ne
    have hc : (lam * ((s : ℂ) * I)).im = -(bet.im + 1) := by
      rw [mul_im, hsI_im, hsI_re, him, zero_mul, add_zero, hs]
      field_simp
    rw [add_im, hc] at h
    linarith
  have hre : 0 < lam.re := by
    rcases hre0.lt_or_eq with h | h
    · exact h
    · exact absurd (Complex.ext h.symm him) hlam
  refine ⟨him, hre, le_antisymm ?_ hb0⟩
  obtain ⟨w, hw, hz⟩ := hzero
  have h := congrArg Complex.im hz
  rw [add_im, mul_im, him, zero_mul, add_zero, zero_im] at h
  nlinarith

/-! ### Invariance under a nontrivial real affine map -/

/-- Invariance is inherited by all iterates of a self-map of a set. -/
theorem iterate_invariant {M : Type*} {F : ℂ → M} {K : ℂ → ℂ} {A : Set ℂ}
    (hK : ∀ w ∈ A, K w ∈ A ∧ F (K w) = F w) (n : ℕ) :
    ∀ w ∈ A, K^[n] w ∈ A ∧ F (K^[n] w) = F w := by
  induction n with
  | zero => exact fun w hw ↦ ⟨hw, rfl⟩
  | succ n ih =>
    intro w hw
    rw [Function.iterate_succ_apply]
    obtain ⟨h1, h2⟩ := hK w hw
    obtain ⟨h3, h4⟩ := ih (K w) h1
    exact ⟨h3, h4.trans h2⟩

/-- Iterates of the translation `w ↦ w + b`. -/
theorem iterate_add (b w : ℂ) (n : ℕ) : (fun v : ℂ ↦ v + b)^[n] w = w + n * b := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    push_cast
    ring

/-- Iterates of the contraction `w ↦ p + κ (w - p)`. -/
theorem iterate_contraction (p κ w : ℂ) (n : ℕ) :
    (fun v : ℂ ↦ p + κ * (v - p))^[n] w = p + κ ^ n * (w - p) := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    ring

/-- A function invariant (through the Cayley transform) under a real affine map
`w ↦ l w + b`, `l > 0`, `(l, b) ≠ (1, 0)`, of the closed upper half-plane, continuous on the closed
disc, is constant on the closed disc. -/
theorem const_of_affine_invariant {M : Type*} [TopologicalSpace M] [T2Space M] (u : ℂ → M)
    (hu : ContinuousOn u closedDisc) {l b : ℝ} (hl : 0 < l) (hnt : ¬ (l = 1 ∧ b = 0))
    (hinv : ∀ w : ℂ, 0 ≤ w.im → u (cayleyMap ((l : ℂ) * w + b)) = u (cayleyMap w)) :
    ∀ z ∈ closedDisc, u z = u 1 := by
  set A : Set ℂ := {w | 0 ≤ w.im} with hA
  -- The closed upper half-plane is invariant under the map and its inverse.
  have hT : ∀ w ∈ A, (l : ℂ) * w + b ∈ A ∧
      u (cayleyMap ((l : ℂ) * w + b)) = u (cayleyMap w) := by
    intro w hw
    refine ⟨?_, hinv w hw⟩
    change 0 ≤ ((l : ℂ) * w + b).im
    rw [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, ofReal_im, add_zero]
    exact mul_nonneg hl.le hw
  have hTinv : ∀ w ∈ A, (w - b) / (l : ℂ) ∈ A ∧
      u (cayleyMap ((w - b) / (l : ℂ))) = u (cayleyMap w) := by
    intro w hw
    have hl0 : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl.ne'
    have hmem : (w - b) / (l : ℂ) ∈ A := by
      change 0 ≤ ((w - b) / (l : ℂ)).im
      rw [div_ofReal_im, sub_im, ofReal_im, sub_zero]
      exact div_nonneg hw hl.le
    refine ⟨hmem, ?_⟩
    have h := hinv _ hmem
    rw [mul_div_cancel₀ _ hl0, sub_add_cancel] at h
    exact h.symm
  -- First case: a nontrivial translation; every point escapes to `∞`.
  have hcase1 : l = 1 → ∀ w ∈ A, u (cayleyMap w) = u 1 := by
    intro hl1 w hw
    subst hl1
    have hb : b ≠ 0 := fun hb ↦ hnt ⟨rfl, hb⟩
    have hK : ∀ v ∈ A, (fun v : ℂ ↦ v + b) v ∈ A ∧
        (fun v ↦ u (cayleyMap v)) ((fun v : ℂ ↦ v + b) v) = (fun v ↦ u (cayleyMap v)) v := by
      intro v hv
      have h := hT v hv
      simpa only [ofReal_one, one_mul] using h
    have hit := iterate_invariant (F := fun v ↦ u (cayleyMap v)) (K := fun v : ℂ ↦ v + b) hK
    have hs : ∀ n : ℕ, 0 ≤ (w + n * b).im := fun n ↦ by
      have := (hit n w hw).1
      rwa [iterate_add] at this
    have hcob : Tendsto (fun n : ℕ ↦ w + n * (b : ℂ)) atTop (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) * |b| - ‖w‖) atTop atTop :=
        tendsto_atTop_add_const_right _ _
          (tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.2 hb))
      refine tendsto_atTop_mono (fun n ↦ ?_) hlin
      have h1 : ‖(n : ℂ) * (b : ℂ)‖ = (n : ℝ) * |b| := by
        rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
      have h2 := norm_sub_norm_le ((n : ℂ) * (b : ℂ)) (-w)
      rw [sub_neg_eq_add, norm_neg, h1, add_comm] at h2
      linarith
    have hlim := tendsto_comp_cayleyMap_one u hu hs hcob
    have hconst : (fun n : ℕ ↦ u (cayleyMap (w + n * b))) = fun _ ↦ u (cayleyMap w) := by
      funext n
      have := (hit n w hw).2
      simpa only [iterate_add] using this
    rw [hconst] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  -- Second case: a real fixed point `p`; every point is attracted to `p` by the map or its inverse.
  have hcase2 : l ≠ 1 → ∃ c : M, ∀ w ∈ A, u (cayleyMap w) = c := by
    intro hl1
    set p : ℝ := b / (1 - l) with hp
    have h1l : (1 - l : ℝ) ≠ 0 := sub_ne_zero.2 (Ne.symm hl1)
    have hpb : (p : ℂ) * (1 - (l : ℂ)) = b := by
      rw [hp]
      push_cast
      field_simp [show (1 - (l : ℂ)) ≠ 0 by exact_mod_cast h1l]
    obtain ⟨κ, hκ0, hκ1, hK⟩ : ∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧ ∀ v ∈ A,
        (fun v : ℂ ↦ (p : ℂ) + κ * (v - p)) v ∈ A ∧
          (fun v ↦ u (cayleyMap v)) ((fun v : ℂ ↦ (p : ℂ) + κ * (v - p)) v) =
            (fun v ↦ u (cayleyMap v)) v := by
      rcases lt_or_gt_of_ne hl1 with hlt | hgt
      · refine ⟨l, hl.le, hlt, fun v hv ↦ ?_⟩
        have he : (p : ℂ) + (l : ℂ) * (v - p) = (l : ℂ) * v + b := by
          rw [← hpb]
          ring
        simp only [he]
        exact hT v hv
      · refine ⟨l⁻¹, inv_nonneg.2 hl.le, inv_lt_one_of_one_lt₀ hgt, fun v hv ↦ ?_⟩
        have hl0 : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl.ne'
        have he : (p : ℂ) + ((l⁻¹ : ℝ) : ℂ) * (v - p) = (v - b) / (l : ℂ) := by
          rw [← hpb]
          push_cast
          field_simp
          ring
        simp only [he]
        exact hTinv v hv
    refine ⟨u (cayleyMap p), fun w hw ↦ ?_⟩
    have hit := iterate_invariant (F := fun v ↦ u (cayleyMap v))
      (K := fun v : ℂ ↦ (p : ℂ) + κ * (v - p)) hK
    have hs : ∀ n : ℕ, 0 ≤ ((p : ℂ) + (κ : ℂ) ^ n * (w - p)).im := fun n ↦ by
      have := (hit n w hw).1
      rwa [iterate_contraction] at this
    have hlim : Tendsto (fun n : ℕ ↦ (p : ℂ) + (κ : ℂ) ^ n * (w - p)) atTop (𝓝 (p : ℂ)) := by
      have hpow : Tendsto (fun n : ℕ ↦ (κ : ℂ) ^ n) atTop (𝓝 0) := by
        have h := tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hκ1
        have h' := (continuous_ofReal.tendsto 0).comp h
        simpa only [Function.comp_def, ofReal_pow, ofReal_zero] using h'
      have h := (hpow.mul_const (w - p)).const_add (p : ℂ)
      simpa only [zero_mul, add_zero] using h
    have hl' := tendsto_comp_cayleyMap_real u hu p hs hlim
    have hconst : (fun n : ℕ ↦ u (cayleyMap ((p : ℂ) + (κ : ℂ) ^ n * (w - p)))) =
        fun _ ↦ u (cayleyMap w) := by
      funext n
      have := (hit n w hw).2
      simpa only [iterate_contraction] using this
    rw [hconst] at hl'
    exact tendsto_nhds_unique tendsto_const_nhds hl'
  -- In both cases `u ∘ cayleyMap` is constant on the closed upper half-plane, with value `u 1`.
  have hall : ∀ w ∈ A, u (cayleyMap w) = u 1 := by
    by_cases hl1 : l = 1
    · exact hcase1 hl1
    · obtain ⟨c, hc⟩ := hcase2 hl1
      have hs : ∀ n : ℕ, 0 ≤ ((n : ℂ)).im := fun n ↦ by simp
      have hcob : Tendsto (fun n : ℕ ↦ (n : ℂ)) atTop (Bornology.cobounded ℂ) := by
        rw [← tendsto_norm_atTop_iff_cobounded]
        simpa only [Complex.norm_natCast] using tendsto_natCast_atTop_atTop
      have hlim := tendsto_comp_cayleyMap_one u hu hs hcob
      have hconst : (fun n : ℕ ↦ u (cayleyMap (n : ℂ))) = fun _ ↦ c :=
        funext fun n ↦ hc _ (hs n)
      rw [hconst] at hlim
      have hc1 : c = u 1 := tendsto_nhds_unique tendsto_const_nhds hlim
      exact fun w hw ↦ (hc w hw).trans hc1
  intro z hz
  by_cases h1 : z = 1
  · rw [h1]
  · obtain ⟨w, hw, rfl⟩ := exists_cayleyMap_eq hz h1
    exact hall w hw

/-! ### The stabilizer of a nonconstant disc with one boundary point -/

/-- **A sphere automorphism preserving the closed disc, fixing `1` and the values of a nonconstant
disc is the identity.** Only continuity of `u` on the closed disc is used. -/
theorem eq_refl_of_disc_stabilizer {M : Type*} [TopologicalSpace M] [T2Space M] (u : ℂ → M)
    (hu : ContinuousOn u closedDisc) (hnc : ∃ z ∈ closedDisc, u z ≠ u 1)
    (r : SphereAutomorphism)
    (hS : r '' ((fun w : ℂ ↦ (w : OnePoint ℂ)) '' closedDisc) =
      (fun w : ℂ ↦ (w : OnePoint ℂ)) '' closedDisc)
    (h1 : r ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ))
    (hmap : ∀ z ∈ closedDisc, ∀ z' : ℂ, r (z : OnePoint ℂ) = (z' : OnePoint ℂ) → u z = u z') :
    r = Diffeomorph.refl 𝓘(ℂ) (OnePoint ℂ) ∞ := by
  obtain ⟨g, hg⟩ := r.exists_coe_eq_smul (by simp)
  set h : GL (Fin 2) ℂ := cayleyGL⁻¹ * g * cayleyGL with hh
  have hrC : ∀ w : OnePoint ℂ, r (cayleyGL • w) = cayleyGL • (h • w) := by
    intro w
    rw [hg, hh, mul_smul, mul_smul, smul_inv_smul]
  have hinf : h • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := by
    have h' := hrC OnePoint.infty
    rw [cayleyGL_smul_infty, h1, ← cayleyGL_smul_infty] at h'
    exact (smul_left_cancel_iff cayleyGL).1 h'.symm
  obtain ⟨lam, bet, hlam, hlin⟩ := exists_affine_of_smul_infty hinf
  have hrw : ∀ w : ℂ, 0 ≤ w.im →
      r ((cayleyMap w : ℂ) : OnePoint ℂ) = cayleyGL • ((lam * w + bet : ℂ) : OnePoint ℂ) := by
    intro w hw
    rw [← cayleyGL_smul_coe' hw, hrC, hlin]
  have hmaps : ∀ w : ℂ, 0 ≤ w.im → 0 ≤ (lam * w + bet).im := by
    intro w hw
    apply im_nonneg_of_cayleyGL_smul_mem
    rw [← hrw w hw, ← hS]
    exact mem_image_of_mem r ⟨_, (cayleyMap_mem hw).1, rfl⟩
  have hzero : ∃ w : ℂ, 0 ≤ w.im ∧ lam * w + bet = 0 := by
    have h0 : (0 : ℂ).im = 0 := rfl
    have hm : ((cayleyMap 0 : ℂ) : OnePoint ℂ) ∈
        r '' ((fun w : ℂ ↦ (w : OnePoint ℂ)) '' closedDisc) := by
      rw [hS]
      exact ⟨_, (cayleyMap_mem h0.ge).1, rfl⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, hpz⟩ := hm
    have hz1 : z ≠ 1 := by
      rintro rfl
      rw [h1] at hpz
      exact (cayleyMap_mem h0.ge).2 (OnePoint.coe_injective hpz).symm
    obtain ⟨w, hw, rfl⟩ := exists_cayleyMap_eq hz hz1
    refine ⟨w, hw, ?_⟩
    have h' := hrw w hw
    rw [hpz, ← cayleyGL_smul_coe' h0.ge] at h'
    have h'' := (smul_left_cancel_iff cayleyGL).1 h'
    exact (OnePoint.coe_injective h'').symm
  obtain ⟨him, hre, hbim⟩ := real_of_preserves_halfPlane hlam hmaps hzero
  have hlamr : lam = ((lam.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using him)
  have hbetr : bet = ((bet.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using hbim)
  by_cases htriv : lam.re = 1 ∧ bet.re = 0
  · have hid : ∀ w : OnePoint ℂ, h • w = w := by
      intro w
      induction w using OnePoint.rec with
      | infty => exact hinf
      | coe w =>
        rw [hlin, hlamr, hbetr, htriv.1, htriv.2]
        simp
    refine Diffeomorph.ext fun w ↦ ?_
    have hw := hrC (cayleyGL⁻¹ • w)
    rw [hid, smul_inv_smul] at hw
    exact hw
  · exfalso
    have hinv : ∀ w : ℂ, 0 ≤ w.im →
        u (cayleyMap ((lam.re : ℂ) * w + bet.re)) = u (cayleyMap w) := by
      intro w hw
      have hT := hmaps w hw
      have h' := hmap (cayleyMap w) (cayleyMap_mem hw).1 (cayleyMap (lam * w + bet))
        (by rw [hrw w hw, cayleyGL_smul_coe' hT])
      rw [← hlamr, ← hbetr]
      exact h'.symm
    obtain ⟨z, hz, hne⟩ := hnc
    exact hne (const_of_affine_invariant u hu hre htriv hinv z hz)

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : NativeInterface.Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)

/-- **Finite stabilizer of a disc vertex with node flag `1`.** A disc component `.disc l δ` whose disc
is nonconstant on the closed disc, with `1` among its node marks, has a finite (trivial) group of
actual automorphisms. -/
theorem finite_disc_automorphisms_of_mark_one {l : O} (δ : HolomorphicDisc I (L l) (J l))
    (hδ : δ.val.Nonconstant) (marks : List (OnePoint ℂ))
    (h1 : ((1 : ℂ) : OnePoint ℂ) ∈ marks) :
    let c : BuildingComponent D J := .disc l δ
    Finite (ComponentAutomorphisms (c.source D J) (c.map D J) (c.side D J) (c.endPoint D J)
      marks (c.oneForm D J) (c.structure D J)) := by
  intro c
  have hnc : ∃ z ∈ closedDisc, δ.val z ≠ δ.val 1 := by
    obtain ⟨⟨z, hz⟩, ⟨w, hw⟩, hne⟩ := hδ
    by_cases hz1 : δ.val z = δ.val 1
    · exact ⟨w, hw, fun hw1 ↦ hne (hz1.trans hw1.symm)⟩
    · exact ⟨z, hz, hz1⟩
  apply Set.Finite.to_subtype
  refine (Set.finite_singleton (Diffeomorph.refl 𝓘(ℂ) (OnePoint ℂ) ∞)).subset ?_
  intro r hr
  obtain ⟨hsrc, hmap, -, -, hmarks, -⟩ := hr
  refine eq_refl_of_disc_stabilizer δ.val δ.val.smooth.continuousOn hnc r hsrc (hmarks _ h1) ?_
  intro z hz z' hz'
  have hm := hmap (show ((z : ℂ) : OnePoint ℂ) ∈ c.source D J from ⟨z, hz, rfl⟩)
  change δ.val z = (r (z : OnePoint ℂ)).elim (δ.val 0) δ.val at hm
  rw [hz'] at hm
  exact hm

end JainFirst.Unconditional.DiscFaceBuildings
