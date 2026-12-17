module

public import JainFirst.Pairwise.NativePlanarRigidity

/-! Holomorphic strips with orthogonal linear boundary conditions vanish.
Squaring reduces the two boundary lines to the real axis. The compact-image
barrier and the open mapping theorem supply the entire argument. -/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace JainFirst.Pairwise.NativePlanarBarrier

open Floer NativePlanarRigidity
set_option backward.isDefEq.respectTransparency false

private theorem upperHalfPlane_unbounded :
    ¬ Bornology.IsBounded {z : ℂ | 0 < z.im} := by
  intro h
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp h
  have hp : 0 < |R|+1 := by positivity
  have hb := hR (⟨0,|R|+1⟩ : ℂ) hp
  have hn := Complex.abs_im_le_norm (⟨0,|R|+1⟩ : ℂ)
  change |(|R|+1)| ≤ _ at hn
  rw [abs_of_pos hp] at hn
  have := le_abs_self R
  linarith

private theorem lowerHalfPlane_unbounded :
    ¬ Bornology.IsBounded {z : ℂ | z.im < 0} := by
  intro h
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp h
  have hp : 0 < |R|+1 := by positivity
  have hb := hR (⟨0,-(|R|+1)⟩ : ℂ) (neg_neg_of_pos hp)
  have hn := Complex.abs_im_le_norm (⟨0,-(|R|+1)⟩ : ℂ)
  change |- (|R|+1)| ≤ _ at hn
  rw [abs_neg,abs_of_pos hp] at hn
  have := le_abs_self R
  linarith

/-- A compactified holomorphic strip whose entire boundary is real is constant. -/
theorem compactified_constant_of_real_boundary
    (u : C(ChordInterval × ChordInterval, ℂ))
    (hstart : ∀ b, (u (chordStart,b)).im=0)
    (hfinish : ∀ b, (u (chordFinish,b)).im=0)
    (hbottom : ∀ a, (u (a,chordStart)).im=0)
    (htop : ∀ a, (u (a,chordFinish)).im=0)
    (ha : ∀ z, z.im ∈ Ioo (0 : ℝ) 1 → AnalyticAt ℂ (complexStripMap u) z) :
    ∃ c : ℂ, ∀ p, u p=c := by
  have hpos := unbounded_region_avoided u
    ((convex_Ioi (𝕜 := ℝ) 0).linear_preimage Complex.imLm).isPreconnected
    upperHalfPlane_unbounded
    (fun b ↦ by change ¬ 0 < (u _).im; rw [hstart]; exact lt_irrefl _)
    (fun b ↦ by change ¬ 0 < (u _).im; rw [hfinish]; exact lt_irrefl _)
    (fun a ↦ by change ¬ 0 < (u _).im; rw [hbottom]; exact lt_irrefl _)
    (fun a ↦ by change ¬ 0 < (u _).im; rw [htop]; exact lt_irrefl _)
    (fun z hz0 hz1 _ ↦ ha z ⟨hz0,hz1⟩)
  have hneg := unbounded_region_avoided u
    ((convex_Iio (𝕜 := ℝ) 0).linear_preimage Complex.imLm).isPreconnected
    lowerHalfPlane_unbounded
    (fun b ↦ by change ¬ (u _).im < 0; rw [hstart]; exact lt_irrefl _)
    (fun b ↦ by change ¬ (u _).im < 0; rw [hfinish]; exact lt_irrefl _)
    (fun a ↦ by change ¬ (u _).im < 0; rw [hbottom]; exact lt_irrefl _)
    (fun a ↦ by change ¬ (u _).im < 0; rw [htop]; exact lt_irrefl _)
    (fun z hz0 hz1 _ ↦ ha z ⟨hz0,hz1⟩)
  have hreal (p) : (u p).im=0 := le_antisymm (not_lt.mp (hpos p)) (not_lt.mp (hneg p))
  have ho : IsOpen (Complex.im ⁻¹' Ioo (0 : ℝ) 1) :=
    isOpen_Ioo.preimage Complex.continuous_im
  have hconn : IsConnected (Complex.im ⁻¹' Ioo (0 : ℝ) 1) := by
    refine ⟨⟨(⟨0,1/2⟩ : ℂ),?_⟩,
      ((convex_Ioo (𝕜 := ℝ) 0 1).linear_preimage Complex.imLm).isPreconnected⟩
    constructor <;> norm_num
  obtain ⟨c,hc⟩ := (show AnalyticOnNhd ℂ (complexStripMap u)
      (Complex.im ⁻¹' Ioo (0 : ℝ) 1) from ha).eq_const_of_im_eq_const
    (fun z _ ↦ hreal (stripParameter z.re,chordParameter z.im)) ho hconn
  refine ⟨c,compactified_eq_of_stripMap_eq u ?_⟩
  have he : EqOn (complexStripMap u) (fun _ ↦ c)
      (Complex.im ⁻¹' Ioo (0 : ℝ) 1) := hc
  have hcl := he.closure (continuous_complexStripMap u) continuous_const
  rw [Complex.closure_preimage_im,closure_Ioo zero_ne_one] at hcl
  exact fun z hz ↦ hcl hz

/-- A compactified holomorphic strip with zero ends, real lower boundary and
purely imaginary upper boundary is identically zero. Squaring removes both
boundary conditions at once. -/
theorem compactified_zero_of_orthogonal_boundary
    (u : C(ChordInterval × ChordInterval, ℂ))
    (hstart : ∀ b, u (chordStart,b)=0)
    (hfinish : ∀ b, u (chordFinish,b)=0)
    (hbottom : ∀ a, (u (a,chordStart)).im=0)
    (htop : ∀ a, (u (a,chordFinish)).re=0)
    (ha : ∀ z, z.im ∈ Ioo (0 : ℝ) 1 → AnalyticAt ℂ (complexStripMap u) z) :
    ∀ p, u p=0 := by
  let w : C(ChordInterval × ChordInterval, ℂ) :=
    ⟨fun p ↦ (u p)^2,u.continuous.pow 2⟩
  have hw (z : ℂ) : complexStripMap w z=(complexStripMap u z)^2 := rfl
  obtain ⟨c,hc⟩ := compactified_constant_of_real_boundary w
    (fun b ↦ by change ((u _)^2).im=0; rw [hstart]; simp)
    (fun b ↦ by change ((u _)^2).im=0; rw [hfinish]; simp)
    (fun a ↦ by change ((u _)^2).im=0; rw [pow_two,Complex.mul_im,hbottom]; simp)
    (fun a ↦ by change ((u _)^2).im=0; rw [pow_two,Complex.mul_im,htop]; simp)
    (fun z hz ↦ by
      change AnalyticAt ℂ (fun z ↦ (complexStripMap u z)^2) z
      exact (ha z hz).pow 2)
  have hc0 : c=0 := by
    have h := hc (chordStart,chordStart)
    change (u (chordStart,chordStart))^2=c at h
    rw [hstart,zero_pow (by decide : 2≠0)] at h
    exact h.symm
  intro p
  have hp := (hc p).trans hc0
  change (u p)^2=0 at hp
  exact eq_zero_of_pow_eq_zero hp

end JainFirst.Pairwise.NativePlanarBarrier
