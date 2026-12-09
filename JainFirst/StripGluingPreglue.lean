module

public import JainFirst.StripEndsc
public import TauCeti.Geometry.Symplectic.Floer.Pregluing
import all TauCeti.Geometry.Symplectic.Floer.Pregluing

/-!
# Boundary-preserving pregluing of strips

We reuse Tau Ceti's affine pregluing and prove preservation of fixed linear boundary planes.
Common-coordinate exponential C¹ end bounds give exponential C¹ control on its neck and the
existing Floer defect estimate. A cut-and-paste definition also gives a manifold-valued map,
equal to the original translated strips off the neck, with a precise boundary criterion.

`exists_stripEndC1_le_exp_atTop` and `exists_stripEndC1_le_exp_atBot` supply decay in simultaneous
Darboux charts. Transporting both ends to one chart, extending their boundary derivatives to
full derivatives, and proving smoothness and Sobolev estimates for the manifold construction
are not asserted here. The coordinate hypotheses below make those remaining inputs explicit.
-/

public noncomputable section

open Filter Function Metric Set TauCeti
open TauCeti.Floer
open scoped Topology

namespace JainFirst.StripGluing

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Affine pregluing preserves a fixed linear boundary plane containing the common end. -/
theorem preglue_mem_boundary_plane (P : Submodule ℝ V) {x : ℝ → V}
    {u v : ℝ × ℝ → V} {t : ℝ} (hx : x t ∈ P)
    (hu : ∀ s, u (s, t) ∈ P) (hv : ∀ s, v (s, t) ∈ P) (R s : ℝ) :
    preglue x u v R (s, t) ∈ P := by
  simp only [preglue, Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero]
  apply P.add_mem
  · exact P.add_mem hx (P.smul_mem _ (P.sub_mem (hu (s + R)) hx))
  · exact P.smul_mem _ (P.sub_mem (hv (s - R)) hx)

/-- Common-coordinate exponential C¹ decay controls the whole C¹ size of the preglued neck.
The input uses full derivatives of coordinate extensions of the two strips. -/
theorem exists_eventually_preglue_neck_C1_le_exp {u v : ℝ × ℝ → V} {a : V} {C δ : ℝ}
    (hC : 0 < C) (hδ : 0 < δ)
    (hu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ u (s, t) ∧
        ‖u (s, t) - a‖ + ‖fderiv ℝ u (s, t)‖ ≤ C * Real.exp (-(δ * s)))
    (hv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ v (s, t) ∧
        ‖v (s, t) - a‖ + ‖fderiv ℝ v (s, t)‖ ≤ C * Real.exp (δ * s)) :
    ∃ A > 0, ∀ᶠ R in atTop, ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ‖preglue (fun _ ↦ a) u v R z - a‖ +
        ‖fderiv ℝ (preglue (fun _ ↦ a) u v R) z‖ ≤ A * Real.exp (-(δ * R)) := by
  obtain ⟨su, hsu⟩ := eventually_atTop.1 hu
  obtain ⟨sv, hsv⟩ := eventually_atBot.1 hv
  obtain ⟨B, hB⟩ := exists_abs_deriv_pregluingCutoff_le
  let B' := max B 0
  have hB' : 0 ≤ B' := le_max_right _ _
  refine ⟨2 * (B' + 2) * C * Real.exp δ, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max (su + 1) (1 - sv))] with R hR
  intro z hz
  have hzu : z + (R, 0) = (z.1 + R, z.2) := by ext <;> simp
  have hzv : z - (R, 0) = (z.1 - R, z.2) := by ext <;> simp
  have hu' := hsu (z.1 + R) (by
    have := le_trans (le_max_left (su + 1) (1 - sv)) hR
    linarith [hz.1.1]) z.2 hz.2
  have hv' := hsv (z.1 - R) (by
    have := le_trans (le_max_right (su + 1) (1 - sv)) hR
    linarith [hz.1.2]) z.2 hz.2
  let e := C * Real.exp δ * Real.exp (-(δ * R))
  have heu : C * Real.exp (-(δ * (z.1 + R))) ≤ e := by
    dsimp [e]
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.exp_le_exp.2
    nlinarith [hz.1.1]
  have hev : C * Real.exp (δ * (z.1 - R)) ≤ e := by
    dsimp [e]
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.exp_le_exp.2
    nlinarith [hz.1.2]
  have huval : ‖u (z + (R, 0)) - a‖ ≤ e := by
    simpa only [hzu] using
      (le_add_of_nonneg_right (norm_nonneg _)).trans (hu'.2.trans heu)
  have hud : ‖fderiv ℝ u (z + (R, 0))‖ ≤ e := by
    simpa only [hzu] using
      (le_add_of_nonneg_left (norm_nonneg _)).trans (hu'.2.trans heu)
  have hvval : ‖v (z - (R, 0)) - a‖ ≤ e := by
    simpa only [hzv] using
      (le_add_of_nonneg_right (norm_nonneg _)).trans (hv'.2.trans hev)
  have hvd : ‖fderiv ℝ v (z - (R, 0))‖ ≤ e := by
    simpa only [hzv] using
      (le_add_of_nonneg_left (norm_nonneg _)).trans (hv'.2.trans hev)
  have hval : ‖preglue (fun _ ↦ a) u v R z - a‖ ≤ 2 * e :=
    norm_preglue_sub_le.trans (by linarith)
  have hd := norm_fderiv_preglue_sub_le (hasDerivAt_const z.2 a)
    (show DifferentiableAt ℝ u (z + (R, 0)) by simpa only [hzu] using hu'.1)
    (show DifferentiableAt ℝ v (z - (R, 0)) by simpa only [hzv] using hv'.1)
  have hd' : ‖fderiv ℝ (preglue (fun _ ↦ a) u v R) z‖ ≤ 2 * (B' + 1) * e := by
    simp only [ContinuousLinearMap.smulRight_zero, sub_zero] at hd
    refine hd.trans ?_
    have hb₁ : |deriv pregluingCutoff z.1| ≤ B' := (hB _).trans (le_max_left _ _)
    have hb₂ : |deriv pregluingCutoff (-z.1)| ≤ B' := (hB _).trans (le_max_left _ _)
    have h₁ := mul_le_mul hb₁ huval (norm_nonneg _) hB'
    have h₂ := mul_le_mul hb₂ hvval (norm_nonneg _) hB'
    nlinarith
  calc
    _ ≤ 2 * e + 2 * (B' + 1) * e := add_le_add hval hd'
    _ = _ := by dsimp [e]; ring

/-- The existing exponential Floer defect estimate applies to strips with fixed linear
Lagrangian boundaries: its proof needs no periodicity. This specializes it to a constant
common end and zero Hamiltonian, using the explicit common-coordinate C¹ premises. -/
theorem exists_eventually_preglue_defect_le_exp [FiniteDimensional ℝ V]
    (ω : SymplecticForm V) {J : ℝ → V → V →L[ℝ] V} {u v : ℝ × ℝ → V} {a : V} {C δ : ℝ}
    (hJ : Continuous (uncurry J)) (hδ : 0 < δ)
    (hu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ u (s, t) ∧
        ‖u (s, t) - a‖ + ‖fderiv ℝ u (s, t)‖ ≤ C * Real.exp (-(δ * s)))
    (hv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ v (s, t) ∧
        ‖v (s, t) - a‖ + ‖fderiv ℝ v (s, t)‖ ≤ C * Real.exp (δ * s))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun _ _ ↦ 0) v z = 0) :
    ∃ A, ∀ᶠ R in atTop, ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ‖ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (preglue (fun _ ↦ a) u v R) z‖ ≤ A * Real.exp (-(δ * R)) := by
  apply ω.exists_eventually_norm_floerOperator_preglue_le_of_floerOperator_eq_zero
    (H := fun _ _ ↦ 0) (x := fun _ ↦ a) (C := C) contDiff_const hJ
      (fun t ↦ by simpa using hasDerivAt_const t a) hδ
  · exact hu.mono fun _ h t ht ↦ (h t ht).1
  · exact hu.mono fun _ h t ht ↦
      (le_add_of_nonneg_right (norm_nonneg _)).trans (h t ht).2
  · simpa using hu.mono fun _ h t ht ↦
      (le_add_of_nonneg_left (norm_nonneg _)).trans (h t ht).2
  · exact hv.mono fun _ h t ht ↦ (h t ht).1
  · exact hv.mono fun _ h t ht ↦
      (le_add_of_nonneg_right (norm_nonneg _)).trans (h t ht).2
  · simpa using hv.mono fun _ h t ht ↦
      (le_add_of_nonneg_left (norm_nonneg _)).trans (h t ht).2
  · exact huF
  · exact hvF

section Manifold

variable {M : Type*} [TopologicalSpace M]

/-- Cut-and-paste pregluing in a common chart at a transverse intersection, centered at zero.
Only the neck uses the inverse chart; the two complementary pieces are the original maps. -/
@[expose] def chartPreglue (ψ : OpenPartialHomeomorph M V) (u v : ℝ × ℝ → M)
    (R : ℝ) (z : ℝ × ℝ) : M :=
  if z.1 ≤ -1 then u (z + (R, 0)) else
    if 1 ≤ z.1 then v (z - (R, 0)) else
      ψ.symm (preglue (fun _ ↦ 0) (ψ ∘ u) (ψ ∘ v) R z)

/-- The manifold construction equals the left translated component before the neck. -/
theorem chartPreglue_left (ψ : OpenPartialHomeomorph M V) (u v : ℝ × ℝ → M)
    {R : ℝ} {z : ℝ × ℝ} (hz : z.1 ≤ -1) :
    chartPreglue ψ u v R z = u (z + (R, 0)) := by simp [chartPreglue, hz]

/-- The manifold construction equals the right translated component after the neck. -/
theorem chartPreglue_right (ψ : OpenPartialHomeomorph M V) (u v : ℝ × ℝ → M)
    {R : ℝ} {z : ℝ × ℝ} (hz : 1 ≤ z.1) :
    chartPreglue ψ u v R z = v (z - (R, 0)) := by
  have hn : ¬z.1 ≤ -1 := by linarith
  simp [chartPreglue, hz, hn]

/-- A flattened boundary is preserved by manifold pregluing. The target and plane conditions
are needed only on the neck and are explicit. Apply this separately at `t = 0` and `t = 1`. -/
theorem chartPreglue_boundary (ψ : OpenPartialHomeomorph M V) (u v : ℝ × ℝ → M)
    (P : Submodule ℝ V) (L : Set M) (R t : ℝ)
    (hu : ∀ s, u (s, t) ∈ L) (hv : ∀ s, v (s, t) ∈ L)
    (hflat : ∀ y ∈ ψ.target, y ∈ P → ψ.symm y ∈ L)
    (htarget : ∀ s ∈ Icc (-1 : ℝ) 1,
      preglue (fun _ ↦ 0) (ψ ∘ u) (ψ ∘ v) R (s, t) ∈ ψ.target)
    (hpu : ∀ s ∈ Icc (-1 : ℝ) 1, ψ (u (s + R, t)) ∈ P)
    (hpv : ∀ s ∈ Icc (-1 : ℝ) 1, ψ (v (s - R, t)) ∈ P) (s : ℝ) :
    chartPreglue ψ u v R (s, t) ∈ L := by
  by_cases hl : s ≤ -1
  · simpa only [chartPreglue, ite_eq_left hl, Prod.fst, Prod.mk_add_mk, add_zero]
      using hu (s + R)
  by_cases hr : 1 ≤ s
  · simpa only [chartPreglue, ite_eq_right hl, ite_eq_left hr, Prod.fst,
      Prod.mk_sub_mk, sub_zero]
      using hv (s - R)
  have hs : s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  simp only [chartPreglue, ite_eq_right hl, ite_eq_right hr]
  apply hflat _ (htarget s hs)
  simp only [preglue, comp_apply, Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero,
    zero_add]
  exact P.add_mem (P.smul_mem _ (hpu s hs)) (P.smul_mem _ (hpv s hs))

end Manifold

end JainFirst.StripGluing
