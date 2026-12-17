module

public import JainFirst.NativeInterface.V2.NormalizedRepresentativePatch
public import JainFirst.NativeInterface.V2.StableNormalizationSmooth
import all JainFirst.NativeInterface.V2.NormalizedRepresentativePatch
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Smooth geometry of the zero-edge representative patch

The moving nonoutput angle is computed by the real inverse Cayley coordinate
of the fixed gauge image relative to its output. The output angle is fixed.
-/

public noncomputable section

open Complex Function Metric Set TauCeti
open scoped ContDiff

namespace JainFirst.NativeInterface.V2

open Floer

private theorem anchoredAngle_sub_mem (g : DiscAutomorphism) (a : ℝ) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
    anchoredAngle g a θ - a ∈ Ioo 0 (2 * Real.pi) := by
  have hlow := (anchoredAngle_strictMono g a) hθ.1
  rw [anchoredAngle_zero] at hlow
  exact ⟨sub_pos.mpr hlow, sub_lt_iff_lt_add.mpr
    (by simpa only [add_comm (2 * Real.pi) a] using
      (anchoredAngle_mem g a ⟨hθ.1.le, hθ.2⟩).2)⟩

private def boundaryRatio (g : DiscAutomorphism) (a θ : ℝ) : ℂ :=
  g.toFun (Circle.exp θ) / (Circle.exp a : ℂ)

private theorem boundaryRatio_eq_cayley (g : DiscAutomorphism) {a θ : ℝ}
    (h₀ : g.toFun (Circle.exp 0) = (Circle.exp a : ℂ)) (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
    boundaryRatio g a θ = cayley (boundaryCayleyCoordinate (anchoredAngle g a θ - a) : ℂ) := by
  rw [boundaryRatio, anchoredAngle_phase g h₀ θ]
  change phase (anchoredAngle g a θ) / phase a = _
  rw [← phase_sub]
  exact phase_eq_cayley (anchoredAngle_sub_mem g a hθ)

private theorem boundaryRatio_ne_one (g : DiscAutomorphism) {a θ : ℝ}
    (h₀ : g.toFun (Circle.exp 0) = (Circle.exp a : ℂ)) (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
    boundaryRatio g a θ ≠ 1 := by
  rw [boundaryRatio_eq_cayley g h₀ hθ]
  let x := boundaryCayleyCoordinate (anchoredAngle g a θ - a)
  have hx : 0 ≤ (x : ℂ).im := by simp
  have h := bijOn_sub_I_div_add_I_im_nonneg.mapsTo hx
  exact fun he ↦ h.2 (mem_singleton_iff.mpr he)

private def realBoundaryCoordinate (g : DiscAutomorphism) (a θ : ℝ) : ℝ :=
  (I * (1 + boundaryRatio g a θ) / (1 - boundaryRatio g a θ)).re

private theorem realBoundaryCoordinate_eq (g : DiscAutomorphism) {a θ : ℝ}
    (h₀ : g.toFun (Circle.exp 0) = (Circle.exp a : ℂ)) (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
    realBoundaryCoordinate g a θ = boundaryCayleyCoordinate (anchoredAngle g a θ - a) := by
  rw [realBoundaryCoordinate, boundaryRatio_eq_cayley g h₀ hθ]
  let x := boundaryCayleyCoordinate (anchoredAngle g a θ - a)
  have hx : 0 ≤ (x : ℂ).im := by simp
  change (I * (1 + cayley (x : ℂ)) / (1 - cayley (x : ℂ))).re = x
  rw [show I * (1 + cayley (x : ℂ)) / (1 - cayley (x : ℂ)) = (x : ℂ) from
    I_mul_one_add_sub_I_div_add_I_div_one_sub (add_I_ne_zero_of_im_nonneg hx), Complex.ofReal_re]

/-- The actual anchored boundary lift is smooth on the open complement of its output cut. -/
private theorem contDiffOn_anchoredAngle (g : DiscAutomorphism) {a : ℝ}
    (h₀ : g.toFun (Circle.exp 0) = (Circle.exp a : ℂ)) :
    ContDiffOn ℝ ∞ (anchoredAngle g a) (Ioo 0 (2 * Real.pi)) := by
  let S := Ioo (0 : ℝ) (2 * Real.pi)
  have hphase : ContDiff ℝ ∞ (fun θ : ℝ ↦ (Circle.exp θ : ℂ)) :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have hr : ContDiffOn ℝ ∞ (boundaryRatio g a) S :=
    (g.contDiffOn_closedDisc.comp hphase.contDiffOn
      (fun θ _ ↦ sphere_subset_closedBall (Circle.exp θ).property)).div_const (Circle.exp a : ℂ)
  have hquot : ContDiffOn ℝ ∞
      (fun θ ↦ I * (1 + boundaryRatio g a θ) / (1 - boundaryRatio g a θ)) S := by
    intro θ hθ
    have hw := hr θ hθ
    have hnum := (contDiffWithinAt_const (c := I)).mul
      ((contDiffWithinAt_const (c := (1 : ℂ))).add hw)
    have hden := (contDiffWithinAt_const (c := (1 : ℂ))).sub hw
    simpa only [div_eq_mul_inv, Pi.inv_apply] using!
      hnum.mul (hden.inv (sub_ne_zero.mpr (boundaryRatio_ne_one g h₀ hθ).symm))
  have hreal : ContDiffOn ℝ ∞ (realBoundaryCoordinate g a) S :=
    Complex.reCLM.contDiff.comp_contDiffOn hquot
  refine ((contDiffOn_const (c := a)).add
    (contDiff_boundaryCayleyAngle.comp_contDiffOn hreal)).congr ?_
  intro θ hθ
  change anchoredAngle g a θ = a + boundaryCayleyAngle (realBoundaryCoordinate g a θ)
  rw [realBoundaryCoordinate_eq g h₀ hθ, boundaryCayleyAngle_coordinate (anchoredAngle_sub_mem g a hθ)]
  ring

/-- The entire moving angle list of the representative is smooth on all sewing parameters. -/
theorem normalizedRepresentativeSewingPatch_componentAngle_contDiff {O : Type} {k : ℕ}
    (X Y : Fin (k + 3) → O) (d : Domain (k + 2)) (thin : Set (SewingParameters 0 k × ℂ)) :
    ContDiff ℝ ∞ (fun p ↦ ((normalizedRepresentativeSewingPatch X Y d thin).componentDomain p).angle) := by
  let q (p : SewingParameters 0 k) := normalizedInteriorChart k p
  let e := stableNormalizedDomain (stableArity k) d
  let g := (stableNormalizer (stableArity k) d).symm
  let hg := stableNormalizer_inv_puncture (stableArity k) d
  have h₀ := reference_output d e g hg
  have hq : ContDiff ℝ ∞ (fun p : SewingParameters 0 k ↦ (q p).val.angle) := by
    simpa only [q, normalizedInteriorChart_apply, Function.comp_def] using!
      (contDiff_normalizedDomain_angle k).comp contDiff_snd
  apply contDiff_pi.mpr
  intro i
  change ContDiff ℝ ∞ (fun p : SewingParameters 0 k ↦ anchoredAngle g (d.angle 0) ((q p).val.angle i))
  by_cases hi : i = 0
  · subst i
    have heq : (fun p : SewingParameters 0 k ↦ anchoredAngle g (d.angle 0) ((q p).val.angle 0)) =
        fun _ ↦ d.angle 0 := by
      funext p
      rw [(q p).property.1, anchoredAngle_zero]
    rw [heq]
    exact contDiff_const
  · have hs : ContDiff ℝ ∞ (fun p : SewingParameters 0 k ↦ (q p).val.angle i) :=
      (contDiff_apply ℝ (fun _ : Fin (k + 3) ↦ ℝ) i).comp hq
    refine (contDiffOn_anchoredAngle g h₀).comp_contDiff hs fun p ↦ ?_
    have hpos := (q p).val.ordered (Fin.pos_iff_ne_zero.mpr hi)
    rw [(q p).property.1] at hpos
    exact ⟨hpos, (q p).val.angle_lt i⟩

/-- The fixed representative embedding is jointly smooth up to every actual boundary side. -/
theorem normalizedRepresentativeSewingPatch_embed_contDiffOn {O : Type} {k : ℕ}
    (X Y : Fin (k + 3) → O) (d : Domain (k + 2)) (thin : Set (SewingParameters 0 k × ℂ)) :
    let C := normalizedRepresentativeSewingPatch X Y d thin
    ContDiffOn ℝ ∞ (fun w : SewingParameters 0 k × ℂ ↦ C.embed w.1 w.2) C.region := by
  let f := stableNormalizer (stableArity k) d
  let C := normalizedRepresentativeSewingPatch X Y d thin
  exact f.contDiffOn_closedDisc.comp contDiffOn_snd
    (fun w hw ↦ (show w.2 ∈ (C.componentDomain w.1).surface from hw).1)

/-- The zero-edge patch realizes its chosen representative at the reference parameter. -/
theorem normalizedRepresentativeSewingPatch_has_center {O : Type} {k : ℕ}
    (X Y : Fin (k + 3) → O) (d : Domain (k + 2)) (thin : Set (SewingParameters 0 k × ℂ)) :
    ∃ p, SewingNodal p ∧ (normalizedRepresentativeSewingPatch X Y d thin).componentDomain p = d := by
  let e := stableNormalizedDomain (stableArity k) d
  let c := normalizedInteriorChart k
  let p := c.symm e
  have hp : c p = e := c.right_inv (by simp [c, normalizedInteriorChart_target])
  refine ⟨p, fun i ↦ Fin.elim0 i, ?_⟩
  change representativeDomain d (c p) = d
  rw [hp]
  exact representativeDomain_self d

/-- The patch-local geometric clauses of `PlumbingRealization`. The supplied
thin set is assumed to lie in the actual moving component region. -/
theorem normalizedRepresentativeSewingPatch_geometry {O : Type} {k : ℕ}
    (X Y : Fin (k + 3) → O) (d : Domain (k + 2)) (thin : Set (SewingParameters 0 k × ℂ))
    (hthin : thin ⊆ (normalizedRepresentativeSewingPatch X Y d thin).region) :
    let C := normalizedRepresentativeSewingPatch X Y d thin
    (∀ p, SewingPositive p → ContDiffOn ℝ ∞ (C.embed p) {z | (p, z) ∈ C.region} ∧
      InjOn (C.embed p) {z | (p, z) ∈ C.region} ∧
      {z | (p, z) ∈ C.region} ⊆ (C.componentDomain p).surface ∧
      MapsTo (C.embed p) {z | (p, z) ∈ C.region} (C.parentDomain p).surface) ∧
    C.thin ⊆ C.region ∧
    (∀ p, SewingNodal p → ∀ z ∈ (C.componentDomain p).surface, (p, z) ∈ C.region) ∧
    IsOpen {w : {w : SewingParameters 0 k × ℂ | w.2 ∈ (C.componentDomain w.1).surface} |
      w.val ∈ C.region} ∧
    ContDiffOn ℝ ∞ (fun w : SewingParameters 0 k × ℂ ↦ C.embed w.1 w.2) C.region ∧
    (∀ i, ContDiff ℝ ∞ (fun p ↦ (C.componentDomain p).angle i)) ∧
    ∀ p, SewingPositive p → ∃ φ : Floer.DiscAutomorphism,
      EqOn (C.embed p) φ.toFun {z | (p, z) ∈ C.region} := by
  let f := stableNormalizer (stableArity k) d
  let C := normalizedRepresentativeSewingPatch X Y d thin
  refine ⟨?_, hthin, fun _ _ _ hz ↦ hz, ?_,
    normalizedRepresentativeSewingPatch_embed_contDiffOn X Y d thin,
    contDiff_pi.mp (normalizedRepresentativeSewingPatch_componentAngle_contDiff X Y d thin),
    fun _ _ ↦ ⟨f, fun _ _ ↦ rfl⟩⟩
  · intro p _
    change ContDiffOn ℝ ∞ f.toFun (C.componentDomain p).surface ∧
      InjOn f.toFun (C.componentDomain p).surface ∧
      (C.componentDomain p).surface ⊆ (C.componentDomain p).surface ∧
      MapsTo f.toFun (C.componentDomain p).surface (C.parentDomain p).surface
    exact ⟨f.contDiffOn_closedDisc.mono (fun _ hz ↦ hz.1),
      f.inverse.1.injOn.mono (fun _ hz ↦ hz.1), Subset.rfl,
      (C.componentDomain p).mapsTo_surface_of_punctures f
        (normalizedRepresentativeSewingPatch_embed_puncture X Y d thin p)⟩
  · have hset : {w : {w : SewingParameters 0 k × ℂ |
        w.2 ∈ (C.componentDomain w.1).surface} | w.val ∈ C.region} = univ := by
      ext w
      exact iff_true_intro w.property
    rw [hset]
    exact isOpen_univ

end JainFirst.NativeInterface.V2
