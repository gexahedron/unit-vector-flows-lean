module

public import JainFirst.NativeInterface.V2.StableNormalization
public import JainFirst.NativeInterface.V2.TriangleGaugeFormula
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.NativeInterface.V2.TriangleGaugeFormula
import all JainFirst.NativeInterface.V2.TriangleGauge

/-!
# Smooth families of stable normalizing automorphisms

The explicit three-point formula makes the actual normalizing maps jointly
smooth in the marked angles and the source point, including the disc boundary.
-/

public noncomputable section

open Set TauCeti
open scoped ContDiff

namespace JainFirst.NativeInterface.V2

open Floer

/-- The actual automorphism between two smooth families of triangles depends
smoothly on both families and on every point of the closed source disc. -/
theorem triangleGauge_contDiffOn {m : ℕ}
    {d e : (Fin m → ℝ) → Floer.PolygonDomain 2} {U : Set (Fin m → ℝ)}
    (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U)
    (he : ContDiffOn ℝ ∞ (fun a ↦ (e a).angle) U) :
    ContDiffOn ℝ ∞
      (fun p : (Fin m → ℝ) × ℂ ↦ (triangleGauge (d p.1) (e p.1)).toFun p.2)
      (U ×ˢ closedDisc) := by
  let S : Set ((Fin m → ℝ) × ℂ) := U ×ˢ closedDisc
  let q : (Fin m → ℝ) × ℂ → (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℂ :=
    fun p ↦ ((d p.1).angle, (e p.1).angle, p.2)
  have hd' : ContDiffOn ℝ ∞ (fun p : (Fin m → ℝ) × ℂ ↦ (d p.1).angle) S :=
    hd.comp contDiffOn_fst (fun _ hp ↦ hp.1)
  have he' : ContDiffOn ℝ ∞ (fun p : (Fin m → ℝ) × ℂ ↦ (e p.1).angle) S :=
    he.comp contDiffOn_fst (fun _ hp ↦ hp.1)
  have hq : ContDiffOn ℝ ∞ q S := hd'.prodMk (he'.prodMk contDiffOn_snd)
  have hf : ContDiffOn ℝ ∞ (fun p ↦ triangleGaugeFormula (q p)) S := by
    intro p hp
    exact (contDiffAt_triangleGaugeFormula (d p.1) (e p.1) hp.2).comp_contDiffWithinAt
      p (hq p hp)
  refine hf.congr ?_
  intro p hp
  exact (triangleGaugeFormula_eq (d p.1) (e p.1) hp.2).symm

/-- Stable normalization is jointly smooth for every smooth family of marked
angle lists, with no openness requirement on the parameter set. -/
theorem stableNormalizer_contDiffOn {m n : ℕ} (hn : 2 ≤ n)
    {d : (Fin m → ℝ) → Domain n} {U : Set (Fin m → ℝ)}
    (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U) :
    ContDiffOn ℝ ∞
      (fun p : (Fin m → ℝ) × ℂ ↦ (stableNormalizer hn (d p.1)).toFun p.2)
      (U ×ˢ closedDisc) := by
  have hframe : ContDiffOn ℝ ∞ (fun a ↦ (frameTriangle hn (d a)).angle) U := by
    apply contDiffOn_pi.mpr
    intro i
    exact (contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ ℝ) (frameIndex hn i)).comp_contDiffOn hd
  simpa only [stableNormalizer, triangleNormalizer] using
    triangleGauge_contDiffOn hframe (contDiffOn_const (c := normalizedTriangle.angle))

/-- The real inverse of the punctured-boundary Cayley coordinate is smooth. -/
theorem contDiff_boundaryCayleyAngle : ContDiff ℝ ∞ boundaryCayleyAngle := by
  unfold boundaryCayleyAngle
  exact contDiff_const.mul (Real.contDiff_arctan.add contDiff_const)

/-- Normalizing a smooth family preserves smoothness of all its angle coordinates. -/
theorem stableNormalizedDomain_contDiffOn {m n : ℕ} (hn : 2 ≤ n)
    {d : (Fin m → ℝ) → Domain n} {U : Set (Fin m → ℝ)}
    (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U) :
    ContDiffOn ℝ ∞ (fun a ↦ (stableNormalizedDomain hn (d a)).val.angle) U := by
  have hsource (i : Fin (n + 1)) (hi : i ≠ 0) :
      ContDiffOn ℝ ∞ (fun a ↦ sourceCoordinate (d a) i) U := by
    have hangle : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle i - (d a).angle 0) U :=
      ((contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ ℝ) i).comp_contDiffOn hd).sub
        ((contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ ℝ) 0).comp_contDiffOn hd)
    intro a ha
    exact (contDiffAt_boundaryCoordinate (angleDifference_mem (d a) i hi)).comp_contDiffWithinAt
      a (hangle a ha)
  have hfirst : firstInput hn ≠ 0 := by simp [firstInput, Fin.ext_iff]
  have hlast : Fin.last n ≠ 0 := by simp only [ne_eq, Fin.ext_iff, Fin.val_last, Fin.val_zero]; omega
  have hscale : ContDiffOn ℝ ∞
      (fun a ↦ triangleGaugeScale (frameTriangle hn (d a)) normalizedTriangle) U := by
    exact contDiffOn_const.div ((hsource (Fin.last n) hlast).sub (hsource (firstInput hn) hfirst))
      (fun a _ ↦ (sub_pos.mpr (triangleCayleyCoordinate_lt (frameTriangle hn (d a)))).ne')
  have hshift : ContDiffOn ℝ ∞
      (fun a ↦ triangleGaugeShift (frameTriangle hn (d a)) normalizedTriangle) U :=
    contDiffOn_const.sub (hscale.mul (hsource (firstInput hn) hfirst))
  apply contDiffOn_pi.mpr
  intro i
  by_cases hi : i = 0
  · subst i
    change ContDiffOn ℝ ∞ (fun _ : Fin m → ℝ ↦ (0 : ℝ)) U
    exact contDiffOn_const
  · change ContDiffOn ℝ ∞ (fun a ↦ normalizedAngle hn (d a) i) U
    simp only [normalizedAngle, ite_eq_right hi]
    exact contDiff_boundaryCayleyAngle.comp_contDiffOn
      ((hscale.mul (hsource i hi)).add hshift)

end JainFirst.NativeInterface.V2
