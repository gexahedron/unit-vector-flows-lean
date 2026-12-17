module

public import JainFirst.Floer.PolygonDataTransport
public import JainFirst.NativeInterface.V2.OneNodeNeckGeometry
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.Floer.PolygonDataTransport
import all JainFirst.Floer.UnaryStripPerturbations
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-!
# Differentials in the first-input sewing coordinates

The actual child gauge and its inverse preserve the punctured component
surfaces on their respective images. Pullback of the coefficient one-form is
smooth up to the closed-disc boundary.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

open Floer

theorem oneNodeRootCoordinate_contDiffAt {z : ℂ} (hz : z ≠ 1) :
    ContDiffAt ℝ ∞ oneNodeRootCoordinate z := by
  have hnum : ContDiffAt ℝ ∞ (fun w : ℂ ↦ Complex.I * (1 + w)) z :=
    contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id)
  have hden : ContDiffAt ℝ ∞ (fun w : ℂ ↦ 1 - w) z := contDiffAt_const.sub contDiffAt_id
  exact (Floer.UnaryStrip.contDiffAt_complex_div hnum hden
    (sub_ne_zero.mpr hz.symm)).sub contDiffAt_const

/-- The actual rescaling multiplies the norm of the root offset by its scale. -/
theorem oneNodeChildGauge_norm_rootCoordinate {s : ℝ} (hs : 0 < s) {w : ℂ}
    (hw : w ∈ closedDisc) (hw₁ : w ≠ 1) :
    ‖oneNodeRootCoordinate ((oneNodeChildGauge s hs).toFun w)‖ = s * ‖oneNodeRootCoordinate w‖ := by
  unfold oneNodeRootCoordinate
  rw [childGauge_realOffset s hs hw hw₁, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hs]

private theorem rootCoordinate_norm_continuousOn {K : Set ℂ} (hKs : K ⊆ normalizedTriangle.surface) :
    ContinuousOn (fun z ↦ ‖oneNodeRootCoordinate z‖) K :=
  fun _ hz ↦ (oneNodeRootCoordinate_contDiffAt (contour_ne_one (hKs hz))).continuousAt.norm
    |>.continuousWithinAt

theorem oneNodePositiveScale (u : SewingParameters 1 0) (hu : SewingPositive u) :
    0 < oneNodeScale (u.1 0) := scaleAt_pos hu

private theorem oneNodeChildGauge_eq_at_parameter (u : SewingParameters 1 0) (hu : SewingPositive u) :
    oneNodeSewingGauge 1 u = oneNodeChildGauge (oneNodeScale (u.1 0)) (oneNodePositiveScale u hu) := by
  simp only [oneNodeSewingGauge, dite_eq_left hu, oneNodeGauge,
    show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl, Fin.cases_succ, scaleAt, parameter]

theorem oneNodeParent_surface_subset_root (u : SewingParameters 1 0) (hu : SewingPositive u) :
    (oneNodeParentDomain u).surface ⊆ normalizedTriangle.surface := by
  intro z hz
  refine ⟨hz.1, ?_⟩
  rintro ⟨i, hi⟩
  exact hz.2 ⟨rootParentFlag i, (root_puncture_into_parent u hu i).symm.trans hi⟩

/-- The inverse child gauge maps the parent punctured surface into the child surface. -/
theorem oneNodeChild_inv_mapsTo_surface (u : SewingParameters 1 0) (hu : SewingPositive u) :
    MapsTo (oneNodeSewingGauge 1 u).invFun (oneNodeParentDomain u).surface
      normalizedTriangle.surface := by
  let g := oneNodeSewingGauge 1 u
  intro z hz
  refine ⟨g.mapsTo_closed_inv hz.1, ?_⟩
  rintro ⟨i, hi⟩
  have hp := child_puncture_into_parent u hu i
  have hg : g.toFun (normalizedTriangle.puncture i) =
      (oneNodeParentDomain u).puncture (childParentFlag i) := by
    simpa only [g, oneNodeChildGauge_eq_at_parameter u hu, scaleAt, parameter] using hp
  exact hz.2 ⟨childParentFlag i, hg.symm.trans ((congrArg g.toFun hi).trans (g.inverse.2 hz.1))⟩

theorem oneNodeRootGauge_apply (u : SewingParameters 1 0) (hu : SewingPositive u) (z : ℂ) :
    (oneNodeSewingGauge 0 u).toFun z = z := by
  simp [oneNodeSewingGauge, dite_eq_left hu, oneNodeGauge, DiscAutomorphism.refl]

theorem oneNodeChildGauge_apply_at_parameter (u : SewingParameters 1 0) (hu : SewingPositive u) (z : ℂ) :
    (oneNodeSewingGauge 1 u).toFun z =
      (oneNodeChildGauge (oneNodeScale (u.1 0)) (oneNodePositiveScale u hu)).toFun z := by
  rw [oneNodeChildGauge_eq_at_parameter u hu]

theorem oneNodeScale_tendsto_zero {seq : ℕ → SewingParameters 1 0}
    (h₀ : Tendsto seq atTop (𝓝 (oneNodeParameter 0))) :
    Tendsto (fun k ↦ oneNodeScale ((seq k).1 0)) atTop (𝓝 0) := by
  have h := (contDiff_scaleAt.continuous.continuousAt (x := oneNodeParameter 0)).tendsto.comp h₀
  rw [scaleAt_zero oneNodeParameter_nodal] at h
  simpa only [Function.comp_def, scaleAt, parameter] using h

private theorem inverse_differential (g : DiscAutomorphism) {z : ℂ} (hz : z ∈ closedDisc) (v : ℂ) :
    fderivWithin ℝ g.invFun closedDisc (g.toFun z)
      (fderivWithin ℝ g.toFun closedDisc z v) = v := by
  have hcomp := g.fderivWithin_closedDisc_comp g.symm hz
  have heq : EqOn (g.symm.toFun ∘ g.toFun) id closedDisc := g.inverse.1
  have hid := (hasFDerivWithinAt_id (𝕜 := ℝ) z closedDisc).fderivWithin
    (DiscAutomorphism.uniqueDiffOn_closedDisc z hz)
  rw [fderivWithin_congr' heq hz, hid] at hcomp
  exact congrArg (fun D : ℂ →L[ℝ] ℂ ↦ D v) hcomp.symm

private theorem rootGauge_differential (u : SewingParameters 1 0) (hu : SewingPositive u)
    {z : ℂ} (hz : z ∈ closedDisc) (v : ℂ) :
    fderivWithin ℝ (oneNodeSewingGauge 0 u).toFun closedDisc z v = v := by
  have hG : EqOn (oneNodeSewingGauge 0 u).toFun id closedDisc := fun w _ ↦ oneNodeRootGauge_apply u hu w
  rw [fderivWithin_congr' hG hz,
    (hasFDerivWithinAt_id (𝕜 := ℝ) z closedDisc).fderivWithin
      (DiscAutomorphism.uniqueDiffOn_closedDisc z hz)]
  rfl

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

private theorem hamiltonianForm_smooth {m : ℕ} {d : PolygonDomain m} (D : PolygonData d form)
    (v : ℂ) : ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞
      (fun p : ℂ × M ↦ D.hamiltonianForm p.1 p.2 v) (d.surface ×ˢ univ) := by
  refine (((contMDiffOn_const (c := v.re)).mul D.smoothReal).add
    ((contMDiffOn_const (c := v.im)).mul D.smoothImag)).congr fun p _ ↦ ?_
  simp [PolygonData.hamiltonianForm_apply]

private theorem hamiltonianForm_pullback_smooth {m l : ℕ} {d : PolygonDomain m} {e : PolygonDomain l}
    (D : PolygonData e form) (f : DiscAutomorphism) (hf : MapsTo f.toFun d.surface e.surface)
    (v : ℂ) : ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞
      (fun p : ℂ × M ↦ D.hamiltonianForm (f.toFun p.1) p.2
        (fderivWithin ℝ f.toFun closedDisc p.1 v)) (d.surface ×ˢ univ) := by
  let w : ℂ → ℂ := fun z ↦ fderivWithin ℝ f.toFun closedDisc z v
  have hD : ContDiffOn ℝ ∞ w d.surface :=
    ((f.contDiffOn_closedDisc.fderivWithin DiscAutomorphism.uniqueDiffOn_closedDisc
      (m := ∞) (by simp)).clm_apply contDiffOn_const).mono (fun _ hz ↦ hz.1)
  have hfst : MapsTo (Prod.fst : ℂ × M → ℂ) (d.surface ×ˢ univ) d.surface := fun _ hp ↦ hp.1
  have hR : ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ (w p.1).re)
      (d.surface ×ˢ univ) :=
    (Complex.reCLM.contDiff.comp_contDiffOn hD).contMDiffOn.comp contMDiffOn_fst hfst
  have hI : ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ (w p.1).im)
      (d.surface ×ˢ univ) :=
    (Complex.imCLM.contDiff.comp_contDiffOn hD).contMDiffOn.comp contMDiffOn_fst hfst
  have hmaps : MapsTo (fun p : ℂ × M ↦ (f.toFun p.1, p.2))
      (d.surface ×ˢ univ) (e.surface ×ˢ univ) := fun _ hp ↦ ⟨hf hp.1, mem_univ _⟩
  have hRe := D.smoothReal.comp (PolygonData.toTarget_smooth f) hmaps
  have hIm := D.smoothImag.comp (PolygonData.toTarget_smooth f) hmaps
  refine ((hR.mul hRe).add (hI.mul hIm)).congr fun p _ ↦ ?_
  simp [PolygonData.hamiltonianForm_apply, Function.comp_def, w]

end JainFirst.NativeInterface.V2
