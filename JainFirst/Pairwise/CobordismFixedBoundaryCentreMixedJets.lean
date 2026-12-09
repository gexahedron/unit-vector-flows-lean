module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The mixed first jets of a smooth tube are determined on its centre by
the vertical frame along the whole centre strip. -/

@[expose] public noncomputable section

open scoped ContDiff

namespace JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {B E W : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- At the centre, varying a horizontal jet in the fibre equals varying
the vertical frame in the base direction. -/
theorem tube_centre_mixed_first_jets
    {Λ : B × E → W} (z : B) (hΛ : ContDiffAt ℝ ∞ Λ (z,0)) (v : E) (w : B) :
    fderiv ℝ (fun x : E ↦ fderiv ℝ Λ (z,x) (w,0)) 0 v =
    fderiv ℝ (fun y : B ↦ fderiv ℝ Λ (y,0) (0,v)) z w := by
  let D := fderiv ℝ (fderiv ℝ Λ) (z,0)
  have hd : HasFDerivAt (fderiv ℝ Λ) D (z,0) :=
    ((hΛ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hx := (hasFDerivAt_const (𝕜 := ℝ) z (0 : E)).prodMk (hasFDerivAt_id (0 : E))
  have hy := (hasFDerivAt_id z).prodMk (hasFDerivAt_const (𝕜 := ℝ) (0 : E) z)
  have hh := (ContinuousLinearMap.apply ℝ W (w,(0 : E))).hasFDerivAt.comp (0 : E)
    (hd.comp (0 : E) hx)
  have hv := (ContinuousLinearMap.apply ℝ W ((0 : B),v)).hasFDerivAt.comp z
    (hd.comp z hy)
  have hh' : HasFDerivAt (fun x : E ↦ fderiv ℝ Λ (z,x) (w,0)) _ 0 := hh
  have hv' : HasFDerivAt (fun y : B ↦ fderiv ℝ Λ (y,0) (0,v)) _ z := hv
  rw [hh'.fderiv, hv'.fderiv]
  change D (0,v) (w,0) = D (w,0) (0,v)
  exact hΛ.isSymmSndFDerivAt
    (by simp) (0,v) (w,0)

/-- If two genuine tube readouts have the same fibre frame in a
neighborhood along the centre, their mixed first jets coincide there.
No equality of off-centre charts is required. -/
theorem tube_centre_mixed_first_jets_congr
    {Λ Ψ : B × E → W} (z : B) (hΛ : ContDiffAt ℝ ∞ Λ (z,0)) (hΨ : ContDiffAt ℝ ∞ Ψ (z,0))
    (v : E) (w : B)
    (hFrame : (fun y : B ↦ fderiv ℝ Λ (y,0) (0,v)) =ᶠ[nhds z]
      (fun y : B ↦ fderiv ℝ Ψ (y,0) (0,v))) :
    fderiv ℝ (fun x : E ↦ fderiv ℝ Λ (z,x) (w,0)) 0 v =
    fderiv ℝ (fun x : E ↦ fderiv ℝ Ψ (z,x) (w,0)) 0 v := by
  rw [tube_centre_mixed_first_jets z hΛ, tube_centre_mixed_first_jets z hΨ, hFrame.fderiv_eq]

/-- At the centre, the horizontal jet itself is determined by the
centre map, independent of how the tube extends off that map. -/
theorem tube_centre_horizontal_jet_congr
    {Λ Ψ : B × E → W} (z : B) (hΛ : ContDiffAt ℝ ∞ Λ (z,0)) (hΨ : ContDiffAt ℝ ∞ Ψ (z,0)) (w : B)
    (hCentre : (fun y : B ↦ Λ (y,0)) =ᶠ[nhds z] (fun y : B ↦ Ψ (y,0))) :
    fderiv ℝ Λ (z,0) (w,0) = fderiv ℝ Ψ (z,0) (w,0) := by
  have ha := (hasFDerivAt_id z).prodMk (hasFDerivAt_const (𝕜 := ℝ) (0 : E) z)
  have hl := (hΛ.differentiableAt (by simp)).hasFDerivAt.comp z ha
  have hp := (hΨ.differentiableAt (by simp)).hasFDerivAt.comp z ha
  have h := congrArg (fun L : B →L[ℝ] W ↦ L w) (hCentre.fderiv_eq (𝕜 := ℝ))
  change HasFDerivAt (fun y : B ↦ Λ (y,0)) _ z at hl
  change HasFDerivAt (fun y : B ↦ Ψ (y,0)) _ z at hp
  rw [hl.fderiv, hp.fderiv] at h
  exact h

/-- Two tubes have the same horizontal jet to first order in the state
at zero, as soon as both their centre and vertical frame agree locally
along the centre. This is the data needed before applying the readout
to the linearized Cauchy–Riemann residual. -/
theorem tube_centre_horizontal_jet_first_order_congr
    {Λ Ψ : B × E → W} (z : B) (hΛ : ContDiffAt ℝ ∞ Λ (z,0)) (hΨ : ContDiffAt ℝ ∞ Ψ (z,0)) (w : B)
    (hCentre : (fun y : B ↦ Λ (y,0)) =ᶠ[nhds z] (fun y : B ↦ Ψ (y,0)))
    (hFrame : ∀ v : E, (fun y : B ↦ fderiv ℝ Λ (y,0) (0,v)) =ᶠ[nhds z]
      (fun y : B ↦ fderiv ℝ Ψ (y,0) (0,v))) :
    fderiv ℝ Λ (z,0) (w,0) = fderiv ℝ Ψ (z,0) (w,0) ∧
    fderiv ℝ (fun x : E ↦ fderiv ℝ Λ (z,x) (w,0)) 0 =
      fderiv ℝ (fun x : E ↦ fderiv ℝ Ψ (z,x) (w,0)) 0 := by
  refine ⟨tube_centre_horizontal_jet_congr z hΛ hΨ w hCentre, ?_⟩
  apply ContinuousLinearMap.ext
  exact fun v ↦ tube_centre_mixed_first_jets_congr z hΛ hΨ v w (hFrame v)

/-- At fixed base coordinates, the actual principal endomorphism is
evaluated on the moving physical value of the tube. -/
def tubeAmbientResidual (Λ : B × E → W) (J : W → W →L[ℝ] W)
    (z : B) (s t : B) (x : E) : W :=
  fderiv ℝ Λ (z,x) (s,0) + J (Λ (z,x)) (fderiv ℝ Λ (z,x) (t,0))

/-- The state derivative of the unprojected Cauchy–Riemann residual
at the centre needs only the physical centre and vertical frame
along the base. This comparison preserves the varying principal
endomorphism and does not assume equality of any off-centre inverse. -/
theorem tubeAmbientResidual_centre_fderiv_congr_local
    {Λ Ψ : B × E → W} {J : W → W →L[ℝ] W}
    (z : B) (hΛ : ContDiffAt ℝ ∞ Λ (z,0)) (hΨ : ContDiffAt ℝ ∞ Ψ (z,0))
    (hJ : ContDiffAt ℝ ∞ J (Λ (z,0))) (s t : B)
    (hCentre : (fun y : B ↦ Λ (y,0)) =ᶠ[nhds z] (fun y : B ↦ Ψ (y,0)))
    (hFrame : ∀ v : E, (fun y : B ↦ fderiv ℝ Λ (y,0) (0,v)) =ᶠ[nhds z]
      (fun y : B ↦ fderiv ℝ Ψ (y,0) (0,v))) :
    fderiv ℝ (tubeAmbientResidual Λ J z s t) 0 =
      fderiv ℝ (tubeAmbientResidual Ψ J z s t) 0 := by
  let val (F : B × E → W) (x : E) := F (z,x)
  let jet (F : B × E → W) (w : B) (x : E) := fderiv ℝ F (z,x) (w,0)
  have he : ContDiff ℝ ∞ (fun x : E ↦ (z,x)) := contDiff_const.prodMk contDiff_id
  have hdVal (F : B × E → W) (hF : ContDiffAt ℝ ∞ F (z,0)) :
      HasFDerivAt (val F)
        ((fderiv ℝ F (z,0)).comp (ContinuousLinearMap.inr ℝ B E)) 0 := by
    exact (hF.differentiableAt (by simp)).hasFDerivAt.comp (0 : E)
      ((hasFDerivAt_const (𝕜 := ℝ) z (0 : E)).prodMk (hasFDerivAt_id (0 : E)))
  have hdJet (F : B × E → W) (hF : ContDiffAt ℝ ∞ F (z,0)) (w : B) :
      DifferentiableAt ℝ (jet F w) 0 :=
    ((ContinuousLinearMap.apply ℝ W (w,(0 : E))).differentiableAt.comp 0
      (((hF.fderiv_right (m := ∞) (by simp)).comp (0 : E) he.contDiffAt).differentiableAt (by simp)))
  have hc : val Λ 0 = val Ψ 0 := hCentre.eq_of_nhds
  have hVal : fderiv ℝ (val Λ) 0 = fderiv ℝ (val Ψ) 0 := by
    rw [(hdVal Λ hΛ).fderiv, (hdVal Ψ hΨ).fderiv]
    apply ContinuousLinearMap.ext
    exact fun v ↦ (hFrame v).eq_of_nhds
  have hJet (w : B) : jet Λ w 0 = jet Ψ w 0 ∧
      fderiv ℝ (jet Λ w) 0 = fderiv ℝ (jet Ψ w) 0 :=
    tube_centre_horizontal_jet_first_order_congr z hΛ hΨ w hCentre hFrame
  have hchain (F : B × E → W) (hF : ContDiffAt ℝ ∞ F (z,0))
      (hJF : ContDiffAt ℝ ∞ J (val F 0)) :=
    (hJF.differentiableAt (by simp)).hasFDerivAt.comp (0 : E)
      ((hdVal F hF).differentiableAt.hasFDerivAt)
  have hFormula (F : B × E → W) (hF : ContDiffAt ℝ ∞ F (z,0))
      (hJF : ContDiffAt ℝ ∞ J (val F 0)) :
      fderiv ℝ (tubeAmbientResidual F J z s t) 0 =
        fderiv ℝ (jet F s) 0 +
        ((J (val F 0)).comp (fderiv ℝ (jet F t) 0) +
          ((fderiv ℝ J (val F 0)).comp (fderiv ℝ (val F) 0)).flip (jet F t 0)) := by
    have hh := (hdJet F hF s).hasFDerivAt.add ((hchain F hF hJF).clm_apply
      (hdJet F hF t).hasFDerivAt)
    change HasFDerivAt (tubeAmbientResidual F J z s t) _ 0 at hh
    exact hh.fderiv
  have hJ' : ContDiffAt ℝ ∞ J (val Ψ 0) := hc ▸ hJ
  rw [hFormula Λ hΛ hJ, hFormula Ψ hΨ hJ', hc, hVal, (hJet s).2, (hJet t).1, (hJet t).2]

/-- Globally smooth principal endomorphism as a special case. -/
theorem tubeAmbientResidual_centre_fderiv_congr
    {Λ Ψ : B × E → W} {J : W → W →L[ℝ] W}
    (z : B) (hΛ : ContDiffAt ℝ ∞ Λ (z,0)) (hΨ : ContDiffAt ℝ ∞ Ψ (z,0))
    (hJ : ContDiff ℝ ∞ J) (s t : B)
    (hCentre : (fun y : B ↦ Λ (y,0)) =ᶠ[nhds z] (fun y ↦ Ψ (y,0)))
    (hFrame : ∀ v : E, (fun y : B ↦ fderiv ℝ Λ (y,0) (0,v)) =ᶠ[nhds z]
      (fun y ↦ fderiv ℝ Ψ (y,0) (0,v))) :
    fderiv ℝ (tubeAmbientResidual Λ J z s t) 0 =
      fderiv ℝ (tubeAmbientResidual Ψ J z s t) 0 :=
  tubeAmbientResidual_centre_fderiv_congr_local z hΛ hΨ hJ.contDiffAt s t hCentre hFrame

end JainFirst.Pairwise

/-- info: 'JainFirst.Pairwise.tube_centre_mixed_first_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.tube_centre_mixed_first_jets

/-- info: 'JainFirst.Pairwise.tube_centre_mixed_first_jets_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.tube_centre_mixed_first_jets_congr

/-- info: 'JainFirst.Pairwise.tube_centre_horizontal_jet_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.tube_centre_horizontal_jet_congr

/-- info: 'JainFirst.Pairwise.tube_centre_horizontal_jet_first_order_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.tube_centre_horizontal_jet_first_order_congr

/-- info: 'JainFirst.Pairwise.tubeAmbientResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.tubeAmbientResidual

/-- info: 'JainFirst.Pairwise.tubeAmbientResidual_centre_fderiv_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.tubeAmbientResidual_centre_fderiv_congr

/-- info: 'JainFirst.Pairwise.tubeAmbientResidual_centre_fderiv_congr_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.tubeAmbientResidual_centre_fderiv_congr_local
