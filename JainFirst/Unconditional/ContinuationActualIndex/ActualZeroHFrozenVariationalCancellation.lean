module
public import JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
import all JainFirst.Analysis.SpatialChartMixedDifferential

/-! At a genuinely autonomous zero-H stationary end the literal finite
native readout has no residual term after the true frame is made
constant. All derivatives remain physical displacement derivatives. -/

@[expose] public noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace JainFirst.Unconditional.ContinuationActualIndex

open JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

variable {V A X : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "Point" => ℝ × ℝ
local notation "Λ" => HilbertParameters

/-- Frozen native zero-H cancellation: if the literal physical vertical
frame becomes constant under the actual time gauge, retain the exact
native derivative of the residual, including its varying frame term. -/
theorem actualZeroHFrozenReadout_variationalGauge_cancels
    (q : X × V → A) (hq : ContDiff ℝ ∞ q) (clock : X → Point)
    (J : Point × A → A →L[ℝ] A) (H : (Λ × Point) × A → A)
    (a : Λ) (b : ℝ → X) (t : ℝ) (hb : ContDiffAt ℝ ∞ b t)
    (hJ : DifferentiableAt ℝ (fun y ↦ J (clock (b t),y)) (q (b t,0)))
    (hH : ∀ y, H ((a,clock (b t)),y) = 0)
    (hIn : Injective (vertical q (b t,(0 : V))))
    (E : ℝ → V →L[ℝ] V) (hE : DifferentiableAt ℝ E t)
    (C : V →L[ℝ] A)
    (hCentre : (fun τ : ℝ ↦ q (b τ,(0 : V))) =ᶠ[𝓝 t] (fun _ ↦ q (b t,(0 : V))))
    (hFrame : ∀ᶠ τ in 𝓝 t, ∀ w, vertical q (b τ,0) (E τ w) = C w) :
    let β : X × (Point →L[ℝ] X) :=
      (b t,(fderiv ℝ b t).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
    let P := principal q clock J (a,β,(0 : V))
    let Z := fderiv ℝ (fun x : V ↦ zeroth q clock J H (a,β,x)) 0
    ∀ w, P (fderiv ℝ E t 1 w) + Z (E t w) = 0 := by
  dsimp only
  let β : X × (Point →L[ℝ] X) := (b t,(fderiv ℝ b t).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  let Φ (z : ℝ × V) := q (b z.1,z.2)
  let F (τ : ℝ) := vertical q (b τ,(0 : V))
  let Jx (x : V) := J (clock (b t),q (b t,x))
  let K (x : V) := cobordismFixedBoundary_smoothLeftInverse (vertical q (b t,x))
  let D (x : V) := chartBaseFDeriv Φ t x
  let dD := fderiv ℝ D 0
  have hΦ : ContDiffAt ℝ ∞ Φ (t,(0 : V)) :=
    hq.contDiffAt.comp (t,0) ((hb.comp (t,0) contDiffAt_fst).prodMk contDiffAt_snd)
  have hPure (τ : ℝ) : chartFibreFDeriv Φ τ 0 = F τ := by
    have hin : HasFDerivAt (fun y : V ↦ (b τ,y)) (ContinuousLinearMap.inr ℝ X V) 0 :=
      hasFDerivAt_prodMk_right (b τ) (0 : V)
    have hQ : HasFDerivAt q (fderiv ℝ q (b τ,(0 : V))) (b τ,(0 : V)) :=
      (hq.differentiable (by simp) (b τ,(0 : V))).hasFDerivAt
    exact (HasFDerivAt.comp (f := fun v : V ↦ (b τ,v)) (g := q)
      (g' := fderiv ℝ q (b τ,(0 : V))) (0 : V) hQ hin).fderiv
  have hBase (x : V) : D x 1 = horizontal q (β,x) (0,1) := by
    have hin : HasFDerivAt (fun u : ℝ ↦ (b u,x))
        ((fderiv ℝ b t).prod (0 : ℝ →L[ℝ] V)) t :=
      (hb.differentiableAt (by simp)).hasFDerivAt.prodMk (hasFDerivAt_const x t)
    have hQ : HasFDerivAt q (fderiv ℝ q (b t,x)) (b t,x) :=
      (hq.differentiable (by simp) (b t,x)).hasFDerivAt
    have hh := (HasFDerivAt.comp (f := fun u : ℝ ↦ (b u,x)) (g := q)
      (g' := fderiv ℝ q (b t,x)) t hQ hin).fderiv
    change fderiv ℝ (q ∘ fun u : ℝ ↦ (b u,x)) t 1 = _
    rw [hh]; rfl
  have hLong (x : V) : horizontal q (β,x) (1,0) = 0 := by
    change fderiv ℝ q (b t,x) (fderiv ℝ b t 0,0) = 0
    rw [map_zero]; exact map_zero (fderiv ℝ q (b t,x))
  have hB₀ : D 0 1 = 0 := by
    have hc : D 0 = fderiv ℝ (fun _ : ℝ ↦ q (b t,(0 : V))) t :=
      Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hCentre
    simpa only [fderiv_const_apply,zero_apply] using
      DFunLike.congr_fun hc (1 : ℝ)
  let lift (x : V) : X × V := (b t,x)
  have hLift : ContDiff ℝ ∞ lift := contDiff_const.prodMk contDiff_id
  let qx : V → A := q ∘ lift
  let vX : V → V →L[ℝ] A := vertical q ∘ lift
  let Klim : (V →L[ℝ] A) → A →L[ℝ] V := cobordismFixedBoundary_smoothLeftInverse
  let Jlim (y : A) : A →L[ℝ] A := J (clock (b t),y)
  have hQx : DifferentiableAt ℝ qx (0 : V) := (hq.comp hLift).differentiable (by simp) 0
  have hVX : DifferentiableAt ℝ vX (0 : V) :=
    ((contDiff_vertical q hq).comp hLift).differentiable (by simp) 0
  have hK₀ : DifferentiableAt ℝ K 0 := by
    have hOp : IsOpen {L : V →L[ℝ] A | Injective L} :=
      isOpen_cobordismFixedBoundary_injectiveOperator
    have hKl : DifferentiableAt ℝ Klim (vX 0) :=
      ((contDiffOn_cobordismFixedBoundary_smoothLeftInverse _ hIn).contDiffAt
        (hOp.mem_nhds hIn)).differentiableAt (by simp)
    exact DifferentiableAt.comp (f := vX) (g := Klim) (0 : V) hKl hVX
  have hJ₀ : DifferentiableAt ℝ Jx 0 :=
    DifferentiableAt.comp (f := qx) (g := Jlim) (0 : V) hJ hQx
  have hD : HasFDerivAt D dD 0 :=
    (hasFDerivAt_chartBaseFDeriv_fibre (hΦ.of_le (by simp))).differentiableAt.hasFDerivAt
  have hDir : HasFDerivAt (fun y ↦ D y 1) (dD.flip 1) 0 := by
    simpa only [ContinuousLinearMap.comp_zero,zero_add] using
      hD.clm_apply (hasFDerivAt_const (1 : ℝ) (0 : V))
  have hR : HasFDerivAt (fun y ↦ Jx y (D y 1)) ((Jx 0).comp (dD.flip 1)) 0 := by
    simpa only [hB₀,map_zero,add_zero] using hJ₀.hasFDerivAt.clm_apply hDir
  have hRead (y : V) : zeroth q clock J H (a,β,y) = K y (Jx y (D y 1)) := by
    change K y (horizontal q (β,y) (1,0) +
      Jx y (horizontal q (β,y) (0,1) - H ((a,clock (b t)),q (b t,y)))) = _
    rw [hLong,zero_add,←hBase,hH,sub_zero]
  have hZ : fderiv ℝ (fun x : V ↦ zeroth q clock J H (a,β,x)) 0 =
      (K 0).comp ((Jx 0).comp (dD.flip 1)) := by
    rw [funext hRead]
    simpa only [hB₀,map_zero,add_zero] using
      (hK₀.hasFDerivAt.clm_apply hR).fderiv
  have hF : DifferentiableAt ℝ F t :=
    ((contDiff_vertical q hq).contDiffAt.comp t (hb.prodMk contDiffAt_const)).differentiableAt (by simp)
  intro w
  have hEw : HasFDerivAt (fun τ : ℝ ↦ E τ w) ((fderiv ℝ E t).flip w) t := by
    simpa only [ContinuousLinearMap.comp_zero,zero_add] using hE.hasFDerivAt.clm_apply (hasFDerivAt_const w t)
  have hP := hF.hasFDerivAt.clm_apply hEw
  have hConst : (fun τ ↦ F τ (E τ w)) =ᶠ[𝓝 t] (fun _ ↦ C w) :=
    hFrame.mono fun _ h ↦ h w
  have hDiff := hP.fderiv.symm.trans (hConst.fderiv_eq.trans (fderiv_const_apply (C w)))
  have hAt := DFunLike.congr_fun hDiff (1 : ℝ)
  change F t (fderiv ℝ E t 1 w) + fderiv ℝ F t 1 (E t w) = 0 at hAt
  have hMixed : fderiv ℝ F t 1 (E t w) = dD (E t w) 1 := by
    rw [show F = fun τ ↦ chartFibreFDeriv Φ τ 0 from funext fun τ ↦ (hPure τ).symm]
    exact chart_mixed_fderiv_eq (hΦ.of_le (by simp)) 1 (E t w)
  change K 0 (Jx 0 (F t (fderiv ℝ E t 1 w))) +
    fderiv ℝ (fun x : V ↦ zeroth q clock J H (a,β,x)) 0 (E t w) = 0
  rw [hZ]
  change K 0 (Jx 0 (F t (fderiv ℝ E t 1 w))) + K 0 (Jx 0 (dD (E t w) 1)) = 0
  rw [←hMixed,←map_add,←map_add,hAt,map_zero,map_zero]

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.actualZeroHFrozenReadout_variationalGauge_cancels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actualZeroHFrozenReadout_variationalGauge_cancels

end JainFirst.Unconditional.ContinuationActualIndex
