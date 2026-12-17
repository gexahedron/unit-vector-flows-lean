module
public import JainFirst.Unconditional.ContinuationActualIndex.ActualNativeFrozenDisplacementSlot
public import JainFirst.Unconditional.ContinuationActualIndex.ActualTransverseFeatureJet
public import JainFirst.Unconditional.ContinuationActualIndex.ActualZeroHFrozenVariationalCancellation

/-! Zero-H gauge cancellation for the same canonical frozen coefficient
pair used by the actual continuation closed-width rate estimate. -/

@[expose] public noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace JainFirst.Unconditional.ContinuationActualIndex

open JainFirst.Analysis JainFirst.Floer
open JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2250000

variable {V A X : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "Point" => ℝ × ℝ
local notation "Λ" => HilbertParameters
local notation "Width" => Icc (0 : ℝ) 1

/-- Use exactly the frozen within jet on the closed width and the same
joint-displacement derivative as the native coefficient input. The
time cancellation is tested only where the physical Cauchy–Riemann
operator is defined, on the open strip. -/
theorem nativeContinuationJetCoefficientPair_zeroHFrozenGauge_cancels
    (q : X × V → A) (hq : ContDiff ℝ ∞ q) (clock : X → Point) (hCl : ContDiff ℝ ∞ clock)
    {U : Set A} (hU : IsOpen U)
    (J : Point × A → A →L[ℝ] A) (H : (Λ × Point) × A → A)
    (hJ : ContDiffOn ℝ ∞ J (univ ×ˢ U)) (hH : ContDiffOn ℝ ∞ H (univ ×ˢ U))
    (a : Λ) (b : ℝ → X) (hb : ContDiffOn ℝ ∞ (b ∘ Prod.snd) closedStrip)
    (E : ℝ → V →L[ℝ] V) (hE : ContDiff ℝ ∞ E)
    (C : V →L[ℝ] A) (x : A) (hx : x ∈ U)
    (hI : ∀ t ∈ Width, Injective (vertical q (b t,(0 : V))))
    (hCentre : ∀ t ∈ Width, q (b t,(0 : V)) = x)
    (hZero : ∀ t ∈ Width, ∀ y, H ((a,clock (b t)),y) = 0)
    (hFrame : ∀ t ∈ Width, ∀ w, vertical q (b t,0) (E t w) = C w) :
    let β (t : ℝ) := (b t,fderivWithin ℝ (b ∘ Prod.snd) closedStrip (0,t))
    let P (t : ℝ) := nativeContinuationJetCoefficientPair q clock J H (a,β t,(0 : V))
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ w, (P t).1 (fderiv ℝ E t 1 w) + (P t).2 (E t w) = 0 := by
  dsimp only
  intro t ht w
  let β (t : ℝ) := (b t,fderivWithin ℝ (b ∘ Prod.snd) closedStrip (0,t))
  have htW : t ∈ Width := Ioo_subset_Icc_self ht
  have hnt : Width ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hNear : ∀ᶠ τ in 𝓝 t, τ ∈ Width := hnt
  have hB : ContDiffOn ℝ ∞ b Width :=
    hb.comp ((contDiff_const.prodMk contDiff_id).contDiffOn :
      ContDiffOn ℝ ∞ (fun z : ℝ ↦ ((0 : ℝ),z)) Width) (fun _ hz ↦ hz)
  have hbT : ContDiffAt ℝ ∞ b t := (hB t htW).contDiffAt hnt
  let j (y : A) : A →L[ℝ] A := J (clock (b t),y)
  have hQ : q (b t,(0 : V)) ∈ U := (hCentre t htW).symm ▸ hx
  have hj : ContDiffOn ℝ ∞ j U :=
    hJ.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy ↦ ⟨mem_univ _,hy⟩)
  have hJt : DifferentiableAt ℝ j (q (b t,(0 : V))) :=
    (hj.differentiableOn (by simp) _ hQ).differentiableAt (hU.mem_nhds hQ)
  have hCent : (fun τ : ℝ ↦ q (b τ,(0 : V))) =ᶠ[𝓝 t] fun _ ↦ q (b t,(0 : V)) :=
    hNear.mono fun τ hτ ↦ (hCentre τ hτ).trans (hCentre t htW).symm
  have hF : ∀ᶠ τ in 𝓝 t, ∀ y, vertical q (b τ,0) (E τ y) = C y :=
    hNear.mono fun τ hτ ↦ hFrame τ hτ
  have hβD : (β t,(0 : V)) ∈ JainFirst.Pairwise.NativeSelectedContinuationSection.domain q U := ⟨hI t htW,hQ⟩
  have hZ := nativeContinuationJetCoefficientPair_frozenDisplacementDerivative q clock
    hq hCl hU J H hJ hH a (β t) hβD
  have hβ : β t = (b t,(fderiv ℝ b t).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
    congrArg (Prod.mk (b t)) (actualTransverseWithinJet_eq_timeDerivative b hb 0 t ht)
  change (nativeContinuationJetCoefficientPair q clock J H (a,β t,(0 : V))).1 (fderiv ℝ E t 1 w) +
    (nativeContinuationJetCoefficientPair q clock J H (a,β t,(0 : V))).2 (E t w) = 0
  rw [hZ,hβ]
  exact actualZeroHFrozenReadout_variationalGauge_cancels q hq clock J H a b t hbT
    hJt (hZero t htW) (hI t htW) E (hE.differentiable (by simp) t) C hCent hF w

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.nativeContinuationJetCoefficientPair_zeroHFrozenGauge_cancels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nativeContinuationJetCoefficientPair_zeroHFrozenGauge_cancels

end JainFirst.Unconditional.ContinuationActualIndex
