module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckNativeMeasuredMarkedBalancedGaugeSample
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckActualGaugeForcing
public import JainFirst.Unconditional.DiscNonlinear.MarkedAngularFourierPhysicalSample
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The finite-dimensional real centre estimate on the same marked
measured row. The reflected coordinate models and the actual gauged
trace are inputs, not new chart choices. The cutoff leakage and mean
derivative remain in the physical forcing estimate. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped ENNReal Interval Manifold BigOperators

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open JainFirst.Unconditional.DiscResidual TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Sq" => ChordInterval × ChordInterval
local notation "K" => (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi)
local notation "τ" => (2 * Real.pi : ℝ)
local notation "Ang" => AddCircle τ
local instance : Fact (0 < τ) := ⟨by positivity⟩
local notation "Pθ" => (@AddCircle.haarAddCircle τ _)
local notation "Ctail" => (1-Real.exp (-2))^((-2)/3:ℝ)
local notation "C₀" => (3+((3/2:ℝ)*Ctail)*Real.exp ((-2)/3))^(3/4:ℝ)
local notation "C₁" => (((3/2:ℝ)*Ctail)^(3/4:ℝ)*Real.exp (1/2:ℝ))
local notation "Cπ" => (9/Real.pi)^(1/4:ℝ)

/-- The marked reader fixes the real mean through the nonconstant sample.
Here the physical node is the very same node `0` used in the published
half-sector norm. The common cutoff is shared by every real basis
coordinate. This consumes matched reflected models for the actual
unweighted gauged field and actual mean-subtracted differential, and
does not construct those models for a selected ordinary `W`. -/
theorem nativeMeasuredMarkedBalancedGauge_center_bound
    {N E H M ι : Type} [Fintype ι]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    {form : SmoothTwoForm I M} {L₀ L₁ : Set M} {A : StripData form}
    {x₀ : HamiltonianChord A L₀ L₁} {lower upper : BraneData I M}
    {centre : C(Sq,M)} {δ : ℝ} {side : Bool} {R : ℝ}
    (hL : 2 ≤ R/2) (hhead : Real.exp (-R) < 1/8)
    (Q : ConformalRetainedDiscSection A x₀ lower upper centre δ side 0 (Real.exp (-3*R)))
    (e₀ eStar : (N × N) ≃L[ℝ] E)
    (b : Module.Basis ι ℝ N)
    (g J Z : Point → E →L[ℝ] E) (J₀ : E →L[ℝ] E)
    (hg : g (markedNodalBalancedPoint side 0 (Real.exp (-3*R))) =
      (eStar : (N × N) →L[ℝ] E).comp (e₀.symm : E →L[ℝ] (N × N)))
    (hJFrame : ∀ a c : N, J₀ (e₀ (a,c)) = e₀ (-c,a))
    (r : FaceConformalW1p side 0 (Real.exp (-3*R)) δ Q.native.chart.planes →L[ℝ] N)
    (hr : ∀ w, r w = (eStar.symm
      (Q.readValue w (markedNodalBalancedPoint side 0 (Real.exp (-3*R))))).1)
    (v : FaceConformalW1p side 0 (Real.exp (-3*R)) δ Q.native.chart.planes) (hv : r v = 0)
    (χ dχ : ℝ → ℝ)
    (U : ι → MarkedAngularRadialCore (R/2))
    (AH : ∀ i, MarkedAngularPhysicalHalf side R
      (fun x => ((U i).hx x : Ang → ℂ) + Complex.I • (U i).hθ x))
    (AV : ∀ i, MarkedAngularPhysicalHalf side R (fun x => ((U i).h x : Ang → ℂ)))
    (z₀ : ι → C(Ang,ℂ))
    (hCenter : ∀ i θ, (U i).h 0 θ = z₀ i θ - (∫ c : Ang, z₀ i c ∂Pθ))
    (hχ : ∀ i, (U i).χ = χ ∧ (U i).dχ = dχ)
    (hCut : ∀ x ∈ Icc (-R/2) (R/2),
      |χ x| ≤ 1 ∧ |dχ x| ≤ 2 ∧ (|x| ≤ R/2-1 → dχ x = 0))
    (hCompact : ∀ x ∈ Icc (-R/2) (R/2), R/2-1/4 ≤ |x| → χ x = 0) :
    let ξ : Point → E := Q.readValue v
    let p := discNeckLogPolar side 0 R
    let q (x θ : ℝ) : Point := (x/R+1/2,θ)
    let u (y : Point) := Ring.inverse (g (p y)) (ξ (p y))
    let m (x : ℝ) : N :=
      Real.pi⁻¹ • ∫ θ in 0..Real.pi, (e₀.symm (u (1/2+x/R,θ))).1
    let μ (y : Point) : E := e₀ (m (R*(y.1-1/2)),0)
    let h (y : Point) : E := u y - μ y
    let β (i : ι) (w : E) : ℂ :=
      ⟨b.repr (e₀.symm w).1 i,b.repr (e₀.symm w).2 i⟩
    let D₀ (a : Point → E) (y : Point) : E :=
      R⁻¹ • fderivWithin ℝ a K y (1,0) + J₀ (fderivWithin ℝ a K y (0,1))
    let Φ (y : Point) : E :=
      let ε := Real.exp (-3*R)
      let H₀ := g ∘ p
      let z := p y
      let dH := fderivWithin ℝ H₀ K y
      let a := faceSourceFactor side 0 ε z
      let radius := discNeckLogRadius R y.1
      let w := discNeckWeight δ z
      let j := originalDiscNeckCoreJets side 0 ε δ ξ z
      let f := j.2.1 + J z j.2.2 + Z z j.1
      Ring.inverse (H₀ y) ((sideSign side * (radius/(a*w))) •
        discNeckPolarGauge (J z) (Real.cos y.2) (Real.sin y.2) (f - Z z j.1)) -
        Ring.inverse (H₀ y)
          (R⁻¹ • (dH (1,0) (u y)) + J z (dH (0,1) (u y)))
    ∀ (_hξ : ContDiffOn ℝ 1 ξ Floer.closedStrip)
      (_hgD : DifferentiableOn ℝ (g ∘ p) K)
      (_hgUnit : ∀ y ∈ K, IsUnit (g (p y)))
      (_hInter : ∀ y ∈ K, ∀ w, J (p y) (g (p y) w) = g (p y) (J₀ w))
      (_hTrace : ∀ x ∈ Icc (-R/2) (R/2),
        (e₀.symm (u (q x 0))).2 = 0 ∧ (e₀.symm (u (q x Real.pi))).2 = 0)
      (_hValue : ∀ (i : ι) (x : ℝ), x ∈ Icc (-R/2) (R/2) → ∀ θ ∈ Icc (0 : ℝ) Real.pi,
        (U i).h x (θ : Ang) = (AV i).u x θ ∧ (AV i).u x θ = β i (h (q x θ)))
      (_hForce : ∀ (i : ι) (x : ℝ), x ∈ Ioo (-R/2) (R/2) → ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
        (AH i).u x θ = β i (D₀ u (q x θ) - D₀ μ (q x θ))),
    Real.exp (3*R/4) * ‖m 0‖ ≤
      (∑ i, ‖b i‖ * (2*Cπ*(C₀*markedAngularOriginalHalfNorm (AH i) +
        2*C₁*Real.exp (-R/4)*markedAngularOriginalHalfNorm (AV i)))) ∧
    ∀ (i : ι) (x : ℝ), x ∈ Ioo (-R/2) (R/2) → ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      (AH i).u x θ = β i (Φ (q x θ) - D₀ μ (q x θ)) := by
  classical
  intro ξ p q u m μ h β D₀ Φ hξ hgD hgUnit hInter hTrace hValue hForce
  have hR : 0 < R := by linarith
  have hJ₀ (w : E) : J₀ (J₀ w) = -w := by
    obtain ⟨⟨a,c⟩,rfl⟩ := e₀.surjective w
    rw [hJFrame,hJFrame]
    change e₀ (-(a,c)) = -e₀ (a,c)
    exact map_neg e₀ (a,c)
  have hq (x : ℝ) (hx : x ∈ Icc (-R/2) (R/2)) (θ : ℝ)
      (hθ : θ ∈ Icc (0 : ℝ) Real.pi) : q x θ ∈ K := by
    refine ⟨?_,hθ⟩
    change (0 : ℝ) ≤ x/R+1/2 ∧ x/R+1/2 ≤ 1
    have hl : -(1/2 : ℝ) ≤ x/R := (le_div_iff₀ hR).2 (by linarith [hx.1])
    have hu : x/R ≤ (1/2 : ℝ) := (div_le_iff₀ hR).2 (by linarith [hx.2])
    exact ⟨by linarith, by linarith⟩
  have hμSecond (x θ : ℝ) (hh : (e₀.symm (u (q x θ))).2 = 0) :
      (e₀.symm (h (q x θ))).2 = 0 := by
    change (e₀.symm (u (q x θ) - e₀ (m (R*((q x θ).1-1/2)),0))).2 = 0
    rw [map_sub,e₀.symm_apply_apply]
    change (e₀.symm (u (q x θ))).2 - 0 = 0
    simpa only [sub_zero] using hh
  have hReal (i : ι) (x : ℝ) (hx : x ∈ Icc (-R/2) (R/2)) :
      ((AV i).u x 0).im = 0 ∧ ((AV i).u x Real.pi).im = 0 := by
    constructor
    · rw [(hValue i x hx 0 ⟨le_rfl,Real.pi_pos.le⟩).2]
      change b.repr ((e₀.symm (h (q x 0))).2) i = 0
      simp only [hμSecond x 0 (hTrace x hx).1, map_zero, Finsupp.zero_apply]
    · rw [(hValue i x hx Real.pi ⟨Real.pi_pos.le,le_rfl⟩).2]
      change b.repr ((e₀.symm (h (q x Real.pi))).2) i = 0
      simp only [hμSecond x Real.pi (hTrace x hx).2, map_zero, Finsupp.zero_apply]
  have hAnchor : m 0 = -(e₀.symm (h (1/2,Real.pi/2))).1 :=
    (nativeMeasuredMarkedBalancedGauge_projectedComplement_sample
      (node := 0) (R := R) Q e₀ eStar g hg r hr v).2.2 hv
  have hx0 : (0 : ℝ) ∈ Icc (-R/2) (R/2) := ⟨by linarith,by linarith⟩
  have hθ0 : Real.pi/2 ∈ Icc (0 : ℝ) Real.pi := ⟨by linarith [Real.pi_pos],
    by linarith [Real.pi_pos]⟩
  have hAt : q 0 (Real.pi/2) = (1/2,Real.pi/2) := by simp [q]
  have hCoordinate (i : ι) : Real.exp (3*R/4) * ‖b.repr (m 0) i‖ ≤
      2*Cπ*(C₀*markedAngularOriginalHalfNorm (AH i) +
        2*C₁*Real.exp (-R/4)*markedAngularOriginalHalfNorm (AV i)) := by
    have hcut_i (x : ℝ) (hx : x ∈ Icc (-R/2) (R/2)) :
        |(U i).χ x| ≤ 1 ∧ |(U i).dχ x| ≤ 2 ∧
          (|x| ≤ R/2-1 → (U i).dχ x = 0) := by
      simpa only [(hχ i).1,(hχ i).2] using hCut x hx
    have hcompact_i (x : ℝ) (hx : x ∈ Icc (-R/2) (R/2)) (hh : R/2-1/4 ≤ |x|) :
        (U i).χ x = 0 := by
      rw [(hχ i).1]
      exact hCompact x hx hh
    have H := markedAngular_reflected_physical_finite_sample side hL hhead
      (U i) (AH i) (AV i) (fun x hx θ hθ => (hValue i x hx θ hθ).1)
      (hReal i) (z₀ i) (hCenter i) hcut_i hcompact_i
    let θStar : Ang := (Real.pi/2 : ℝ)
    have hβ : (U i).h 0 θStar = β i (h (1/2,Real.pi/2)) := by
      rw [← hAt]
      exact (hValue i 0 hx0 (Real.pi/2) hθ0).1.trans (hValue i 0 hx0 (Real.pi/2) hθ0).2
    have hRe : ((U i).h 0 θStar).re = -b.repr (m 0) i := by
      rw [hβ]
      change b.repr (e₀.symm (h (1/2,Real.pi/2))).1 i = -b.repr (m 0) i
      rw [hAnchor,map_neg,Finsupp.neg_apply,neg_neg]
    have hi : ‖b.repr (m 0) i‖ ≤ ‖(U i).h 0 θStar‖ := by
      simpa only [hRe,abs_neg,Real.norm_eq_abs] using Complex.abs_re_le_norm ((U i).h 0 θStar)
    exact (mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le).trans (H.2 θStar)
  constructor
  · calc
      Real.exp (3*R/4) * ‖m 0‖ =
          Real.exp (3*R/4) * ‖∑ i, b.repr (m 0) i • b i‖ := by rw [b.sum_repr]
      _ ≤ Real.exp (3*R/4) * ∑ i, ‖b.repr (m 0) i • b i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le
      _ = ∑ i, ‖b i‖ * (Real.exp (3*R/4) * ‖b.repr (m 0) i‖) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [norm_smul]
        ring
      _ ≤ _ := Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (hCoordinate i) (norm_nonneg _))
  · intro i x hx θ hθ
    rw [hForce i x hx θ hθ]
    let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    have hExact : D₀ u (q x θ) = Φ (q x θ) :=
      discNeckOriginalCore_actualGauge_forcing ξ hξ side 0 δ hR g J Z J₀ hJ₀
        hgD hgUnit hInter (hq x (Ioo_subset_Icc_self hx) θ (Ioo_subset_Icc_self hθ))
    rw [hExact]

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.nativeMeasuredMarkedBalancedGauge_center_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.nativeMeasuredMarkedBalancedGauge_center_bound
