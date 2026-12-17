module

public import JainFirst.Native.StripAnalysis.StripGaugeValueDecay
public import JainFirst.Floer.V4.PairExistence.StationaryStripCompactification
public import TauCeti.Topology.Algebra.Module.ComplexSmulI
public import TauCeti.Analysis.Complex.NormalizedDeterminant
public import JainFirst.Native.StripAnalysis.StripDeterminantGaugeSquare
import all TauCeti.LinearAlgebra.Complex.Module
import all JainFirst.Floer.Strip

/-!
# Compactifying the actual complex strip gauge

A continuous strip field converging uniformly to one value extends to the
native compactified square. A complex invertible field converging to the
identity therefore extends as a complex frame with identity end values. Its
normalized squared determinant is an extending change of determinant frame.
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped Topology unitInterval

namespace JainFirst.Native.StripAnalysis

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- The native compactified interval consists of its two ends and the actual
finite strip parameters. -/
theorem chordInterval_forall_of_ends_and_stripParameter
    (P : ChordInterval → Prop) (h₀ : P chordStart) (h₁ : P chordFinish)
    (h : ∀ s : ℝ, P (stripParameter s)) : ∀ t, P t := by
  intro t
  obtain ⟨r, rfl⟩ := stripEndHomeomorph.surjective t
  induction r using EReal.rec with
  | bot => simpa only [stripEndHomeomorph_bot] using h₀
  | top => simpa only [stripEndHomeomorph_top] using h₁
  | coe s => simpa only [stripEndHomeomorph_coe] using h s

/-- Uniform exponential value convergence gives an extension with the literal
native strip parameter. Only continuity is required of the field. -/
theorem exists_stripFieldCompactification_of_exponential
    {E : Type} [NormedAddCommGroup E] (A : ℝ × ℝ → E) (L : E)
    (hA : ContinuousOn A closedStrip) {κ M : ℝ} (hκ : 0 < κ)
    (hTail : ∀ z ∈ closedStrip, ‖A z - L‖ ≤ M * Real.exp (-κ * |z.1|)) :
    ∃ F : C(ChordInterval × ChordInterval, E),
      (∀ s : ℝ, ∀ t : ChordInterval, F (stripParameter s, t) = A (s, (t : ℝ))) ∧
      (∀ t, F (chordStart, t) = L) ∧ (∀ t, F (chordFinish, t) = L) := by
  have hlim (d : Bool) : TendstoUniformlyOn (fun s t ↦ A (s, t)) (fun _ ↦ L)
      (if d then atTop else atBot) (Icc (0 : ℝ) 1) := by
    have habs : Tendsto (fun s : ℝ ↦ |s|) (if d then atTop else atBot) atTop := by
      cases d
      · exact tendsto_abs_atBot_atTop
      · exact tendsto_abs_atTop_atTop
    have he := (Real.tendsto_exp_atBot.comp
      (habs.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))).const_mul M
    rw [mul_zero] at he
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    filter_upwards [he.eventually (Iio_mem_nhds hε)] with s hs t ht
    rw [dist_comm, dist_eq_norm]
    exact (hTail (s, t) ht).trans_lt hs
  have hA' : ContinuousOn A (univ ×ˢ Icc (0 : ℝ) 1) :=
    hA.mono fun _ hz ↦ hz.2
  obtain ⟨F, hF, hF₀, hF₁⟩ := exists_continuous_stripCompactification hA' (hlim false) (hlim true)
  let e : C(ChordInterval, EReal) := ⟨stripEndHomeomorph.symm, stripEndHomeomorph.symm.continuous⟩
  have he (s : ℝ) : e (stripParameter s) = (s : EReal) :=
    stripEndHomeomorph.symm_apply_eq.mpr (stripEndHomeomorph_coe s).symm
  have he₀ : e chordStart = ⊥ :=
    stripEndHomeomorph.symm_apply_eq.mpr stripEndHomeomorph_bot.symm
  have he₁ : e chordFinish = ⊤ :=
    stripEndHomeomorph.symm_apply_eq.mpr stripEndHomeomorph_top.symm
  refine ⟨F.comp (e.prodMap (ContinuousMap.id _)), fun s t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · change F (e (stripParameter s), t) = _
    rw [he, hF]
  · change F (e chordStart, t) = L
    rw [he₀, hF₀]
  · change F (e chordFinish, t) = L
    rw [he₁, hF₁]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- An actual invertible real-linear map commuting with multiplication by `i`,
regarded as a complex-linear equivalence. -/
@[expose]
def stripComplexEquiv (A : V →L[ℝ] V) (hInv : A.IsInvertible)
    (hJ : ∀ v, A (Complex.I • v) = Complex.I • A v) : V ≃L[ℂ] V :=
  (LinearEquiv.ofBijective (A.toLinearMap.complexOfMapISmul hJ)
    (by simpa only [LinearMap.coe_complexOfMapISmul, ContinuousLinearMap.coe_coe]
      using hInv.bijective)).toContinuousLinearEquiv

@[simp]
theorem stripComplexEquiv_apply (A : V →L[ℝ] V) (hInv : A.IsInvertible)
    (hJ : ∀ v, A (Complex.I • v) = Complex.I • A v) (v : V) :
    stripComplexEquiv A hInv hJ v = A v := by
  exact congrFun (LinearMap.coe_complexOfMapISmul A.toLinearMap hJ) v

/-- Complexifying the actual field preserves its continuous dependence on the
base point. -/
theorem continuous_stripComplexEquiv {X : Type} [TopologicalSpace X]
    (A : X → V →L[ℝ] V) (hA : Continuous A) (hInv : ∀ x, (A x).IsInvertible)
    (hJ : ∀ x v, A x (Complex.I • v) = Complex.I • A x v) :
    Continuous fun x ↦ (stripComplexEquiv (A x) (hInv x) (hJ x) : V →L[ℂ] V) := by
  apply continuous_clm_apply.2
  intro v
  exact hA.clm_apply continuous_const

/-- The constructed strip gauge extends as an actual complex frame, with the
identity on the two native end faces. -/
theorem exists_stripComplexGaugeCompactification
    (A : ℝ × ℝ → V →L[ℝ] V) (hA : ContinuousOn A closedStrip)
    (hInv : ∀ z ∈ closedStrip, (A z).IsInvertible)
    (hJ : ∀ z ∈ closedStrip, ∀ v, A z (Complex.I • v) = Complex.I • A z v)
    {κ M : ℝ} (hκ : 0 < κ)
    (hTail : ∀ z ∈ closedStrip, ‖A z - 1‖ ≤ M * Real.exp (-κ * |z.1|)) :
    ∃ F : ChordInterval × ChordInterval → V ≃L[ℂ] V,
      Continuous (fun q ↦ (F q : V →L[ℂ] V)) ∧
      (∀ s : ℝ, ∀ t : ChordInterval, ∀ v, F (stripParameter s, t) v = A (s, (t : ℝ)) v) ∧
      (∀ t, F (chordStart, t) = ContinuousLinearEquiv.refl ℂ V) ∧
      (∀ t, F (chordFinish, t) = ContinuousLinearEquiv.refl ℂ V) := by
  obtain ⟨F, hF, hF₀, hF₁⟩ := exists_stripFieldCompactification_of_exponential A 1 hA hκ hTail
  have hFI : ∀ q, (F q).IsInvertible := by
    intro ⟨r, t⟩
    apply chordInterval_forall_of_ends_and_stripParameter (fun r ↦ (F (r, t)).IsInvertible)
    · rw [hF₀]
      exact ⟨ContinuousLinearEquiv.refl ℝ V, rfl⟩
    · rw [hF₁]
      exact ⟨ContinuousLinearEquiv.refl ℝ V, rfl⟩
    · intro s
      rw [hF]
      exact hInv (s, (t : ℝ)) t.property
  have hFJ : ∀ q v, F q (Complex.I • v) = Complex.I • F q v := by
    intro ⟨r, t⟩ v
    apply chordInterval_forall_of_ends_and_stripParameter
      (fun r ↦ F (r, t) (Complex.I • v) = Complex.I • F (r, t) v)
    · rw [hF₀]
      rfl
    · rw [hF₁]
      rfl
    · intro s
      rw [hF]
      exact hJ (s, (t : ℝ)) t.property v
  let B (q : ChordInterval × ChordInterval) := stripComplexEquiv (F q) (hFI q) (hFJ q)
  refine ⟨B, continuous_stripComplexEquiv F F.continuous hFI hFJ, ?_, ?_, ?_⟩
  · intro s t v
    change F (stripParameter s, t) v = _
    rw [hF]
  · intro t
    ext v
    change F (chordStart, t) v = v
    rw [hF₀]
    rfl
  · intro t
    ext v
    change F (chordFinish, t) v = v
    rw [hF₁]
    rfl

end JainFirst.Native.StripAnalysis
