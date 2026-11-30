module

public import JainFirst.Floer.V5.Native.FredholmInterior
import all JainFirst.Floer.V5.Native.FredholmInterior
import all JainFirst.CornerCapFirstVariation

/-!
# Constructing the compact Hamiltonian term from fibrewise support

Support of the Hamiltonian vector fields is imposed for every fibre point, rather
than only along the base map. Their fibre derivatives therefore vanish off the
same compact domain set. The exact correction from `hasDerivAt_interiorCR` then
has compact support, even when J and its derivative have no compact support.

Continuity of the displayed coefficients, their genuine fibre derivative identities,
and a compact support set in these coordinates are the precise geometric inputs.
No compactness assertion or representative of the coefficient in L∞ is assumed.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open TauCeti.StripSobolev
open scoped ENNReal NNReal

namespace JainFirst.Floer.V5.Native

set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Fibre derivatives vanish wherever the entire fibre function vanishes. -/
theorem fibre_derivative_eq_zero {f : V → V} {u : V} {df : V →L[ℝ] V}
    (hf : HasFDerivAt f df u) (hzero : ∀ v, f v = 0) : df = 0 := by
  have hfun : f = fun _ ↦ 0 := funext hzero
  rw [hfun] at hf
  exact hf.unique (hasFDerivAt_const (0 : V) u)

/-- Fibrewise support of the vector fields gives compact support of the actual correction. -/
theorem hasCompactSupport_interiorCoefficient
    {u : ℝ × ℝ → V} {J : ℝ × ℝ → V →L[ℝ] V}
    {dJ : ℝ × ℝ → V →L[ℝ] V →L[ℝ] V}
    {Yₛ Yₜ : ℝ × ℝ → V → V} {dYₛ dYₜ : ℝ × ℝ → V →L[ℝ] V}
    (hYₛ : ∀ z, HasFDerivAt (Yₛ z) (dYₛ z) (u z))
    (hYₜ : ∀ z, HasFDerivAt (Yₜ z) (dYₜ z) (u z))
    {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    (hsupport : ∀ z ∉ S, ∀ v, Yₛ z v = 0 ∧ Yₜ z v = 0) :
    HasCompactSupport (fun z ↦ interiorCoefficient (J z) (dJ z) (Yₛ z (u z))
      (dYₛ z) (dYₜ z)) := by
  apply HasCompactSupport.intro' hS hS.isClosed
  intro z hz
  have hs : dYₛ z = 0 := fibre_derivative_eq_zero (hYₛ z) fun v ↦ (hsupport z hz v).1
  have ht : dYₜ z = 0 := fibre_derivative_eq_zero (hYₜ z) fun v ↦ (hsupport z hz v).2
  rw [(hsupport z hz (u z)).1, hs, ht, interiorCoefficient_zero]

/-- The Hamiltonian correction constructs a compact action on the completed strip source.
Only support of the vector fields and their actual fibre derivatives is supplied. -/
theorem exists_compact_interiorCoefficient [FiniteDimensional ℝ V]
    (F₀ F₁ : Submodule ℝ V) {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)
    {u : ℝ × ℝ → V} {J : ℝ × ℝ → V →L[ℝ] V}
    {dJ : ℝ × ℝ → V →L[ℝ] V →L[ℝ] V}
    {Yₛ Yₜ : ℝ × ℝ → V → V} {dYₛ dYₜ : ℝ × ℝ → V →L[ℝ] V}
    (hJ : Continuous J) (hdJ : Continuous dJ)
    (hYs : Continuous fun z ↦ Yₛ z (u z)) (hdYs : Continuous dYₛ) (hdYt : Continuous dYₜ)
    (hYₛ : ∀ z, HasFDerivAt (Yₛ z) (dYₛ z) (u z))
    (hYₜ : ∀ z, HasFDerivAt (Yₜ z) (dYₜ z) (u z))
    {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    (hsupport : ∀ z ∉ S, ∀ v, Yₛ z v = 0 ∧ Yₜ z v = 0) :
    ∃ a : Lp (V →L[ℝ] V) ∞ stripMeasure,
      a =ᵐ[stripMeasure] (fun z ↦
        interiorCoefficient (J z) (dJ z) (Yₛ z (u z)) (dYₛ z) (dYₜ z)) ∧
        IsCompactOperator ((Lp.operatorMultiplication p a).comp
          (StripGluing.Sobolev.valueL F₀ F₁ p)) := by
  have hc : Continuous (fun z ↦
      interiorCoefficient (J z) (dJ z) (Yₛ z (u z)) (dYₛ z) (dYₜ z)) := by
    exact (hdYt.neg.add (hJ.clm_comp hdYs)).add
      (((ContinuousLinearMap.flipₗᵢ ℝ V V V).continuous.comp hdJ).clm_apply hYs)
  exact exists_compact_coefficient_of_compactSupport F₀ F₁ hp hc
    (hasCompactSupport_interiorCoefficient hYₛ hYₜ hS hsupport)

end JainFirst.Floer.V5.Native
