module

public import JainFirst.NativeInterface.PolygonBodyPrincipal
public import JainFirst.NativeInterface.PolygonInteriorLinearization
public import JainFirst.Native.StripAnalysis.CRCoefficient
public import TauCeti.Analysis.Fredholm.Basic
public import JainFirst.NativeInterface.PolygonSmoothCore

/-!
# The one-ended cap operators (Seidel §11g, (8.15)–(8.18))

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11g: the half-plane operator `D_{H,λ}` is
the operator `∂̄ = ∂_s + J ∂_t` with constant `J` on the half plane `H` with a once-punctured
strip-like end and boundary values along a Lagrangian path. In the weighted completions of the caps
(`CapSpaces.lean`) the raw jet of a field is `(a, b, c) = w · (ξ, ∂_f ξ, ∂_{if} ξ)`, so the operator is
multiplication of the raw jet by the CONSTANT symbol `(a, b, c) ↦ b + J c` (`capSymbol`), the
constant tail symbol `stripTailConstantSymbol J` of the polygon end in the model frames.

* `capOperator J : PolygonW1p S d F 4 →L[ℝ] PolygonLp S 4` and its formulas `capOperator_ae` (every
  completed field) and `capOperator_weightedJet` (a smooth field: `w · (∂_f ξ + J ∂_{if} ξ)`).
* `capRowOperator J`: multiplication by the native body row `(a, b, c) ↦ c − J b`
  (`nativeBodyJetRow (0, 1) J 0`), the form read by the body parametrices;
  `capOperator_eq_comp`: `capOperator J = J ∘ capRowOperator J` for `J² = −1`, and
  `capOperator_isFredholm_of_row`: Fredholmness passes from the row operator to the cap operator.
* `polygonPartnerCoordinates_eq_of_conformal`: with `second = I • first` the partner coordinates of
  the identity transport are `(0, 1)`, so the row operator is in native body-row form
  (`capRowOperator_nativeBodyRow`).
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.PolygonBodyLocalization
  JainFirst.Native.StripAnalysis

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ} {S : SobolevData}
  {d : Domain n} {F : Fin (n + 1) → ℂ → Submodule ℝ V}

/-- **The constant cap symbol** `(a, b, c) ↦ b + J c`, i.e. `∂_s + J ∂_t` in a cylindrical frame. -/
abbrev capSymbol (J : V →L[ℝ] V) : (V × V × V) →L[ℝ] V := stripCRJetCoefficient J 0

theorem capSymbol_apply (J : V →L[ℝ] V) (q : V × V × V) : capSymbol J q = q.2.1 + J q.2.2 := by
  simp [capSymbol, stripCRJetCoefficient_apply]

variable (S d F) in
/-- **The cap operator**: multiplication of the raw weighted jet by the constant symbol
`(a, b, c) ↦ b + J c`, a bounded operator from the actual cap completion to its `L⁴` target. -/
@[expose] def capOperator (J : V →L[ℝ] V) : PolygonW1p S d F 4 →L[ℝ] PolygonLp (V := V) S 4 :=
  ((capSymbol J).compLpL 4 S.measure).comp (PolygonW1p S d F 4).subtypeL

/-- The cap operator on every completed field. -/
theorem capOperator_ae (J : V →L[ℝ] V) (x : PolygonW1p S d F 4) :
    (capOperator S d F J x : ℂ → V) =ᵐ[S.measure] fun z ↦ (x.val z).2.1 + J (x.val z).2.2 := by
  filter_upwards [(capSymbol J).coeFn_compLpL (p := 4) x.val] with z hz
  change ((capSymbol J).compLpL 4 S.measure x.val : ℂ → V) z = _
  rw [hz, capSymbol_apply]

/-- **The cap operator on a smooth field**: `w · (∂_f ξ + J ∂_{if} ξ)`, derivatives within the cap
surface along the declared frame. -/
theorem capOperator_weightedJet (J : V →L[ℝ] V) {ξ : ℂ → V} (x : PolygonW1p S d F 4)
    (hx : (x.val : ℂ → V × V × V) =ᵐ[S.measure] weightedJet S d ξ) :
    (capOperator S d F J x : ℂ → V) =ᵐ[S.measure] fun z ↦
      S.weight z • (fderivWithin ℝ ξ d.surface z (S.first z) +
        J (fderivWithin ℝ ξ d.surface z (S.second z))) := by
  filter_upwards [capOperator_ae J x, hx] with z hz hxz
  rw [hz, hxz]
  simp only [weightedJet, Prod.smul_snd, Prod.smul_fst, map_smul, smul_add]

/-- The native body row `(a, b, c) ↦ c − J b`. -/
abbrev capRowSymbol (J : V →L[ℝ] V) : (V × V × V) →L[ℝ] V := nativeBodyJetRow (0, 1) J 0

theorem capRowSymbol_apply (J : V →L[ℝ] V) (q : V × V × V) : capRowSymbol J q = q.2.2 - J q.2.1 := by
  simp only [capRowSymbol, nativeBodyJetRow_apply, polygonTubePrincipal_apply, zero_smul,
    one_smul, zero_sub, zero_apply, add_zero]
  abel

variable (S d F) in
/-- **The row form of the cap operator**: multiplication by `(a, b, c) ↦ c − J b`. -/
@[expose] def capRowOperator (J : V →L[ℝ] V) : PolygonW1p S d F 4 →L[ℝ] PolygonLp (V := V) S 4 :=
  ((capRowSymbol J).compLpL 4 S.measure).comp (PolygonW1p S d F 4).subtypeL

theorem capRowOperator_ae (J : V →L[ℝ] V) (x : PolygonW1p S d F 4) :
    (capRowOperator S d F J x : ℂ → V) =ᵐ[S.measure] fun z ↦ capRowSymbol J (x.val z) := by
  filter_upwards [(capRowSymbol J).coeFn_compLpL (p := 4) x.val] with z hz
  exact hz

theorem apply_apply_of_mul_self {J : V →L[ℝ] V} (hJ : J * J = -1) (v : V) : J (J v) = -v := by
  have h := congrArg (fun T : V →L[ℝ] V ↦ T v) hJ
  simpa using h

/-- `b + J c = J (c − J b)` when `J² = −1`. -/
theorem capSymbol_eq_comp {J : V →L[ℝ] V} (hJ : J * J = -1) :
    capSymbol J = J.comp (capRowSymbol J) := by
  refine ContinuousLinearMap.ext fun q ↦ ?_
  rw [capSymbol_apply, ContinuousLinearMap.comp_apply, capRowSymbol_apply, map_sub]
  rw [apply_apply_of_mul_self hJ, sub_neg_eq_add, add_comm]

/-- Multiplication by an involutive-up-to-sign `J` on the target is an isomorphism. -/
@[expose] def targetStructureEquiv {J : V →L[ℝ] V} (hJ : J * J = -1) :
    PolygonLp (V := V) S 4 ≃L[ℝ] PolygonLp (V := V) S 4 :=
  ContinuousLinearEquiv.equivOfInverse (J.compLpL 4 S.measure) ((-J).compLpL 4 S.measure)
    (fun y ↦ by
      apply Lp.ext
      filter_upwards [(-J).coeFn_compLpL (p := 4) (J.compLpL 4 S.measure y),
        J.coeFn_compLpL (p := 4) y] with z h1 h2
      rw [h1, h2]
      rw [neg_apply, apply_apply_of_mul_self hJ, neg_neg])
    (fun y ↦ by
      apply Lp.ext
      filter_upwards [J.coeFn_compLpL (p := 4) ((-J).compLpL 4 S.measure y),
        (-J).coeFn_compLpL (p := 4) y] with z h1 h2
      rw [h1, h2]
      rw [neg_apply, map_neg, apply_apply_of_mul_self hJ, neg_neg])

theorem capOperator_eq_comp {J : V →L[ℝ] V} (hJ : J * J = -1) :
    capOperator S d F J =
      ((targetStructureEquiv (S := S) hJ : PolygonLp (V := V) S 4 →L[ℝ] PolygonLp (V := V) S 4)).comp
        (capRowOperator S d F J) := by
  ext1 x
  apply Lp.ext
  change (capOperator S d F J x : ℂ → V) =ᵐ[S.measure]
    (J.compLpL 4 S.measure (capRowOperator S d F J x) : ℂ → V)
  filter_upwards [capOperator_ae J x, J.coeFn_compLpL (p := 4) (capRowOperator S d F J x),
    capRowOperator_ae J x] with z h1 h2 h3
  rw [h1, h2, h3, ← ContinuousLinearMap.comp_apply, ← capSymbol_eq_comp hJ, capSymbol_apply]

/-- **Fredholmness passes from the row operator to the cap operator.** -/
theorem capOperator_isFredholm_of_row {J : V →L[ℝ] V} (hJ : J * J = -1)
    (h : (capRowOperator S d F J).IsFredholm) : (capOperator S d F J).IsFredholm := by
  rw [capOperator_eq_comp hJ]
  exact h.equiv_comp _

/-- With a conformal frame (`second = I • first`) the identity transport has partner coordinates
`(0, 1)` at every surface point. -/
theorem polygonPartnerCoordinates_eq_of_conformal (hS : S.Valid d)
    (hsecond : ∀ z, S.second z = Complex.I * S.first z) {τ σ : ℂ → ℂ}
    (hτ : EqOn τ id d.surface) (hσ : EqOn σ id d.surface) {z : ℂ} (hz : z ∈ d.surface) :
    polygonPartnerCoordinates S d d τ σ z = (0, 1) := by
  have h1 := sourceFrame_polygonPartnerCoordinates_center hS hτ hσ hz
  have h2 : S.sourceFrame z (0, 1) = Complex.I * S.first z := by
    rw [SobolevData.sourceFrame_apply]
    simp only [zero_smul, one_smul, zero_add]
    exact hsecond z
  obtain ⟨e, he⟩ := S.sourceFrame_isInvertible hS hz
  apply e.injective
  have he' : ∀ v, e v = S.sourceFrame z v := fun v ↦ by rw [← he]; rfl
  rw [he', he', h1, h2]

/-- **The row operator is in native body-row form** (zero zeroth-order term), as read by the body
parametrices, for the identity transport. -/
theorem capRowOperator_nativeBodyRow (hS : S.Valid d)
    (hsecond : ∀ z, S.second z = Complex.I * S.first z) (J : V →L[ℝ] V)
    (x : PolygonW1p S d F 4) :
    (capRowOperator S d F J x : ℂ → V) =ᵐ[S.measure] fun z ↦
      nativeBodyJetRow (polygonPartnerCoordinates S d d id id z) J 0 (x.val z) := by
  filter_upwards [capRowOperator_ae J x, ae_mem_polygonOpenDisc S] with z hz hzO
  rw [hz, polygonPartnerCoordinates_eq_of_conformal hS hsecond (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (DiscBoundaryExpansion.openDisc_subset_surface d hzO)]

end JainFirst.Unconditional.Polygon.Caps
