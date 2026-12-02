module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.Loop
public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.StripMaps
public import JainFirst.Unconditional.Polygon.Caps.Excision.DiscIdentities
public import JainFirst.Unconditional.Polygon.Caps.Excision.GaugeAlgebra

/-!
# The data of GZ on the closed disc (node `cap-degree`, package B)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, (11.9): the glued problem of GZ is the closed
disc with the loop `gzLoop` (McDuff–Salamon, *J-holomorphic curves*, Theorem C.1.10). This module fixes

* `GZHyp R ci co P L L' δ A`: the hypotheses of GZ (end models with the same complex structure, the body planes
  `P` equal to the end planes beyond the necks, totally real with smooth frames, `3 ≤ L, L'`, `0 ≤ δ`,
  `finrank V = 2 rk`, `A` complex-linear); `gzLoopH`, `gzΛ` (its circle planes) with `gzΛ_eq`, `gzΛ_smooth`;
* the cap target transports `capTargetOf S A w = ((2 conj (S.first w)) S.weight w)⁻¹ • A` and inverses, smooth on
  the cap surface, and the pointwise conjugation `cap_conj` (`∂̄ (A η) = capTargetOf S A (capSymbol J (jet η))`);
* the disc cutoffs `gzSigmaIn = capCutoffOf R 1 i₁` (`sin θ(s)`), `gzSigmaOut = capCutoffOf R 1 0`
  (`sin θ(−s − τ)`), and the wide body cutoff `gzChi` (`1` on `dep₀ ≤ 3`, compact support in `D̄ \ {ζ₀}`).
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Caps.Excision JainFirst.DiscSobolev
open AffineEndRadiiCaps

/-! ### Cap target transports (generic) -/

section Target

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {rk : ℕ}
  (S : SobolevData) (A : V ≃L[ℝ] (Fin rk → ℂ))

/-- The scalar `(2 conj f) w` of a datum. -/
@[expose] def capScalarOf (w : ℂ) : ℂ := (2 * (starRingEnd ℂ) (S.first w)) * (S.weight w : ℂ)

/-- **The cap target transport** `((2 conj f) w)⁻¹ • A`. -/
@[expose] def capTargetOf (w : ℂ) : V →L[ℝ] (Fin rk → ℂ) :=
  (capScalarOf S w)⁻¹ • (A : V →L[ℝ] (Fin rk → ℂ))

/-- Its inverse `A⁻¹ ∘ ((2 conj f) w •)`. -/
@[expose] def capTargetInvOf (w : ℂ) : (Fin rk → ℂ) →L[ℝ] V :=
  (A.symm : (Fin rk → ℂ) →L[ℝ] V) ∘L (capScalarOf S w • ContinuousLinearMap.id ℝ (Fin rk → ℂ))

variable {S} {m : ℕ} {dc : Domain m}

theorem capScalarOf_ne_zero (hS : S.Valid dc) {w : ℂ} (hw : w ∈ dc.surface) : capScalarOf S w ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero ((map_ne_zero _).2 (first_ne_zero_of_valid hS hw)))
    (Complex.ofReal_ne_zero.2 (weight_pos_of_valid hS hw).ne')

theorem capTargetOf_inv (hS : S.Valid dc) {w : ℂ} (hw : w ∈ dc.surface) :
    (∀ v, capTargetInvOf S A w (capTargetOf S A w v) = v) ∧
      ∀ y, capTargetOf S A w (capTargetInvOf S A w y) = y := by
  have hs := capScalarOf_ne_zero hS hw
  constructor
  · intro v
    simp only [capTargetInvOf, capTargetOf, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_smul, mul_inv_cancel₀ hs, one_smul,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  · intro y
    simp only [capTargetInvOf, capTargetOf, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, smul_smul, inv_mul_cancel₀ hs, one_smul]

theorem contDiffOn_capScalarOf (hS : S.Valid dc) : ContDiffOn ℝ ∞ (capScalarOf S) dc.surface := by
  have hc : ContDiffOn ℝ ∞ (fun w ↦ (starRingEnd ℂ) (S.first w)) dc.surface :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hS.1
  have hw : ContDiffOn ℝ ∞ (fun w ↦ ((S.weight w : ℝ) : ℂ)) dc.surface :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hS.2.2.1
  exact (contDiffOn_const.mul hc).mul hw

theorem contDiffOn_capTargetOf (hS : S.Valid dc) : ContDiffOn ℝ ∞ (capTargetOf S A) dc.surface :=
  ((contDiffOn_capScalarOf hS).inv fun _ hw ↦ capScalarOf_ne_zero hS hw).smul contDiffOn_const

theorem contDiffOn_capTargetInvOf (hS : S.Valid dc) :
    ContDiffOn ℝ ∞ (capTargetInvOf S A) dc.surface :=
  contDiffOn_const.clm_comp ((contDiffOn_capScalarOf hS).smul contDiffOn_const)

/-- **The pointwise conjugation on a cap datum**: for `A ∘ J = I • A` and `S.second = I • S.first`,
`∂̄ (A η) = capTargetOf S A (capSymbol J (weightedJet S dc η))` at every open-disc point. -/
theorem cap_conj (hS : S.Valid dc) (hsec : ∀ w, S.second w = Complex.I * S.first w)
    {J : V →L[ℝ] V} (hA : ∀ v, A (J v) = Complex.I • A v) {η : ℂ → V} {w : ℂ}
    (hw : w ∈ openDisc) (hη : DifferentiableAt ℝ η w) :
    conjWirtingerPartL (fderiv ℝ (fun y ↦ A (η y)) w) =
      capTargetOf S A w (capSymbol J (weightedJet S dc η w)) := by
  have hwS : w ∈ dc.surface := DiscBoundaryExpansion.openDisc_subset_surface dc hw
  have hnhds : dc.surface ∈ 𝓝 w := surface_mem_nhds_of_mem_openDisc dc hw
  set f := S.first w with hf
  have hf0 : f ≠ 0 := first_ne_zero_of_valid hS hwS
  have hwt : 0 < S.weight w := weight_pos_of_valid hS hwS
  have hfd : fderiv ℝ (fun y ↦ A (η y)) w = (A : V →L[ℝ] (Fin rk → ℂ)).comp (fderiv ℝ η w) :=
    ((A : V →L[ℝ] (Fin rk → ℂ)).hasFDerivAt.comp w hη.hasFDerivAt).fderiv
  have hcap := cap_row_conj (A : V →L[ℝ] (Fin rk → ℂ)) J hA (fderiv ℝ η w) hf0
  have hjet : weightedJet S dc η w = S.weight w • (η w, fderiv ℝ η w f, fderiv ℝ η w (Complex.I * f)) := by
    rw [weightedJet, fderivWithin_of_mem_nhds hnhds, hsec]
  rw [hfd, ← hcap, hjet, map_smul, capSymbol_apply, capTargetOf, smul_apply, map_smul,
    ← Complex.coe_smul, smul_smul]
  have hw0 : (S.weight w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hwt.ne'
  have hs : ((capScalarOf S w)⁻¹ * (S.weight w : ℂ) : ℂ) = (2 * (starRingEnd ℂ) f)⁻¹ := by
    rw [capScalarOf, mul_inv, mul_assoc, inv_mul_cancel₀ hw0, mul_one]
  rw [hs]

end Target

/-! ### The hypotheses of GZ and the glued loop -/

section Hyp

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Spair" => gzSurface d hn
local notation "Γ₁" => R.chartCoordinate (AffineEndRadiiCaps.firstInput hn)

/-- **The hypotheses of GZ** (end models with the same complex structure, the body planes `P` equal to the
end planes beyond the necks, `3 ≤ L, L'`, `0 ≤ δ`, `finrank V = 2 rk`, `A` complex-linear). -/
structure GZHyp (ci co : StripTransverseModel V) (P : Bool → ℝ → Submodule ℝ V) (L L' δ : ℝ)
    {rk : ℕ} (A : V ≃L[ℝ] (Fin rk → ℂ)) : Prop where
  /-- Both end models have the same complex structure. -/
  hcJ : co.complexStructure = ci.complexStructure
  /-- The body planes are the input end planes for `s ≥ 1`. -/
  hPi : ∀ b s, 1 ≤ s → P b s = ci.planes b s
  /-- The body planes are the output end planes for `s ≤ −1 − τ`. -/
  hPo : ∀ b s, s ≤ -1 - gzShift R → P b s = co.planes b s
  hL : 3 ≤ L
  hL' : 3 ≤ L'
  hδ : 0 ≤ δ
  hdim : Module.finrank ℝ V = 2 * rk
  /-- The frame `A` is complex-linear for the common complex structure. -/
  hA : ∀ v, A (ci.principal 0 v) = Complex.I • A v

/-- **A glued family of GZ**: a plane field on the disc which is the body plane where the body lives, the input
cap planes from the input neck on, the output cap planes from the output neck on, maximal totally real with local
smooth bases after `A`. (`Degree/Interface.lean`'s `gzPlanes` is one: `Loop.lean`.) -/
structure GZFam (ci co : StripTransverseModel V)
    (γi : CapPath ci.form ci.complexStructure ci.lowerPlane ci.upperPlane)
    (γo : CapPath co.form co.complexStructure co.upperPlane co.lowerPlane)
    (P : Bool → ℝ → Submodule ℝ V) (L L' : ℝ) {rk : ℕ} (A : V ≃L[ℝ] (Fin rk → ℂ))
    (Fam : ℂ → Submodule ℝ V) : Prop where
  body : ∀ z ∈ Spair, ‖z‖ = 1 → (Γ₁ z).1 ≤ L → R.endDepth 0 z ≤ L' →
    Fam z = P (gzSide R z) (Γ₁ z).1
  inp : ∀ z, (z = d.puncture (firstInput hn) ∨ (z ∈ Spair ∧ ‖z‖ = 1 ∧ 1 ≤ (Γ₁ z).1)) →
    Fam z = inputCapPlanes R γi (firstInput hn) L 0 z
  out : ∀ z, (z = d.puncture 0 ∨ (z ∈ Spair ∧ ‖z‖ = 1 ∧ 1 ≤ R.endDepth 0 z)) →
    Fam z = outputCapPlanes R γo L' 0 z
  hmax : ∀ z : Circle, IsMaximalTotallyReal (imagUnit rk)
    ((Fam z).map ((A : V →L[ℝ] (Fin rk → ℂ)) : V →ₗ[ℝ] (Fin rk → ℂ)))
  hsm : HasLocalSmoothBases fun z : Circle ↦
    (Fam z).map ((A : V →L[ℝ] (Fin rk → ℂ)) : V →ₗ[ℝ] (Fin rk → ℂ))

variable {ci co : StripTransverseModel V}
  {γi : CapPath ci.form ci.complexStructure ci.lowerPlane ci.upperPlane}
  {γo : CapPath co.form co.complexStructure co.upperPlane co.lowerPlane}
  {P : Bool → ℝ → Submodule ℝ V} {L L' δ : ℝ} {rk : ℕ} {A : V ≃L[ℝ] (Fin rk → ℂ)}
  {Fam : ℂ → Submodule ℝ V}

theorem GZHyp.principal_eq (h : GZHyp R ci co P L L' δ A) : co.principal 0 = ci.principal 0 := by
  simp only [StripTransverseModel.principal, h.hcJ]

/-- **The glued loop** of a glued family. -/
abbrev gzLoopF (hF : GZFam R ci co γi γo P L L' A Fam) : TotallyRealLoop (Fin rk → ℂ) :=
  circleLoop (fun z : Circle ↦ (Fam z).map ((A : V →L[ℝ] (Fin rk → ℂ)) : V →ₗ[ℝ] (Fin rk → ℂ)))
    hF.hmax hF.hsm

/-- The boundary planes of the glued problem. -/
abbrev gzΛ (hF : GZFam R ci co γi γo P L L' A Fam) : Circle → Submodule ℝ (Fin rk → ℂ) :=
  circlePlanes (gzLoopF R hF)

omit [FiniteDimensional ℝ V] in
theorem gzΛ_eq (hF : GZFam R ci co γi γo P L L' A Fam) (z : Circle) :
    gzΛ R hF z = (Fam z).map ((A : V →L[ℝ] (Fin rk → ℂ)) : V →ₗ[ℝ] (Fin rk → ℂ)) :=
  circlePlanes_circleLoop _ _ z

omit [FiniteDimensional ℝ V] in
theorem gzΛ_smooth (hF : GZFam R ci co γi γo P L L' A Fam) : IsSmoothTotallyRealBoundary (gzΛ R hF) := by
  have h : gzΛ R hF = fun z : Circle ↦
      (Fam z).map ((A : V →L[ℝ] (Fin rk → ℂ)) : V →ₗ[ℝ] (Fin rk → ℂ)) :=
    funext fun z ↦ circlePlanes_circleLoop _ _ z
  rw [h]
  exact hF.hsm.isSmoothTotallyRealBoundary hF.hmax

end Hyp

end JainFirst.Unconditional.Polygon.Caps.Degree
