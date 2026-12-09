module

public import JainFirst.NativeInterface.PolygonInteriorLinearization
public import JainFirst.NativeInterface.PolygonEuclideanJet
public import JainFirst.Native.StripAnalysis.CRCoefficient
import all JainFirst.NativeInterface.PolygonInteriorLinearization
import all JainFirst.StripGluingWeak

/-! Exact conformal change of the centered polygon principal row. The
calculation acts on arbitrary jets in the original weighted source frame. -/

@[expose] public noncomputable section

open Complex Filter Function Set TauCeti
open scoped ContDiff

namespace JainFirst.NativeInterface.PolygonBodyLocalization

open Floer StripGluing.Sobolev
open JainFirst.Native.StripAnalysis (stripCRJetCoefficient stripCRJetCoefficient_apply)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "End" V:max => (V →L[ℝ] V)
local notation "Jet" V:max => (V × V × V)

/-- Continuous form of the standard complex change of real source direction. -/
def crSourceFactor (c : ℂ) (J : End V) : End V :=
  c.re • ContinuousLinearMap.id ℝ V - c.im • J

theorem crSourceFactor_apply (c : ℂ) (J : End V) (v : V) :
    crSourceFactor c J v = c.re • v - c.im • J v := rfl

theorem crSourceFactor_one_apply (J : End V) (v : V) : crSourceFactor 1 J v = v := by
  simp [crSourceFactor_apply]

theorem crSourceFactor_mul (c a : ℂ) {J : End V} (hJ : J * J = -1) (v : V) :
    crSourceFactor c J (crSourceFactor a J v) = crSourceFactor (c*a) J v := by
  have hJJ (x : V) : J (J x) = -x := by
    simpa only [mul_apply_eq_comp,neg_apply,one_apply_eq_self] using DFunLike.congr_fun hJ x
  simp only [crSourceFactor_apply,map_sub,map_smul,hJJ,Complex.mul_re,Complex.mul_im]
  module

theorem crSourceFactor_intertwines (c : ℂ) (J : End V) (J₀ : End W)
    (B : W →L[ℝ] V) (hB : ∀ x, J (B x) = B (J₀ x)) (x : W) :
    crSourceFactor c J (B x) = B (crSourceFactor c J₀ x) := by
  rw [crSourceFactor_apply,crSourceFactor_apply,hB,map_sub,map_smul,map_smul]

theorem crSourceFactor_derivative (c : ℂ) {J : End V} (hJ : J * J = -1)
    (D : ℂ →L[ℝ] V) :
    crSourceFactor c J (D 1 + J (D Complex.I)) = D c + J (D (Complex.I*c)) := by
  have hJJ (v : V) : J (J v) = -v := by
    simpa only [mul_apply_eq_comp, neg_apply, one_apply_eq_self] using DFunLike.congr_fun hJ v
  rw [crSourceFactor_apply,polygonComplexLine_apply D c,polygonComplexLine_apply D (Complex.I*c)]
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,
    zero_sub,zero_add,map_add,map_smul,hJJ]
  module

theorem crSourceFactor_isInvertible [FiniteDimensional ℝ V] {c : ℂ} {J : End V}
    (hc : c ≠ 0) (hJ : J * J = -1) : (crSourceFactor c J).IsInvertible := by
  have hJJ (v : V) : J (J v) = -v := by
    simpa only [mul_apply_eq_comp, neg_apply, one_apply_eq_self] using DFunLike.congr_fun hJ v
  have hi : Function.Injective (crSourceFactor c J).toLinearMap :=
    crDirectionChange_injective J.toLinearMap hJJ hc
  let e := LinearEquiv.ofBijective (crSourceFactor c J).toLinearMap
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨e.toContinuousLinearEquiv,rfl⟩

theorem contDiffOn_crSourceFactor {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {c : X → ℂ} {J : X → End V}
    (hc : ContDiffOn ℝ ∞ c U) (hJ : ContDiffOn ℝ ∞ J U) :
    ContDiffOn ℝ ∞ (fun q ↦ crSourceFactor (c q) (J q)) U :=
  ((Complex.reCLM.contDiff.comp_contDiffOn hc).smul contDiffOn_const).sub
    ((Complex.imCLM.contDiff.comp_contDiffOn hc).smul hJ)

variable {n : ℕ} {d : Domain n} {S : SobolevData}

/-- The principal factor is smooth up to the original labelled boundary,
for the same norm witness and almost-complex structure. -/
theorem contDiffOn_polygonInteriorPrincipalFactor_surface (hS : S.Valid d)
    {J : ℂ → End V} (hJ : ContDiffOn ℝ ∞ J d.surface) :
    ContDiffOn ℝ ∞ (polygonInteriorPrincipalFactor S J) d.surface :=
  hS.2.2.1.smul (contDiffOn_crSourceFactor (contDiffOn_const.mul hS.1) hJ)

/-- Ordinary derivatives reconstructed from any raw weighted jet give
exactly the native centered principal row. -/
theorem polygonTubePrincipal_euclideanJet_center (hS : S.Valid d) {τ σ : ℂ → ℂ}
    (hτ : EqOn τ id d.surface) (hσ : EqOn σ id d.surface)
    {z : ℂ} (hz : z ∈ d.surface) {J : ℂ → End V} (hJ : J z * J z = -1)
    (v : Jet V) :
    let D := (polygonEuclideanJetCoefficient S z v).2
    polygonInteriorPrincipalFactor S J z (D 1 + J z (D Complex.I)) =
      polygonTubePrincipal (polygonPartnerCoordinates S d d τ σ z) (J z) v := by
  dsimp only
  rw [polygonInteriorPrincipalFactor_apply S J z _ hJ]
  let b := polygonPartnerCoordinates S d d τ σ z
  have hWeight := (hS.2.2.2.2.2 z hz).1.ne'
  have hMap (a : ℂ) :
      S.weight z • (polygonEuclideanJetCoefficient S z v).2 a =
        jetDerivativeL v ((S.sourceFrame z).inverse a) := by
    rw [polygonEuclideanJetCoefficient_apply]
    simp only [Prod.smul_snd,smul_apply,ContinuousLinearMap.comp_apply,smul_smul,
      mul_inv_cancel₀ hWeight,one_smul]
  have hFirst : S.first z = S.sourceFrame z (1,0) := by
    simp [SobolevData.sourceFrame_apply]
  have hPartner : Complex.I*S.first z = S.sourceFrame z b :=
    (sourceFrame_polygonPartnerCoordinates_center hS hτ hσ hz).symm
  have h₁ := (S.sourceFrame_isInvertible hS hz).inverse_apply_self (1,0)
  have h₂ := (S.sourceFrame_isInvertible hS hz).inverse_apply_self b
  rw [smul_sub,← (J z).map_smul,hMap (Complex.I*S.first z),hMap (S.first z),
    hPartner,hFirst,h₁,h₂,
    polygonTubePrincipal_apply,jetDerivativeL_apply,jetDerivativeL_apply,one_smul,zero_smul,add_zero]
  change b.1 • v.2.1 + b.2 • v.2.2 - J z v.2.1 = b.1 • v.2.1 - J z v.2.1 + b.2 • v.2.2
  abel

/-- The same equality on a displayed weighted jet, useful for insertion
through the inverse chart. -/
theorem polygonTubePrincipal_weightedAxes_center (hS : S.Valid d) {τ σ : ℂ → ℂ}
    (hτ : EqOn τ id d.surface) (hσ : EqOn σ id d.surface)
    {z : ℂ} (hz : z ∈ d.surface) {J : ℂ → End V} (hJ : J z * J z = -1)
    (x : V) (D : ℂ →L[ℝ] V) :
    polygonTubePrincipal (polygonPartnerCoordinates S d d τ σ z) (J z)
        (S.weight z • (x,D (S.first z),D (S.second z))) =
      polygonInteriorPrincipalFactor S J z (D 1 + J z (D Complex.I)) := by
  let b := polygonPartnerCoordinates S d d τ σ z
  have he := congrArg D (sourceFrame_polygonPartnerCoordinates_center hS hτ hσ hz)
  rw [SobolevData.sourceFrame_apply,map_add,map_smul,map_smul] at he
  rw [polygonInteriorPrincipalFactor_apply S J z D hJ,map_smul,polygonTubePrincipal_apply,← he]
  congr 1
  abel

/-- On the measured interior of a body patch, the target coefficient
contains the source conformal factor, the native residual's left factor,
and the actual into-model fibre map. -/
def bodyTargetReadFactor (S : SobolevData) (J : ℂ → End V) (z c : ℂ)
    (A : V →L[ℝ] W) : V →L[ℝ] W :=
  A.comp ((crSourceFactor c (J z)).comp (polygonInteriorPrincipalFactor S J z).inverse)

def bodyTargetWriteFactor (S : SobolevData) (J : ℂ → End V) (z c : ℂ)
    (B : W →L[ℝ] V) : W →L[ℝ] V :=
  (polygonInteriorPrincipalFactor S J z).comp ((crSourceFactor c⁻¹ (J z)).comp B)

theorem bodyTargetFactors_comp_apply [FiniteDimensional ℝ V] (hS : S.Valid d)
    {z : ℂ} (hz : z ∈ d.surface) {J : ℂ → End V} (hJ : J z * J z = -1)
    {c : ℂ} (hc : c ≠ 0) (A : V →L[ℝ] W) (B : W →L[ℝ] V) {k : ℝ}
    (hBA : ∀ v, B (A v) = k • v) (v : V) :
    bodyTargetWriteFactor S J z c B (bodyTargetReadFactor S J z c A v) = k • v := by
  simp only [bodyTargetWriteFactor,bodyTargetReadFactor,ContinuousLinearMap.comp_apply,hBA,map_smul]
  rw [crSourceFactor_mul c⁻¹ c hJ,inv_mul_cancel₀ hc,crSourceFactor_one_apply,
    (polygonInteriorPrincipalFactor_isInvertible hS hz hJ).self_apply_inverse]

theorem contDiffOn_bodyTargetReadFactor [FiniteDimensional ℝ V]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X}
    (hS : S.Valid d) {J : ℂ → End V} (hJ : ContDiffOn ℝ ∞ J d.surface)
    (hJ₂ : ∀ z ∈ d.surface, J z * J z = -1)
    {g : X → ℂ} (hg : ContDiffOn ℝ ∞ g U) (hgd : MapsTo g U d.surface)
    {c : X → ℂ} (hc : ContDiffOn ℝ ∞ c U)
    {A : X → V →L[ℝ] W} (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (fun q ↦ bodyTargetReadFactor S J (g q) (c q) (A q)) U := by
  have hL := (contDiffOn_polygonInteriorPrincipalFactor_surface hS hJ).clm_inverse
    (fun z hz ↦ polygonInteriorPrincipalFactor_isInvertible hS hz (hJ₂ z hz))
  exact hA.clm_comp ((contDiffOn_crSourceFactor hc (hJ.comp hg hgd)).clm_comp (hL.comp hg hgd))

theorem contDiffOn_bodyTargetWriteFactor {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} (hS : S.Valid d) {J : ℂ → End V} (hJ : ContDiffOn ℝ ∞ J d.surface)
    {g : X → ℂ} (hg : ContDiffOn ℝ ∞ g U) (hgd : MapsTo g U d.surface)
    {c : X → ℂ} (hc : ContDiffOn ℝ ∞ c U) (hc₀ : ∀ q ∈ U, c q ≠ 0)
    {B : X → W →L[ℝ] V} (hB : ContDiffOn ℝ ∞ B U) :
    ContDiffOn ℝ ∞ (fun q ↦ bodyTargetWriteFactor S J (g q) (c q) (B q)) U :=
  ((contDiffOn_polygonInteriorPrincipalFactor_surface hS hJ).comp hg hgd).clm_comp
    ((contDiffOn_crSourceFactor (hc.inv hc₀) (hJ.comp hg hgd)).clm_comp hB)

theorem bodyTargetReadFactor_principal [FiniteDimensional ℝ V]
    (hS : S.Valid d) {τ σ : ℂ → ℂ}
    (hτ : EqOn τ id d.surface) (hσ : EqOn σ id d.surface)
    {z : ℂ} (hz : z ∈ d.surface) {J : ℂ → End V} (hJ : J z * J z = -1)
    (c : ℂ) (A : V →L[ℝ] W) (J₀ : End W)
    (hA : ∀ v, J₀ (A v) = A (J z v)) (v : Jet V) :
    let D := (polygonEuclideanJetCoefficient S z v).2
    A (D c) + J₀ (A (D (Complex.I*c))) =
      bodyTargetReadFactor S J z c A
        (polygonTubePrincipal (polygonPartnerCoordinates S d d τ σ z) (J z) v) := by
  dsimp only
  rw [bodyTargetReadFactor,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ← polygonTubePrincipal_euclideanJet_center hS hτ hσ hz hJ,
    (polygonInteriorPrincipalFactor_isInvertible hS hz hJ).inverse_apply_self,
    crSourceFactor_derivative c hJ,hA,map_add]

theorem bodyTargetWriteFactor_principal (S : SobolevData) (J : ℂ → End V) (z c : ℂ)
    (B : W →L[ℝ] V) {J₀ : End W} (hJ₀ : J₀ * J₀ = -1)
    (hB : ∀ x, J z (B x) = B (J₀ x)) (D : ℂ →L[ℝ] W) :
    polygonInteriorPrincipalFactor S J z
        (B (D c⁻¹) + J z (B (D (Complex.I*c⁻¹)))) =
      bodyTargetWriteFactor S J z c B (D 1 + J₀ (D Complex.I)) := by
  rw [bodyTargetWriteFactor,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    crSourceFactor_intertwines _ _ _ _ hB,crSourceFactor_derivative c⁻¹ hJ₀,hB,B.map_add]

/-- All three model slots are used in the read. The mismatch of the
two exact first-order rows depends solely on the original weighted value. -/
theorem bodyTargetReadFactor_row [FiniteDimensional ℝ V] (hS : S.Valid d)
    {τ σ : ℂ → ℂ} (hτ : EqOn τ id d.surface) (hσ : EqOn σ id d.surface)
    {z : ℂ} (hz : z ∈ d.surface) {J : ℂ → End V} (hJ : J z * J z = -1)
    (c : ℂ) (A A₁ A₂ : V →L[ℝ] W) (J₀ B₀ : End W) (B : End V)
    (hA : ∀ v, J₀ (A v) = A (J z v)) (v : Jet V) :
    let E := polygonEuclideanJetCoefficient S z v
    let R := bodyTargetReadFactor S J z c A
    stripCRJetCoefficient J₀ B₀
        (A E.1,A (E.2 c) + A₁ E.1,A (E.2 (Complex.I*c)) + A₂ E.1) =
      R (polygonTubePrincipal (polygonPartnerCoordinates S d d τ σ z) (J z) v + B v.1) +
      ((S.weight z)⁻¹ • (A₁ + J₀.comp A₂ + B₀.comp A) - R.comp B) v.1 := by
  dsimp only
  have hPrincipal := bodyTargetReadFactor_principal hS hτ hσ hz hJ c A J₀ hA v
  have hValue : (polygonEuclideanJetCoefficient S z v).1 = (S.weight z)⁻¹ • v.1 := rfl
  rw [stripCRJetCoefficient_apply,hValue]
  simp only [map_add,map_smul,sub_apply,smul_apply,add_apply,ContinuousLinearMap.comp_apply,smul_add]
  rw [← hPrincipal]
  abel

/-- The write principal identity evaluated on an arbitrary plain strip jet
and its exact inverse source differential. -/
theorem bodyTargetWriteFactor_sampled (hS : S.Valid d) {τ σ : ℂ → ℂ}
    (hτ : EqOn τ id d.surface) (hσ : EqOn σ id d.surface)
    {z : ℂ} (hz : z ∈ d.surface) {J : ℂ → End V} (hJ : J z * J z = -1)
    (c : ℂ) (g : ℂ →L[ℝ] (ℝ × ℝ))
    (hg : ∀ a, g a = Complex.equivRealProdCLM (a*c⁻¹))
    (B : W →L[ℝ] V) {J₀ : End W} (hJ₀ : J₀ * J₀ = -1)
    (hB : ∀ v, J z (B v) = B (J₀ v)) (v : Jet W) :
    let x : Jet V := (B v.1,B v.2.1,B v.2.2)
    polygonTubePrincipal (polygonPartnerCoordinates S d d τ σ z) (J z)
        (S.weight z • (x.1,jetDerivativeL x (g (S.first z)),jetDerivativeL x (g (S.second z)))) =
      bodyTargetWriteFactor S J z c B (v.2.1 + J₀ v.2.2) := by
  dsimp only
  let x : Jet V := (B v.1,B v.2.1,B v.2.2)
  let D : ℂ →L[ℝ] V := (jetDerivativeL x).comp g
  let D₀ : ℂ →L[ℝ] W := (jetDerivativeL v).comp Complex.equivRealProdCLM.toContinuousLinearMap
  change polygonTubePrincipal _ _ (S.weight z • (x.1,D (S.first z),D (S.second z))) = _
  rw [polygonTubePrincipal_weightedAxes_center hS hτ hσ hz hJ]
  have hD (a : ℂ) : D a = B (D₀ (a*c⁻¹)) := by
    simp only [D,D₀,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,hg,
      jetDerivativeL_apply,x,map_add,map_smul]
  have h₁ : D₀ 1 = v.2.1 := by
    simp [D₀,jetDerivativeL_apply,Complex.equivRealProdCLM_apply]
  have h₂ : D₀ Complex.I = v.2.2 := by
    simp [D₀,jetDerivativeL_apply,Complex.equivRealProdCLM_apply]
  rw [hD 1,hD Complex.I,one_mul,bodyTargetWriteFactor_principal S J z c B hJ₀ hB D₀,h₁,h₂]

/-- Inclusion of a value as a zeroth-order raw jet. -/
def bodyJetValueInclusion : V →L[ℝ] Jet V :=
  (ContinuousLinearMap.id ℝ V).prod (0 : V →L[ℝ] (V × V))

theorem bodyJetValueInclusion_apply (v : V) : bodyJetValueInclusion v = (v,0,0) := rfl

/-- When a difference vanishes on the two derivative slots, it acts by
the restriction to the zeroth slot on the entire literal raw jet. -/
theorem bodyJetDifference_eq_value (D : Jet V →L[ℝ] W)
    (hD : ∀ a b : V, D (0,a,b) = 0) (v : Jet V) :
    D v = (D.comp bodyJetValueInclusion) v.1 := by
  obtain ⟨x,a,b⟩ := v
  rw [ContinuousLinearMap.comp_apply,bodyJetValueInclusion_apply]
  have h : (x,a,b) = (x,0,0) + (0,a,b) := by simp
  conv_lhs => rw [h,map_add,hD,add_zero]

/-- The full centered native row with its actual cylindrical partner and
zeroth-order coefficient. -/
def nativeBodyJetRow (b : ℝ × ℝ) (J B : End V) : Jet V →L[ℝ] V :=
  polygonTubePrincipal b J + B.comp (ContinuousLinearMap.fst ℝ V (V × V))

theorem nativeBodyJetRow_apply (b : ℝ × ℝ) (J B : End V) (v : Jet V) :
    nativeBodyJetRow b J B v = polygonTubePrincipal b J v + B v.1 := rfl

/-- A raw first-jet insertion with the genuine inverse differential has
only a value error. The assumption gives its derivative slots when the
value is zero, so the fibre product-rule terms are retained in the error. -/
theorem bodyTargetWriteFactor_difference_eq_value (hS : S.Valid d)
    {τ σ : ℂ → ℂ} (hτ : EqOn τ id d.surface) (hσ : EqOn σ id d.surface)
    {z : ℂ} (hz : z ∈ d.surface) {J : ℂ → End V} (hJ : J z * J z = -1)
    (c : ℂ) (g : ℂ →L[ℝ] (ℝ × ℝ)) (hg : ∀ a, g a = Complex.equivRealProdCLM (a*c⁻¹))
    (B : W →L[ℝ] V) {J₀ : End W} (hJ₀ : J₀ * J₀ = -1)
    (hB : ∀ v, J z (B v) = B (J₀ v)) (B₀ : End W) (T : End V)
    (Wjet : Jet W →L[ℝ] Jet V)
    (hW : ∀ s t : W, let x : Jet V := (0,B s,B t)
      Wjet (0,s,t) = S.weight z •
        (x.1,jetDerivativeL x (g (S.first z)),jetDerivativeL x (g (S.second z)))) :
    let N := nativeBodyJetRow (polygonPartnerCoordinates S d d τ σ z) (J z) T
    let M := stripCRJetCoefficient J₀ B₀
    let R := bodyTargetWriteFactor S J z c B
    let E := N.comp Wjet - R.comp M
    ∀ v, E v = (E.comp bodyJetValueInclusion) v.1 := by
  dsimp only
  apply bodyJetDifference_eq_value
  intro s t
  have h := bodyTargetWriteFactor_sampled hS hτ hσ hz hJ c g hg B hJ₀ hB (0,s,t)
  have hRaw := hW s t
  simp only [map_zero] at hRaw h
  rw [sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    nativeBodyJetRow_apply,stripCRJetCoefficient_apply,hRaw]
  simpa only [Prod.smul_fst,smul_zero,map_zero,add_zero,sub_eq_zero] using h

end JainFirst.NativeInterface.PolygonBodyLocalization
