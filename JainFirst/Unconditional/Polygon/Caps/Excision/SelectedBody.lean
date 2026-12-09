module

public import JainFirst.Unconditional.Polygon.Caps.SelectedCapNeck
public import JainFirst.Unconditional.Polygon.Capping.TameGauge
public import JainFirst.Unconditional.Polygon.Caps.CapOperator
public import JainFirst.Unconditional.Polygon.Caps.Excision.GaugeAlgebra
import all JainFirst.NativeInterface.V2.AffinePolygonSobolev

/-!
# The body row and the body gauge of the selected centre (node `linear-excision`)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c (11.9): the glued operator is the
conjugate of the pieces through a complex trivialization; McDuff–Salamon, *J-holomorphic curves*,
Theorem C.1.10, is stated for the trivialized operator `∂̄ + B`. On the body of the selected polygon
the literal row of `selectedDeepOperator M` is the native body row `c − Jc b + Bc a` (`selectedReplacementRow_body`,
export (E1) of Lemma 2), with `Jc` compatible with the CONSTANT model form, so the tame gauge
`G_P = A_ref ∘ (Jc + J_ref)⁻¹` (`Capping.tame_gauge`) trivializes it on the whole punctured surface.

* `selectedBodyACS`, `selectedBodyJ`, `selectedBodyB`, `selectedBody_spec`: the chosen body data.
* `selectedReplacementRow_apply`: `selectedReplacementRow M w (a, b, c) = c − Jc w b + Bc w a` on the surface.
* `selectedBodyJ_mul_self`, `selectedBodyJ_tame`.
* `selectedRefJ`, `selectedRefEquiv`, `selectedBodyGauge`, `selectedBodyGauge_spec`: the body gauge,
  smooth and invertible on the surface, with `G_P ∘ Jc = I • G_P`.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Unconditional.Polygon.Caps.Excision

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Chart
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps
open JainFirst.Native.Slice.Block (stripFibreJetField)

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Jet" => (Fibre × Fibre × Fibre)
local notation "rk" => Fintype.card Dt

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Sₕ" => harmonicPolygonSobolevData d₀.val hn (selectedWeight G φ)
local notation "ω_u" => GraphPolygonReferenceField.modelSymplecticForm u.toFun

variable (M : SelectedLocalModel G φ a hn X d₀ x z u)

/-! ### The body data -/

/-- The almost complex structures of the body row of the selected centre. -/
@[expose] def selectedBodyACS : ℂ → AlmostComplexStructure Fibre :=
  Classical.choose (selectedReplacementRow_body M)

/-- The body complex structure `Jc` (the `∂_f` coefficient of the body row is `−Jc`). -/
@[expose] def selectedBodyJ : ℂ → Fibre →L[ℝ] Fibre :=
  Classical.choose (Classical.choose_spec (selectedReplacementRow_body M))

/-- The body zeroth-order coefficient `Bc`. -/
@[expose] def selectedBodyB : ℂ → Fibre →L[ℝ] Fibre :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (selectedReplacementRow_body M)))

theorem selectedBody_spec :
    ContDiffOn ℝ ∞ (selectedBodyJ M) d₀.val.surface ∧
      ContDiffOn ℝ ∞ (selectedBodyB M) d₀.val.surface ∧
      (∀ w, (ω_u).Compatible (selectedBodyACS M w)) ∧
      EqOn (fun w ↦ (selectedBodyACS M w).toLinearMap.toContinuousLinearMap) (selectedBodyJ M)
        d₀.val.surface ∧
      selectedReplacementRow M = fun w ↦ PolygonBodyLocalization.nativeBodyJetRow
        (polygonPartnerCoordinates (Sₕ) d₀.val d₀.val
          ((harmonicNormalizedSource hn d₀).discTransport (harmonicNormalizedSourceCenter hn d₀))
          ((harmonicNormalizedSource hn d₀).discTransportInverse
            (harmonicNormalizedSourceCenter hn d₀)) w) (selectedBodyJ M w) (selectedBodyB M w) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (selectedReplacementRow_body M)))

set_option linter.unusedSectionVars false in
include M in
/-- The partner coordinates of the selected polygon are `(0, 1)` on the surface. -/
theorem selected_partner_eq {w : ℂ} (hw : w ∈ d₀.val.surface) :
    polygonPartnerCoordinates (Sₕ) d₀.val d₀.val
      ((harmonicNormalizedSource hn d₀).discTransport (harmonicNormalizedSourceCenter hn d₀))
      ((harmonicNormalizedSource hn d₀).discTransportInverse
        (harmonicNormalizedSourceCenter hn d₀)) w = (0, 1) := by
  have hτ := harmonicNormalizedSource_center_id hn d₀
  have hR := harmonicNormalizedSource_transport_realized hn d₀
    (harmonicNormalizedSource_center_mem hn d₀)
  have hσ : EqOn ((harmonicNormalizedSource hn d₀).discTransportInverse
      (harmonicNormalizedSourceCenter hn d₀)) id d₀.val.surface := by
    intro w hw
    have h1 := hR.2.1 hw
    rw [hτ hw] at h1
    exact h1
  refine polygonPartnerCoordinates_eq_of_conformal (selectedHarmonicSobolev (X := X)).1
    (fun z ↦ ?_) hτ hσ hw
  rw [harmonicPolygonSobolevData_eq]
  rfl

/-- **The body row** of the selected centre on the surface: `c − Jc b + Bc a`. -/
theorem selectedReplacementRow_apply {w : ℂ} (hw : w ∈ d₀.val.surface) (j : Jet) :
    selectedReplacementRow M w j = j.2.2 - selectedBodyJ M w j.2.1 + selectedBodyB M w j.1 := by
  rw [(selectedBody_spec M).2.2.2.2]
  dsimp only
  rw [selected_partner_eq M hw, PolygonBodyLocalization.nativeBodyJetRow_apply,
    polygonTubePrincipal_apply]
  simp only [zero_smul, one_smul]
  abel

theorem selectedBodyJ_eq {w : ℂ} (hw : w ∈ d₀.val.surface) :
    selectedBodyJ M w = (selectedBodyACS M w).toLinearMap.toContinuousLinearMap :=
  ((selectedBody_spec M).2.2.2.1 hw).symm

theorem selectedBodyJ_mul_self {w : ℂ} (hw : w ∈ d₀.val.surface) :
    selectedBodyJ M w * selectedBodyJ M w = -1 := by
  rw [selectedBodyJ_eq M hw]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp

theorem selectedBodyJ_tame {w : ℂ} (hw : w ∈ d₀.val.surface) {v : Fibre} (hv : v ≠ 0) :
    0 < (ω_u).toBilinForm v (selectedBodyJ M w v) := by
  rw [selectedBodyJ_eq M hw]
  exact ((selectedBody_spec M).2.2.1 w).tames v hv

theorem selectedBodyJ_tame_nonneg {w : ℂ} (hw : w ∈ d₀.val.surface) (v : Fibre) :
    0 ≤ (ω_u).toBilinForm v (selectedBodyJ M w v) := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (selectedBodyJ_tame M hw hv).le

/-! ### The body gauge -/

/-- The reference complex structure: the body structure at the centre of the disc. -/
@[expose] def selectedRefJ : Fibre →L[ℝ] Fibre := selectedBodyJ M 0

theorem zero_mem_surface : (0 : ℂ) ∈ d₀.val.surface :=
  DiscBoundaryExpansion.openDisc_subset_surface d₀.val (mem_ball_self one_pos)

theorem finrank_fibre : Module.finrank ℝ Fibre = 2 * rk := by
  rw [Module.finrank_pi_fintype]
  simp [finrank_euclideanSpace, mul_comm]

/-- A complex-linear identification of `(Fibre, J_ref)` with `ℂʳ`. -/
@[expose] def selectedRefEquiv : Fibre ≃L[ℝ] (Fin rk → ℂ) :=
  Classical.choose (exists_complexEquiv (selectedRefJ M)
    (selectedBodyJ_mul_self M (zero_mem_surface (d₀ := d₀))) finrank_fibre)

theorem selectedRefEquiv_spec (v : Fibre) :
    selectedRefEquiv M (selectedRefJ M v) = Complex.I • selectedRefEquiv M v :=
  Classical.choose_spec (exists_complexEquiv (selectedRefJ M)
    (selectedBodyJ_mul_self M (zero_mem_surface (d₀ := d₀))) finrank_fibre) v

/-- **The body gauge** `G_P w = A_ref ∘ (Jc w + J_ref)⁻¹`. -/
@[expose] def selectedBodyGauge (w : ℂ) : Fibre →L[ℝ] (Fin rk → ℂ) :=
  (selectedRefEquiv M : Fibre →L[ℝ] (Fin rk → ℂ)).comp
    (Ring.inverse (selectedBodyJ M w + selectedRefJ M))

theorem selectedBody_isUnit {w : ℂ} (hw : w ∈ d₀.val.surface) :
    IsUnit (selectedBodyJ M w + selectedRefJ M) ∧
      selectedBodyJ M w * (selectedBodyJ M w + selectedRefJ M) =
        (selectedBodyJ M w + selectedRefJ M) * selectedRefJ M :=
  tame_gauge (ω_u).toBilinForm (selectedBodyJ_mul_self M hw)
    (selectedBodyJ_mul_self M (zero_mem_surface (d₀ := d₀)))
    (selectedBodyJ_tame_nonneg M hw) (fun _ hv ↦ selectedBodyJ_tame M (zero_mem_surface (d₀ := d₀)) hv)

/-- **The body gauge intertwines `Jc` with `I`.** -/
theorem selectedBodyGauge_complex {w : ℂ} (hw : w ∈ d₀.val.surface) (v : Fibre) :
    selectedBodyGauge M w (selectedBodyJ M w v) = Complex.I • selectedBodyGauge M w v := by
  obtain ⟨hu, hcomm⟩ := selectedBody_isUnit M hw
  set Φ := selectedBodyJ M w + selectedRefJ M with hΦ
  have h1 : Ring.inverse Φ * Φ = 1 := Ring.inverse_mul_cancel _ hu
  have h2 : Φ * Ring.inverse Φ = 1 := Ring.mul_inverse_cancel _ hu
  have hinv : Ring.inverse Φ * selectedBodyJ M w = selectedRefJ M * Ring.inverse Φ := by
    calc Ring.inverse Φ * selectedBodyJ M w
        = Ring.inverse Φ * selectedBodyJ M w * (Φ * Ring.inverse Φ) := by rw [h2, mul_one]
      _ = Ring.inverse Φ * (selectedBodyJ M w * Φ) * Ring.inverse Φ := by
          simp only [mul_assoc]
      _ = Ring.inverse Φ * (Φ * selectedRefJ M) * Ring.inverse Φ := by rw [hcomm]
      _ = selectedRefJ M * Ring.inverse Φ := by simp only [← mul_assoc, h1, one_mul]
  have h : Ring.inverse Φ (selectedBodyJ M w v) = selectedRefJ M (Ring.inverse Φ v) :=
    congrArg (fun T : Fibre →L[ℝ] Fibre ↦ T v) hinv
  change selectedRefEquiv M (Ring.inverse Φ (selectedBodyJ M w v)) =
    Complex.I • selectedRefEquiv M (Ring.inverse Φ v)
  rw [h]
  exact selectedRefEquiv_spec M _

/-- The body gauge is smooth on the surface. -/
theorem contDiffOn_selectedBodyGauge :
    ContDiffOn ℝ ∞ (selectedBodyGauge M) d₀.val.surface := by
  have hsum : ContDiffOn ℝ ∞ (fun w ↦ selectedBodyJ M w + selectedRefJ M) d₀.val.surface :=
    (selectedBody_spec M).1.add contDiffOn_const
  have hinv : ContDiffOn ℝ ∞ (fun w ↦ Ring.inverse (selectedBodyJ M w + selectedRefJ M))
      d₀.val.surface := by
    intro w hw
    obtain ⟨hu, -⟩ := selectedBody_isUnit M hw
    have h : ContDiffAt ℝ ∞ Ring.inverse ((hu.unit : (Fibre →L[ℝ] Fibre)ˣ) : Fibre →L[ℝ] Fibre) :=
      contDiffAt_ringInverse ℝ _
    rw [IsUnit.unit_spec] at h
    exact h.comp_contDiffWithinAt w (hsum w hw)
  exact contDiffOn_const.clm_comp hinv

/-- The body gauge is invertible on the surface. -/
theorem selectedBodyGauge_injective {w : ℂ} (hw : w ∈ d₀.val.surface) :
    Function.Injective (selectedBodyGauge M w) := by
  obtain ⟨hu, -⟩ := selectedBody_isUnit M hw
  have h2 : (selectedBodyJ M w + selectedRefJ M) * Ring.inverse (selectedBodyJ M w + selectedRefJ M)
      = 1 := Ring.mul_inverse_cancel _ hu
  intro v₁ v₂ h
  have h' := (selectedRefEquiv M).injective h
  have := congrArg (fun y ↦ (selectedBodyJ M w + selectedRefJ M) y) h'
  have e1 := congrArg (fun T : Fibre →L[ℝ] Fibre ↦ T v₁) h2
  have e2 := congrArg (fun T : Fibre →L[ℝ] Fibre ↦ T v₂) h2
  change (selectedBodyJ M w + selectedRefJ M) (Ring.inverse (selectedBodyJ M w + selectedRefJ M) v₁)
    = v₁ at e1
  change (selectedBodyJ M w + selectedRefJ M) (Ring.inverse (selectedBodyJ M w + selectedRefJ M) v₂)
    = v₂ at e2
  rw [← e1, ← e2]
  exact this

/-- The inverse of the body gauge, `(Jc w + J_ref) ∘ A_ref⁻¹`. -/
@[expose] def selectedBodyGaugeInv (w : ℂ) : (Fin rk → ℂ) →L[ℝ] Fibre :=
  (selectedBodyJ M w + selectedRefJ M) ∘L
    ((selectedRefEquiv M).symm : (Fin rk → ℂ) →L[ℝ] Fibre)

theorem selectedBodyGauge_inv {w : ℂ} (hw : w ∈ d₀.val.surface) (y : Fin rk → ℂ) :
    selectedBodyGauge M w (selectedBodyGaugeInv M w y) = y := by
  obtain ⟨hu, -⟩ := selectedBody_isUnit M hw
  have h1 : Ring.inverse (selectedBodyJ M w + selectedRefJ M) * (selectedBodyJ M w + selectedRefJ M)
      = 1 := Ring.inverse_mul_cancel _ hu
  change selectedRefEquiv M ((Ring.inverse (selectedBodyJ M w + selectedRefJ M) *
    (selectedBodyJ M w + selectedRefJ M)) ((selectedRefEquiv M).symm y)) = y
  rw [h1]
  exact (selectedRefEquiv M).apply_symm_apply y

theorem selectedBodyGaugeInv_apply {w : ℂ} (hw : w ∈ d₀.val.surface) (v : Fibre) :
    selectedBodyGaugeInv M w (selectedBodyGauge M w v) = v := by
  obtain ⟨hu, -⟩ := selectedBody_isUnit M hw
  have h2 : (selectedBodyJ M w + selectedRefJ M) * Ring.inverse (selectedBodyJ M w + selectedRefJ M)
      = 1 := Ring.mul_inverse_cancel _ hu
  change (selectedBodyJ M w + selectedRefJ M) ((selectedRefEquiv M).symm (selectedRefEquiv M
    (Ring.inverse (selectedBodyJ M w + selectedRefJ M) v))) = v
  rw [(selectedRefEquiv M).symm_apply_apply]
  exact congrArg (fun T : Fibre →L[ℝ] Fibre ↦ T v) h2

/-- The inverse body gauge turns `I` into `Jc`. -/
theorem selectedBodyGaugeInv_complex {w : ℂ} (hw : w ∈ d₀.val.surface) (y : Fin rk → ℂ) :
    selectedBodyGaugeInv M w (Complex.I • y) = selectedBodyJ M w (selectedBodyGaugeInv M w y) := by
  have h := selectedBodyGauge_complex M hw (selectedBodyGaugeInv M w y)
  rw [selectedBodyGauge_inv M hw] at h
  rw [← h, selectedBodyGaugeInv_apply M hw]

theorem contDiffOn_selectedBodyGaugeInv :
    ContDiffOn ℝ ∞ (selectedBodyGaugeInv M) d₀.val.surface :=
  ((selectedBody_spec M).1.add contDiffOn_const).clm_comp contDiffOn_const

end JainFirst.Unconditional.Polygon.Caps.Excision
