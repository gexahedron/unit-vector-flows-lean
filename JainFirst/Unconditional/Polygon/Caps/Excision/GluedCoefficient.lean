module

public import JainFirst.Unconditional.Polygon.Caps.Excision.RowDecomposition
public import JainFirst.Unconditional.Polygon.Caps.Excision.GaugeAlgebra
import all JainFirst.NativeInterface.V2.AffinePolygonSobolev

/-!
# The glued operator: target transports and conjugation identities (node `linear-excision`, LE-2)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, linear gluing (11.9), applied to all
ends at once as in (12.3): on the polygon part the glued operator is the literal polygon operator
conjugated by the complex trivialization `G = excisionGauge M`; on the caps it is the literal cap
operator conjugated by the constant cap gauges. The glued operator on the closed disc is
`∂̄ + B` (McDuff–Salamon, *J-holomorphic curves*, 2nd ed., Theorem C.1.10).

* `excisionGaugeInv`: the inverse of the glued gauge (`ContinuousLinearMap.inverse`), smooth on the
  surface; `excisionJ_eq_inverse`, `contDiffOn_excisionJ`, `excisionJ_mul_self`.
* `excisionRowCInv M w := −excisionJ M w ∘ Jc w`: the closed formula of the inverse of the `∂_{if}`
  coefficient (`1` off the collars, `−Ci P' T` on the collars), smooth on the surface;
  `excisionRowCInv_spec`: at every open-disc point it is the two-sided inverse of `rowC`, and
  `rowB = −rowC ∘ excisionJ`.
* `excisionTarget M w := ((−2 I conj f) w)⁻¹ • (G ∘ rowCInv)` (`f = Sₕ.first`, `w = Sₕ.weight`) and the
  cap transports `excisionCapTarget M L k w := ((2 conj f_k) w_k)⁻¹ • Ĝ_k` with the literal cap data.
* `excisionCoeffFormula M w`: the zeroth-order coefficient
  `y ↦ (−2 I conj f)⁻¹ • G (rowCInv (rowA (G⁻¹ y))) − ∂̄-part of (DG) (G⁻¹ y)`.
* **Conjugation identities** (smooth fields, open-disc points): `excision_polygon_conj`
  (`∂̄ (G ξ) + B (G ξ) = excisionTarget (row (weighted jet of ξ))`) and `excision_cap_conj`
  (`∂̄ (Ĝ_k η) = excisionCapTarget (capSymbol J_k (weighted cap jet of η))`).
* **Neck identity** `excisionTarget_neck`: on `a_k + 1 ≤ dep_k ≤ L`,
  `excisionTarget = ε_k • (excisionCapTarget ∘ T_k)` with `ε_0 = −1`, `ε_{j+1} = 1`.
* Invertibility and smoothness of the transports on the surface: `excisionTargetInv`,
  `excisionTarget_inv`, `contDiffOn_excisionTarget`, `contDiffOn_excisionTargetInv`,
  `excisionCapTargetInv`, `excisionCapTarget_inv`.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Unconditional.Polygon.Caps.Excision

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Chart
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Centre JainFirst.DiscSobolev
open AffineEndRadiiCaps
open JainFirst.Native.Slice.Block (stripFibreJetField)

/-! ### Generic facts -/

/-- A valid Sobolev datum has a nonzero first frame vector on the surface. -/
theorem first_ne_zero_of_valid {S : SobolevData} {m : ℕ} {d : Domain m} (hS : S.Valid d) {w : ℂ}
    (hw : w ∈ d.surface) : S.first w ≠ 0 := by
  intro h
  have hb := (hS.2.2.2.2.2 w hw).2.2.2
  have h1 : (fun v : ℝ × ℝ ↦ v.1 • S.first w + v.2 • S.second w) (1, 0) =
      (fun v : ℝ × ℝ ↦ v.1 • S.first w + v.2 • S.second w) (0, 0) := by
    simp [h]
  have := hb.1 h1
  simp at this

theorem weight_pos_of_valid {S : SobolevData} {m : ℕ} {d : Domain m} (hS : S.Valid d) {w : ℂ}
    (hw : w ∈ d.surface) : 0 < S.weight w :=
  (hS.2.2.2.2.2 w hw).1

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Jet" => (Fibre × Fibre × Fibre)
local notation "Point" => (ℝ × ℝ)
local notation "rk" => Fintype.card Dt
local notation "δ⋆" => selectedWeight G φ

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Rh" => harmonicAffineEndRadii d₀.val hn
local notation "Sₕ" => harmonicPolygonSobolevData d₀.val hn (selectedWeight G φ)

variable (M : SelectedLocalModel G φ a hn X d₀ x z u)

/-! ### The literal Sobolev data -/

theorem selectedSecond_eq (w : ℂ) : (Sₕ).second w = Complex.I * (Sₕ).first w := by
  rw [harmonicPolygonSobolevData_eq]
  rfl

theorem selectedFirst_ne_zero {w : ℂ} (hw : w ∈ d₀.val.surface) : (Sₕ).first w ≠ 0 :=
  first_ne_zero_of_valid (harmonicPolygonSobolevData_valid d₀.val hn (selectedWeight G φ)) hw

theorem selectedWeight_pos {w : ℂ} (hw : w ∈ d₀.val.surface) : 0 < (Sₕ).weight w :=
  weight_pos_of_valid (harmonicPolygonSobolevData_valid d₀.val hn (selectedWeight G φ)) hw

/-! ### The inverse of the glued gauge -/

/-- **The glued gauge is invertible** at every surface point. -/
theorem excisionGauge_isInvertible {w : ℂ} (hw : w ∈ d₀.val.surface) :
    (excisionGauge M w).IsInvertible := by
  have hinj := excisionGauge_injective M hw
  have hfin : Module.finrank ℝ Fibre = Module.finrank ℝ (Fin rk → ℂ) := by
    rw [finrank_fibre, finrank_complexPi]
  have hsurj : Surjective (excisionGauge M w) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
      (f := (excisionGauge M w : Fibre →ₗ[ℝ] (Fin rk → ℂ)))).1 hinj
  refine ⟨(LinearEquiv.ofBijective (excisionGauge M w : Fibre →ₗ[ℝ] (Fin rk → ℂ))
    ⟨hinj, hsurj⟩).toContinuousLinearEquiv, ?_⟩
  exact ContinuousLinearMap.ext fun v ↦ rfl

/-- The inverse of the glued gauge. -/
@[expose] def excisionGaugeInv (w : ℂ) : (Fin rk → ℂ) →L[ℝ] Fibre := (excisionGauge M w).inverse

theorem excisionGaugeInv_apply {w : ℂ} (hw : w ∈ d₀.val.surface) (v : Fibre) :
    excisionGaugeInv M w (excisionGauge M w v) = v :=
  ContinuousLinearMap.IsInvertible.inverse_apply_self (excisionGauge_isInvertible M hw) v

theorem excisionGauge_inv_apply {w : ℂ} (hw : w ∈ d₀.val.surface) (y : Fin rk → ℂ) :
    excisionGauge M w (excisionGaugeInv M w y) = y :=
  ContinuousLinearMap.IsInvertible.self_apply_inverse (excisionGauge_isInvertible M hw) y

/-- **The inverse gauge is smooth on the surface.** -/
theorem contDiffOn_excisionGaugeInv : ContDiffOn ℝ ∞ (excisionGaugeInv M) d₀.val.surface := by
  intro w hw
  obtain ⟨e, he⟩ := excisionGauge_isInvertible M hw
  have h : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (e : Fibre →L[ℝ] (Fin rk → ℂ)) :=
    contDiffAt_map_inverse e
  rw [he] at h
  exact h.comp_contDiffWithinAt w (contDiffOn_excisionGauge M w hw)

/-- Multiplication by `I` on `ℂʳ` as a real operator. -/
@[expose] def imagCLM : (Fin rk → ℂ) →L[ℝ] (Fin rk → ℂ) :=
  Complex.I • ContinuousLinearMap.id ℝ (Fin rk → ℂ)

theorem imagCLM_apply (y : Fin rk → ℂ) : imagCLM (Eg := Eg) y = Complex.I • y := rfl

/-- The glued structure is the pull-back of `I` by the glued gauge. -/
theorem excisionJ_eq_inverse {w : ℂ} (hw : w ∈ d₀.val.surface) :
    excisionJ M w = excisionGaugeInv M w ∘L imagCLM ∘L excisionGauge M w := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, imagCLM_apply,
    ← excisionGauge_complex M hw, excisionGaugeInv_apply M hw]

/-- **The glued structure is smooth on the surface.** -/
theorem contDiffOn_excisionJ : ContDiffOn ℝ ∞ (excisionJ M) d₀.val.surface := by
  have h : ContDiffOn ℝ ∞ (fun w ↦ excisionGaugeInv M w ∘L imagCLM ∘L excisionGauge M w)
      d₀.val.surface :=
    (contDiffOn_excisionGaugeInv M).clm_comp (contDiffOn_const.clm_comp (contDiffOn_excisionGauge M))
  exact h.congr fun w hw ↦ excisionJ_eq_inverse M hw

theorem excisionJ_apply_apply {w : ℂ} (hw : w ∈ d₀.val.surface) (v : Fibre) :
    excisionJ M w (excisionJ M w v) = -v := by
  have h1 := excisionGauge_complex M hw (excisionJ M w v)
  rw [excisionGauge_complex M hw v, smul_smul, Complex.I_mul_I, neg_one_smul,
    ← map_neg] at h1
  exact excisionGauge_injective M hw h1

/-! ### The inverse of the `∂_{if}` coefficient -/

/-- **The closed formula of `rowC⁻¹`**: `−excisionJ ∘ Jc` (`1` off the collars, `−Ci P' T` on them). -/
@[expose] def excisionRowCInv (w : ℂ) : Fibre →L[ℝ] Fibre :=
  -(excisionJ M w ∘L selectedBodyJ M w)

theorem contDiffOn_excisionRowCInv : ContDiffOn ℝ ∞ (excisionRowCInv M) d₀.val.surface :=
  ((contDiffOn_excisionJ M).clm_comp (selectedBody_spec M).1).neg

theorem selectedBodyJ_apply_apply {w : ℂ} (hw : w ∈ d₀.val.surface) (v : Fibre) :
    selectedBodyJ M w (selectedBodyJ M w v) = -v := by
  simpa using congrArg (fun T : Fibre →L[ℝ] Fibre ↦ T v) (selectedBodyJ_mul_self M hw)

/-- The inverse of `excisionRowCInv` on the surface: `−Jc ∘ excisionJ`. -/
@[expose] def excisionRowCInvInv (w : ℂ) : Fibre →L[ℝ] Fibre :=
  -(selectedBodyJ M w ∘L excisionJ M w)

theorem excisionRowCInv_invertible {w : ℂ} (hw : w ∈ d₀.val.surface) (v : Fibre) :
    excisionRowCInv M w (excisionRowCInvInv M w v) = v ∧
      excisionRowCInvInv M w (excisionRowCInv M w v) = v := by
  constructor
  · simp only [excisionRowCInv, excisionRowCInvInv, neg_apply,
      ContinuousLinearMap.comp_apply, map_neg, neg_neg, selectedBodyJ_apply_apply M hw,
      excisionJ_apply_apply M hw]
  · simp only [excisionRowCInv, excisionRowCInvInv, neg_apply,
      ContinuousLinearMap.comp_apply, map_neg, neg_neg, selectedBodyJ_apply_apply M hw,
      excisionJ_apply_apply M hw]

/-- The replaced `∂t` coefficient squares to `−1` on the collar. -/
theorem endPrincipal_apply_apply (k : Fin (n + 1)) {q : Point} (hq : q ∈ Floer.closedStrip)
    (hl : selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) q) (v : Fibre) :
    endPrincipal M k q (endPrincipal M k q v) = -v := by
  have h : endPrincipal M k q * endPrincipal M k q = -1 :=
    complexPath_mul_self (endJ_mul_self M k) (endFrame_isUnit M k hq hl)
  simpa using congrArg (fun T : Fibre →L[ℝ] Fibre ↦ T v) h

/-- **`excisionRowCInv` is the two-sided inverse of the literal `rowC`, and `rowB = −rowC ∘ J`** at
every open-disc point. -/
theorem excisionRowCInv_spec {w : ℂ} (hw : w ∈ openDisc) :
    (∀ v, excisionRowCInv M w (excisionRowC M w v) = v) ∧
      (∀ v, excisionRowC M w (excisionRowCInv M w v) = v) ∧
      ∀ v, excisionRowB M w v = -excisionRowC M w (excisionJ M w v) := by
  have hwS := DiscBoundaryExpansion.openDisc_subset_surface d₀.val hw
  by_cases h : ∃ k, selectedDeepDepth M k - 1 < (Rh).endDepth k w
  · obtain ⟨k, hk⟩ := h
    set q := (Rh).chartCoordinate k w with hqdef
    have hst : (selectedEndModel M k).start < (Rh).endDepth k w := by
      have := ((selectedDeep_spec M).2.2.2.2 k).1
      linarith
    have hqO := chartCoordinate_mem_openStrip M hw hst
    have hl : selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) q := by
      rw [← endDepth_eq_signed]
      exact hk
    have hqC : q ∈ Floer.closedStrip := Ioo_subset_Icc_self hqO
    have hdq := endDeep_of_collar M k hqC hl
    obtain ⟨hB, hC, -⟩ := excisionRow_deep_at M hw hst
    rw [← hqdef] at hB hC hqO
    have hP := jetPrincipal_selectedDeepSymbol M k hqO hl
    rw [hP] at hC
    have hJ := excisionJ_eq_end M hwS hk
    rw [← hqdef] at hJ
    have he := endChart_chartCoordinate M hwS hst
    rw [← hqdef] at he
    have hT := selectedEnd_T_eq M k hdq
    rw [he] at hT
    -- `Jc w = Ci ∘ T`
    have hJc : ∀ v, selectedBodyJ M w v =
        (selectedEndModel M k).Ci q ((selectedEndModel M k).T q v) := by
      intro v
      rw [hT, ContinuousLinearMap.comp_apply, ((selectedEndModel M k).C_inv q hdq _).1]
    have hCinv : ∀ v, excisionRowCInv M w v = -((selectedEndModel M k).Ci q
        (endPrincipal M k q ((selectedEndModel M k).T q v))) := by
      intro v
      simp only [excisionRowCInv, neg_apply, ContinuousLinearMap.comp_apply, hJ,
        endStructure, hJc, ((selectedEndModel M k).C_inv q hdq _).2]
    have hPP := endPrincipal_apply_apply M k hqC hl
    have hTT : ∀ v, (selectedEndModel M k).T q ((selectedEndModel M k).Ti q v) = v :=
      (selectedEndModel M k).T_Ti hdq
    have hTiT : ∀ v, (selectedEndModel M k).Ti q ((selectedEndModel M k).T q v) = v :=
      (selectedEndModel M k).T_inv q hdq
    refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
    · rw [hCinv, hC]
      simp only [ContinuousLinearMap.comp_apply, hTT, hPP, map_neg,
        ((selectedEndModel M k).C_inv q hdq _).1, neg_neg]
    · rw [hCinv, hC]
      simp only [ContinuousLinearMap.comp_apply, map_neg, ((selectedEndModel M k).C_inv q hdq _).2,
        hPP, hTiT, neg_neg]
    · rw [hB, hC, hJ]
      simp only [ContinuousLinearMap.comp_apply, endStructure,
        ((selectedEndModel M k).C_inv q hdq _).2, hPP, map_neg, neg_neg]
  · have h' : ∀ k, ¬ selectedDeepDepth M k - 1 < (Rh).endDepth k w := fun k hk ↦ h ⟨k, hk⟩
    have hle : ∀ k, (Rh).endDepth k w ≤ selectedDeepDepth M k := fun k ↦ by
      linarith [not_lt.1 (h' k)]
    obtain ⟨-, hB, hC⟩ := excisionRow_body M hwS hle
    have hJ := excisionJ_eq_body M h'
    refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
    · rw [hC]
      simp [excisionRowCInv, hJ, selectedBodyJ_apply_apply M hwS]
    · rw [hC]
      simp [excisionRowCInv, hJ, selectedBodyJ_apply_apply M hwS]
    · rw [hB, hC, hJ]
      simp

/-! ### The target transports -/

/-- **The polygon target transport**: `((−2 I conj f) w)⁻¹ • (G ∘ rowC⁻¹)` with the literal frame
`f = Sₕ.first` and weight `w = Sₕ.weight`. -/
@[expose] def excisionTarget (w : ℂ) : Fibre →L[ℝ] (Fin rk → ℂ) :=
  (((-2 * Complex.I * (starRingEnd ℂ) ((Sₕ).first w)) * ((Sₕ).weight w : ℂ))⁻¹ : ℂ) •
    (excisionGauge M w ∘L excisionRowCInv M w)

/-- The literal cap Sobolev datum of end `k` at cap depth `L`. -/
@[expose] def excisionCapData (d : NormalizedDomain n) (h : 2 ≤ n) (δ L : ℝ) (k : Fin (n + 1)) :
    SobolevData :=
  Fin.cases (motive := fun _ ↦ SobolevData)
    (outputCapSobolevData (harmonicAffineEndRadii d.val h) L δ)
    (fun j ↦ inputCapSobolevData (harmonicAffineEndRadii d.val h) j.succ L δ) k

/-- The literal cap domain of end `k`. -/
@[expose] def excisionCapDomain (d : NormalizedDomain n) (h : 2 ≤ n) (k : Fin (n + 1)) :
    PolygonDomain 0 :=
  Fin.cases (motive := fun _ ↦ PolygonDomain 0)
    (outputCapDomain d.val ((by decide : (1 : ℕ) ≤ 2).trans h)) (fun _ ↦ inputCapDomain d.val) k

theorem excisionCapData_zero (δ L : ℝ) :
    excisionCapData d₀ hn δ L 0 = outputCapSobolevData (Rh) L δ := rfl

theorem excisionCapData_succ (δ L : ℝ) (j : Fin n) :
    excisionCapData d₀ hn δ L j.succ = inputCapSobolevData (Rh) j.succ L δ := rfl

theorem excisionCapDomain_zero :
    excisionCapDomain d₀ hn 0 = outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hn) := rfl

theorem excisionCapDomain_succ (j : Fin n) : excisionCapDomain d₀ hn j.succ = inputCapDomain d₀.val :=
  rfl

theorem excisionCapData_valid (δ : ℝ) {L : ℝ} (hL : 0 ≤ L) (k : Fin (n + 1)) :
    (excisionCapData d₀ hn δ L k).Valid (excisionCapDomain d₀ hn k) := by
  cases k using Fin.cases with
  | zero => exact outputCapSobolevData_valid (Rh) hL δ
  | succ j => exact inputCapSobolevData_valid (Rh) j.succ hL δ

theorem excisionCapData_second (δ L : ℝ) (k : Fin (n + 1)) (w : ℂ) :
    (excisionCapData d₀ hn δ L k).second w = Complex.I * (excisionCapData d₀ hn δ L k).first w := by
  cases k using Fin.cases with
  | zero => exact outputCapSobolevData_second (Rh) L δ w
  | succ j => exact inputCapSobolevData_second (Rh) j.succ L δ w

/-- The open disc lies in every cap surface. -/
theorem openDisc_subset_excisionCapSurface (k : Fin (n + 1)) :
    openDisc ⊆ (excisionCapDomain d₀ hn k).surface :=
  DiscBoundaryExpansion.openDisc_subset_surface _

/-- **The cap target transport of end `k`**: `((2 conj f_k) w_k)⁻¹ • Ĝ_k` with the literal cap frame and
weight. -/
@[expose] def excisionCapTarget (L : ℝ) (k : Fin (n + 1)) (w : ℂ) : Fibre →L[ℝ] (Fin rk → ℂ) :=
  (((2 * (starRingEnd ℂ) ((excisionCapData d₀ hn (δ⋆) L k).first w)) *
      ((excisionCapData d₀ hn (δ⋆) L k).weight w : ℂ))⁻¹ : ℂ) • excisionCapGauge M k

/-! ### The zeroth-order coefficient -/

/-- **The zeroth-order coefficient of the glued operator on the polygon part**:
`y ↦ (−2 I conj f)⁻¹ • G (rowC⁻¹ (rowA (G⁻¹ y))) − conjWirtingerPartL (DG · (G⁻¹ y))`. -/
@[expose] def excisionCoeffFormula (w : ℂ) : (Fin rk → ℂ) →L[ℝ] (Fin rk → ℂ) :=
  ((-2 * Complex.I * (starRingEnd ℂ) ((Sₕ).first w))⁻¹ : ℂ) •
      (excisionGauge M w ∘L excisionRowCInv M w ∘L excisionRowA M w ∘L excisionGaugeInv M w) -
    (conjWirtingerPartL (E := Fin rk → ℂ)) ∘L (fderiv ℝ (excisionGauge M) w).flip ∘L
      excisionGaugeInv M w

/-! ### The conjugation identities -/

/-- **LE-2, polygon part: the conjugation identity.** At an open-disc point, for a field `ξ`
differentiable there, `∂̄ (G ξ) + B (G ξ) = excisionTarget (row (weighted jet of ξ))` with the literal
row of `selectedDeepOperator M` and the literal weighted jet. -/
theorem excision_polygon_conj {ξ : ℂ → Fibre} {w : ℂ} (hw : w ∈ openDisc)
    (hξ : DifferentiableAt ℝ ξ w) :
    conjWirtingerPartL (fderiv ℝ (fun y ↦ excisionGauge M y (ξ y)) w) +
        excisionCoeffFormula M w (excisionGauge M w (ξ w)) =
      excisionTarget M w (selectedDeepRow M w (weightedJet (Sₕ) d₀.val ξ w)) := by
  have hwS := DiscBoundaryExpansion.openDisc_subset_surface d₀.val hw
  have hnhds : d₀.val.surface ∈ 𝓝 w := surface_mem_nhds_of_mem_openDisc d₀.val hw
  have hGd : DifferentiableAt ℝ (excisionGauge M) w :=
    ((contDiffOn_excisionGauge M w hwS).contDiffAt hnhds).differentiableAt (by simp)
  set f := (Sₕ).first w with hf
  have hf0 : f ≠ 0 := selectedFirst_ne_zero hwS
  have hwt : 0 < (Sₕ).weight w := selectedWeight_pos hwS
  obtain ⟨hinv1, hinv2, hB⟩ := excisionRowCInv_spec M hw
  let A₂ : Fibre ≃L[ℝ] Fibre :=
    ContinuousLinearEquiv.equivOfInverse (excisionRowC M w) (excisionRowCInv M w) hinv1 hinv2
  have hconj := gauge_row_conj (excisionGauge M w) (excisionJ M w) (excisionGauge_complex M hwS)
    A₂ (excisionRowA M w) (fderiv ℝ (excisionGauge M) w) (fderiv ℝ ξ w) (ξ w) hf0
  have hprod : fderiv ℝ (fun y ↦ excisionGauge M y (ξ y)) w =
      (fderiv ℝ (excisionGauge M) w).flip (ξ w) + (excisionGauge M w).comp (fderiv ℝ ξ w) := by
    rw [fderiv_clm_apply hGd hξ]
    abel
  have hjet : weightedJet (Sₕ) d₀.val ξ w =
      (Sₕ).weight w • (ξ w, fderiv ℝ ξ w f, fderiv ℝ ξ w (Complex.I * f)) := by
    rw [weightedJet, fderivWithin_of_mem_nhds hnhds, selectedSecond_eq]
  have hrow : selectedDeepRow M w (ξ w, fderiv ℝ ξ w f, fderiv ℝ ξ w (Complex.I * f)) =
      A₂ (fderiv ℝ ξ w (Complex.I * f) - excisionJ M w (fderiv ℝ ξ w f)) + excisionRowA M w (ξ w) := by
    rw [selectedDeepRow_decomp]
    change excisionRowA M w (ξ w) + excisionRowB M w (fderiv ℝ ξ w f) +
        excisionRowC M w (fderiv ℝ ξ w (Complex.I * f)) =
      excisionRowC M w (fderiv ℝ ξ w (Complex.I * f) - excisionJ M w (fderiv ℝ ξ w f)) +
        excisionRowA M w (ξ w)
    rw [hB, map_sub]
    abel
  have hR : excisionTarget M w (selectedDeepRow M w (weightedJet (Sₕ) d₀.val ξ w)) =
      ((-2 * Complex.I * (starRingEnd ℂ) f)⁻¹ : ℂ) • excisionGauge M w
        (A₂.symm (A₂ (fderiv ℝ ξ w (Complex.I * f) - excisionJ M w (fderiv ℝ ξ w f)) +
          excisionRowA M w (ξ w))) := by
    rw [hjet, map_smul, hrow, excisionTarget, smul_apply,
      ContinuousLinearMap.comp_apply, map_smul, map_smul, ← Complex.coe_smul, smul_smul]
    have hw0 : ((Sₕ).weight w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hwt.ne'
    have hs : ((((-2 * Complex.I * (starRingEnd ℂ) f) * ((Sₕ).weight w : ℂ))⁻¹ *
        ((Sₕ).weight w : ℂ)) : ℂ) = (-2 * Complex.I * (starRingEnd ℂ) f)⁻¹ := by
      rw [mul_inv, mul_assoc, inv_mul_cancel₀ hw0, mul_one]
    rw [hs]
    rfl
  rw [hR, hconj, hprod]
  congr 1
  simp only [excisionCoeffFormula, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, excisionGaugeInv_apply M hwS]
  rfl

/-- **LE-2, cap part: the conjugation identity.** At an open-disc point, for a field `η` differentiable
there, `∂̄ (Ĝ_k η) = excisionCapTarget (capSymbol J_k (weighted cap jet of η))` with the literal cap
datum and cap domain of end `k` (no zeroth-order term: the cap gauge is constant). -/
theorem excision_cap_conj {L : ℝ} (hL : 0 ≤ L) (k : Fin (n + 1)) {η : ℂ → Fibre} {w : ℂ}
    (hw : w ∈ openDisc) (hη : DifferentiableAt ℝ η w) :
    conjWirtingerPartL (fderiv ℝ (fun y ↦ excisionCapGauge M k (η y)) w) =
      excisionCapTarget M L k w (capSymbol ((selectedEndModel M k).c.principal 0)
        (weightedJet (excisionCapData d₀ hn (δ⋆) L k) (excisionCapDomain d₀ hn k) η w)) := by
  have hS := excisionCapData_valid (d₀ := d₀) (hn := hn) (δ⋆) hL k
  have hwS : w ∈ (excisionCapDomain d₀ hn k).surface := openDisc_subset_excisionCapSurface k hw
  have hnhds : (excisionCapDomain d₀ hn k).surface ∈ 𝓝 w :=
    surface_mem_nhds_of_mem_openDisc _ hw
  set f := (excisionCapData d₀ hn (δ⋆) L k).first w with hf
  have hf0 : f ≠ 0 := first_ne_zero_of_valid hS hwS
  have hwt : 0 < (excisionCapData d₀ hn (δ⋆) L k).weight w := weight_pos_of_valid hS hwS
  have hfd : fderiv ℝ (fun y ↦ excisionCapGauge M k (η y)) w =
      (excisionCapGauge M k).comp (fderiv ℝ η w) :=
    ((excisionCapGauge M k).hasFDerivAt.comp w hη.hasFDerivAt).fderiv
  have hcap := cap_row_conj (excisionCapGauge M k) (endJ M k) (excisionCapGauge_complex M k)
    (fderiv ℝ η w) hf0
  have hjet : weightedJet (excisionCapData d₀ hn (δ⋆) L k) (excisionCapDomain d₀ hn k) η w =
      (excisionCapData d₀ hn (δ⋆) L k).weight w • (η w, fderiv ℝ η w f,
        fderiv ℝ η w (Complex.I * f)) := by
    rw [weightedJet, fderivWithin_of_mem_nhds hnhds, excisionCapData_second]
  rw [hfd, ← hcap, hjet, map_smul, capSymbol_apply, excisionCapTarget, smul_apply, map_smul,
    ← Complex.coe_smul, smul_smul]
  have hw0 : ((excisionCapData d₀ hn (δ⋆) L k).weight w : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 hwt.ne'
  have hs : (((2 * (starRingEnd ℂ) f) * ((excisionCapData d₀ hn (δ⋆) L k).weight w : ℂ))⁻¹ *
      ((excisionCapData d₀ hn (δ⋆) L k).weight w : ℂ) : ℂ) = (2 * (starRingEnd ℂ) f)⁻¹ := by
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hw0, mul_one]
  rw [hs]
  rfl

/-! ### The neck identity -/

/-- Beyond `a_k + 1` the replaced `∂t` coefficient is `J_k`. -/
theorem endPrincipal_of_ge (k : Fin (n + 1)) {q : Point}
    (ha : selectedDeepDepth M k + 1 ≤ signedStripTailLength (decide (k = 0)) q) :
    endPrincipal M k q = endJ M k := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [endPrincipal_eq, endFrame_of_ge M k ha, inverse_two_smul_endJ, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.mul_def]
  simp only [ContinuousLinearMap.comp_apply, neg_apply, smul_apply, map_neg, map_smul,
    endJ_endJ]
  rw [smul_neg, neg_neg, smul_smul]
  norm_num

/-- **The neck identity of the target transports** (from the deep identity, through the LITERAL
target frame `T_k`): on `a_k + 1 ≤ dep_k ≤ L`, `excisionTarget = ε_k • (excisionCapTarget ∘ T_k)` with
`ε_0 = −1` (the output cap reads the polygon end backwards) and `ε_{j+1} = 1`. -/
theorem excisionTarget_neck {L : ℝ} {k : Fin (n + 1)} {w : ℂ} (hw : w ∈ d₀.val.surface)
    (h1 : selectedDeepDepth M k + 1 ≤ (Rh).endDepth k w) (h2 : (Rh).endDepth k w ≤ L) :
    excisionTarget M w = (if k = 0 then (-1 : ℝ) else 1) •
      (excisionCapTarget M L k w ∘L (selectedEndModel M k).T ((Rh).chartCoordinate k w)) := by
  set q := (Rh).chartCoordinate k w with hqdef
  have hqC : q ∈ Floer.closedStrip := (Rh).chartCoordinate_mem_closedStrip k hw
  have hsign : (Rh).endDepth k w = signedStripTailLength (decide (k = 0)) q := endDepth_eq_signed k w
  have hl1 : selectedDeepDepth M k + 1 ≤ signedStripTailLength (decide (k = 0)) q := hsign ▸ h1
  have hl : selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) q := by linarith
  have hdq := endDeep_of_collar M k hqC hl
  have hst : (selectedEndModel M k).start < (Rh).endDepth k w := by
    rw [hsign]; exact start_lt_of_collar M k hl
  have hG := excisionGauge_deep M hw h1
  have hJ := excisionJ_eq_end M hw (show selectedDeepDepth M k - 1 < (Rh).endDepth k w by
    linarith)
  have he := endChart_chartCoordinate M hw hst
  have hT := selectedEnd_T_eq M k hdq
  rw [← hqdef] at hG hJ he
  rw [he] at hT
  have hJc : ∀ v, selectedBodyJ M w v =
      (selectedEndModel M k).Ci q ((selectedEndModel M k).T q v) := by
    intro v
    rw [hT, ContinuousLinearMap.comp_apply, ((selectedEndModel M k).C_inv q hdq _).1]
  have hP := endPrincipal_of_ge M k hl1
  have hGR : ∀ v, excisionGauge M w (excisionRowCInv M w v) =
      -(Complex.I • excisionCapGauge M k ((selectedEndModel M k).T q v)) := by
    intro v
    simp only [excisionRowCInv, neg_apply, ContinuousLinearMap.comp_apply, hJ, endStructure, hP,
      hJc, ((selectedEndModel M k).C_inv q hdq _).2, hG, map_neg,
      ← excisionCapGauge_complex M k]
  -- the literal data of the polygon and of the cap at `w = R.strip k q`
  have hstrip : (Rh).strip k q = w := ((Rh).chart_apply k hqC).symm.trans
    ((Rh).chart_chartCoordinate k hw)
  have hwt : 0 < (Sₕ).weight w := selectedWeight_pos hw
  have hf0 : (Sₕ).first w ≠ 0 := selectedFirst_ne_zero hw
  have hw0 : ((Sₕ).weight w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hwt.ne'
  have hc0 : (starRingEnd ℂ) ((Sₕ).first w) ≠ 0 := (map_ne_zero _).2 hf0
  have hscal : ∀ y : Fin rk → ℂ,
      ((((-2 * Complex.I * (starRingEnd ℂ) ((Sₕ).first w)) * ((Sₕ).weight w : ℂ))⁻¹ : ℂ) •
        -(Complex.I • y)) =
      ((((2 * (starRingEnd ℂ) ((Sₕ).first w)) * ((Sₕ).weight w : ℂ))⁻¹ : ℂ) • y) := by
    intro y
    rw [smul_neg, smul_smul, ← neg_smul]
    congr 1
    field_simp
  have hsep : 1 ≤ (Rh).endDepth k w := by
    linarith [selectedDeep_start_add_four_le M k (le_refl (selectedDeepDepth M k + 1)),
      (selectedEndModel M k).start_nonneg]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [excisionTarget, smul_apply, ContinuousLinearMap.comp_apply, hGR, hscal]
  cases k using Fin.cases with
  | zero =>
    have hq1 : 1 ≤ -q.1 := by
      have : signedStripTailLength (decide ((0 : Fin (n + 1)) = 0)) q = -q.1 := by
        simp [signedStripTailLength]
      linarith [hsign ▸ hsep]
    have hqL : -q.1 ≤ L := by
      have : signedStripTailLength (decide ((0 : Fin (n + 1)) = 0)) q = -q.1 := by
        simp [signedStripTailLength]
      linarith [hsign ▸ h2]
    obtain ⟨hfc, -, -, hwc⟩ := outputCapSobolevData_eq_polygon_reflect (Rh) (δ := δ⋆) hq1 hqL hqC
    rw [hstrip] at hfc hwc
    rw [ite_eq_left rfl, smul_apply, ContinuousLinearMap.comp_apply, excisionCapTarget, smul_apply,
      excisionCapData_zero, hfc, hwc, ← harmonicPolygonSobolevData_eq]
    simp only [map_neg, mul_neg, neg_mul, inv_neg, neg_smul, one_smul, neg_neg]
  | succ j =>
    have hq1 : 1 ≤ q.1 := by
      have : signedStripTailLength (decide (j.succ = 0)) q = q.1 := by
        simp [signedStripTailLength, Fin.succ_ne_zero]
      linarith [hsign ▸ hsep]
    have hqL : q.1 ≤ L := by
      have : signedStripTailLength (decide (j.succ = 0)) q = q.1 := by
        simp [signedStripTailLength, Fin.succ_ne_zero]
      linarith [hsign ▸ h2]
    obtain ⟨hfc, -, -, hwc⟩ := inputCapSobolevData_eq_polygon (Rh) j.succ (Fin.succ_ne_zero j)
      (δ := δ⋆) hq1 hqL hqC
    rw [hstrip] at hfc hwc
    rw [ite_eq_right (Fin.succ_ne_zero j), one_smul, ContinuousLinearMap.comp_apply, excisionCapTarget,
      smul_apply, excisionCapData_succ, hfc, hwc, ← harmonicPolygonSobolevData_eq]

/-! ### Invertibility and smoothness of the transports -/

/-- The scalar factor of the polygon target transport. -/
@[expose] def excisionTargetScalar (w : ℂ) : ℂ :=
  (-2 * Complex.I * (starRingEnd ℂ) ((Sₕ).first w)) * ((Sₕ).weight w : ℂ)

theorem excisionTargetScalar_ne_zero {w : ℂ} (hw : w ∈ d₀.val.surface) :
    excisionTargetScalar (G := G) (φ := φ) (d₀ := d₀) (hn := hn) w ≠ 0 := by
  have hf0 : (Sₕ).first w ≠ 0 := selectedFirst_ne_zero hw
  have hwt : 0 < (Sₕ).weight w := selectedWeight_pos hw
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    ((map_ne_zero _).2 hf0)) (Complex.ofReal_ne_zero.2 hwt.ne')

theorem contDiffOn_excisionTargetScalar :
    ContDiffOn ℝ ∞ (excisionTargetScalar (G := G) (φ := φ) (d₀ := d₀) (hn := hn)) d₀.val.surface := by
  have hS := harmonicPolygonSobolevData_valid d₀.val hn (selectedWeight G φ)
  have hc : ContDiffOn ℝ ∞ (fun w ↦ (starRingEnd ℂ) ((Sₕ).first w)) d₀.val.surface :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hS.1
  have hw : ContDiffOn ℝ ∞ (fun w ↦ (((Sₕ).weight w : ℝ) : ℂ)) d₀.val.surface :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hS.2.2.1
  exact (contDiffOn_const.mul hc).mul hw

theorem excisionTarget_eq (w : ℂ) :
    excisionTarget M w = (excisionTargetScalar (G := G) (φ := φ) (d₀ := d₀) (hn := hn) w)⁻¹ •
      (excisionGauge M w ∘L excisionRowCInv M w) := rfl

/-- **The polygon target transport is smooth on the surface.** -/
theorem contDiffOn_excisionTarget : ContDiffOn ℝ ∞ (excisionTarget M) d₀.val.surface := by
  have h1 : ContDiffOn ℝ ∞ (fun w ↦ (excisionTargetScalar (G := G) (φ := φ) (d₀ := d₀) (hn := hn) w)⁻¹)
      d₀.val.surface :=
    contDiffOn_excisionTargetScalar.inv fun w hw ↦ excisionTargetScalar_ne_zero hw
  exact (h1.smul ((contDiffOn_excisionGauge M).clm_comp (contDiffOn_excisionRowCInv M))).congr
    fun w _ ↦ excisionTarget_eq M w

/-- The inverse of the polygon target transport: `rowC ∘ G⁻¹ ∘ (s •)`. -/
@[expose] def excisionTargetInv (w : ℂ) : (Fin rk → ℂ) →L[ℝ] Fibre :=
  excisionRowCInvInv M w ∘L excisionGaugeInv M w ∘L
    (excisionTargetScalar (G := G) (φ := φ) (d₀ := d₀) (hn := hn) w •
      ContinuousLinearMap.id ℝ (Fin rk → ℂ))

/-- **The polygon target transport is invertible on the surface.** -/
theorem excisionTarget_inv {w : ℂ} (hw : w ∈ d₀.val.surface) :
    (∀ v, excisionTargetInv M w (excisionTarget M w v) = v) ∧
      ∀ y, excisionTarget M w (excisionTargetInv M w y) = y := by
  have hs := excisionTargetScalar_ne_zero (G := G) (φ := φ) (d₀ := d₀) (hn := hn) hw
  constructor
  · intro v
    rw [excisionTarget_eq]
    simp only [excisionTargetInv, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_smul, mul_inv_cancel₀ hs, one_smul,
      excisionGaugeInv_apply M hw, (excisionRowCInv_invertible M hw v).2]
  · intro y
    rw [excisionTarget_eq]
    simp only [excisionTargetInv, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, (excisionRowCInv_invertible M hw _).1,
      excisionGauge_inv_apply M hw, smul_smul, inv_mul_cancel₀ hs, one_smul]

theorem contDiffOn_excisionTargetInv : ContDiffOn ℝ ∞ (excisionTargetInv M) d₀.val.surface := by
  have hR : ContDiffOn ℝ ∞ (excisionRowCInvInv M) d₀.val.surface :=
    ((selectedBody_spec M).1.clm_comp (contDiffOn_excisionJ M)).neg
  exact hR.clm_comp ((contDiffOn_excisionGaugeInv M).clm_comp
    (contDiffOn_excisionTargetScalar.smul contDiffOn_const))

/-- The cap gauge is invertible. -/
theorem excisionCapGauge_isInvertible (k : Fin (n + 1)) : (excisionCapGauge M k).IsInvertible := by
  have hinj := excisionCapGauge_injective M k
  have hfin : Module.finrank ℝ Fibre = Module.finrank ℝ (Fin rk → ℂ) := by
    rw [finrank_fibre, finrank_complexPi]
  have hsurj : Surjective (excisionCapGauge M k) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
      (f := (excisionCapGauge M k : Fibre →ₗ[ℝ] (Fin rk → ℂ)))).1 hinj
  refine ⟨(LinearEquiv.ofBijective (excisionCapGauge M k : Fibre →ₗ[ℝ] (Fin rk → ℂ))
    ⟨hinj, hsurj⟩).toContinuousLinearEquiv, ?_⟩
  exact ContinuousLinearMap.ext fun v ↦ rfl

/-- The scalar factor of the cap target transport of end `k`. -/
@[expose] def excisionCapScalar (L : ℝ) (k : Fin (n + 1)) (w : ℂ) : ℂ :=
  (2 * (starRingEnd ℂ) ((excisionCapData d₀ hn (δ⋆) L k).first w)) *
    ((excisionCapData d₀ hn (δ⋆) L k).weight w : ℂ)

theorem excisionCapScalar_ne_zero {L : ℝ} (hL : 0 ≤ L) (k : Fin (n + 1)) {w : ℂ}
    (hw : w ∈ (excisionCapDomain d₀ hn k).surface) :
    excisionCapScalar (G := G) (φ := φ) (d₀ := d₀) (hn := hn) L k w ≠ 0 := by
  have hS := excisionCapData_valid (d₀ := d₀) (hn := hn) (δ⋆) hL k
  exact mul_ne_zero (mul_ne_zero two_ne_zero ((map_ne_zero _).2 (first_ne_zero_of_valid hS hw)))
    (Complex.ofReal_ne_zero.2 (weight_pos_of_valid hS hw).ne')

theorem excisionCapTarget_eq (L : ℝ) (k : Fin (n + 1)) (w : ℂ) :
    excisionCapTarget M L k w =
      (excisionCapScalar (G := G) (φ := φ) (d₀ := d₀) (hn := hn) L k w)⁻¹ • excisionCapGauge M k :=
  rfl

/-- The inverse of the cap target transport: `Ĝ_k⁻¹ ∘ (s_k •)`. -/
@[expose] def excisionCapTargetInv (L : ℝ) (k : Fin (n + 1)) (w : ℂ) : (Fin rk → ℂ) →L[ℝ] Fibre :=
  (excisionCapGauge M k).inverse ∘L
    (excisionCapScalar (G := G) (φ := φ) (d₀ := d₀) (hn := hn) L k w •
      ContinuousLinearMap.id ℝ (Fin rk → ℂ))

/-- **The cap target transport is invertible on the cap surface.** -/
theorem excisionCapTarget_inv {L : ℝ} (hL : 0 ≤ L) (k : Fin (n + 1)) {w : ℂ}
    (hw : w ∈ (excisionCapDomain d₀ hn k).surface) :
    (∀ v, excisionCapTargetInv M L k w (excisionCapTarget M L k w v) = v) ∧
      ∀ y, excisionCapTarget M L k w (excisionCapTargetInv M L k w y) = y := by
  have hs := excisionCapScalar_ne_zero (G := G) (φ := φ) (d₀ := d₀) (hn := hn) hL k hw
  have hG := excisionCapGauge_isInvertible M k
  constructor
  · intro v
    rw [excisionCapTarget_eq]
    simp only [excisionCapTargetInv, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_smul, mul_inv_cancel₀ hs, one_smul,
      ContinuousLinearMap.IsInvertible.inverse_apply_self hG]
  · intro y
    rw [excisionCapTarget_eq]
    simp only [excisionCapTargetInv, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.IsInvertible.self_apply_inverse hG,
      smul_smul, inv_mul_cancel₀ hs, one_smul]

theorem contDiffOn_excisionCapScalar {L : ℝ} (hL : 0 ≤ L) (k : Fin (n + 1)) :
    ContDiffOn ℝ ∞ (excisionCapScalar (G := G) (φ := φ) (d₀ := d₀) (hn := hn) L k)
      (excisionCapDomain d₀ hn k).surface := by
  have hS := excisionCapData_valid (d₀ := d₀) (hn := hn) (δ⋆) hL k
  have hc : ContDiffOn ℝ ∞ (fun w ↦ (starRingEnd ℂ) ((excisionCapData d₀ hn (δ⋆) L k).first w))
      (excisionCapDomain d₀ hn k).surface :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hS.1
  have hw : ContDiffOn ℝ ∞ (fun w ↦ (((excisionCapData d₀ hn (δ⋆) L k).weight w : ℝ) : ℂ))
      (excisionCapDomain d₀ hn k).surface :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hS.2.2.1
  exact (contDiffOn_const.mul hc).mul hw

/-- **The cap target transports are smooth on the cap surface** (through the filled puncture). -/
theorem contDiffOn_excisionCapTarget {L : ℝ} (hL : 0 ≤ L) (k : Fin (n + 1)) :
    ContDiffOn ℝ ∞ (excisionCapTarget M L k) (excisionCapDomain d₀ hn k).surface := by
  have h1 := (contDiffOn_excisionCapScalar (G := G) (φ := φ) (d₀ := d₀) (hn := hn) hL k).inv
    fun w hw ↦ excisionCapScalar_ne_zero hL k hw
  exact (h1.smul contDiffOn_const).congr fun w _ ↦ excisionCapTarget_eq M L k w

theorem contDiffOn_excisionCapTargetInv {L : ℝ} (hL : 0 ≤ L) (k : Fin (n + 1)) :
    ContDiffOn ℝ ∞ (excisionCapTargetInv M L k) (excisionCapDomain d₀ hn k).surface :=
  contDiffOn_const.clm_comp ((contDiffOn_excisionCapScalar hL k).smul contDiffOn_const)

/-- **The neck identity in inverse form**: on `a_k + 1 ≤ dep_k ≤ L`,
`excisionCapTarget⁻¹ ∘ excisionTarget = ε_k • T_k` (`ε_0 = −1`, `ε_{j+1} = 1`). -/
theorem excisionCapTargetInv_excisionTarget {L : ℝ} (hL : 0 ≤ L) {k : Fin (n + 1)} {w : ℂ}
    (hw : w ∈ d₀.val.surface) (h1 : selectedDeepDepth M k + 1 ≤ (Rh).endDepth k w)
    (h2 : (Rh).endDepth k w ≤ L) (v : Fibre) :
    excisionCapTargetInv M L k w (excisionTarget M w v) =
      (if k = 0 then (-1 : ℝ) else 1) • (selectedEndModel M k).T ((Rh).chartCoordinate k w) v := by
  have hwc : w ∈ (excisionCapDomain d₀ hn k).surface := by
    cases k using Fin.cases with
    | zero =>
      rw [excisionCapDomain_zero, outputCapDomain, mem_capDomain_surface]
      exact ⟨hw.1, fun h ↦ hw.2 ⟨_, h.symm⟩⟩
    | succ j =>
      rw [excisionCapDomain_succ, inputCapDomain, mem_capDomain_surface]
      exact ⟨hw.1, fun h ↦ hw.2 ⟨0, h.symm⟩⟩
  rw [excisionTarget_neck M hw h1 h2, smul_apply, ContinuousLinearMap.comp_apply, ← map_smul]
  exact (excisionCapTarget_inv M hL k hwc).1 _

end JainFirst.Unconditional.Polygon.Caps.Excision
