module

public import JainFirst.Unconditional.Polygon.Caps.Excision.GluedCoefficient

/-!
# The zeroth-order coefficient vanishes on the necks (node `linear-excision`, LE-2)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c (11.9): beyond the replacement depth
the literal deep operator is the constant model `∂_s + J_k ∂_t` in the source frame `C_k` and the
LITERAL target frame `T_k` (the deep identity of `selectedDeep_spec`), and the glued gauge is the
constant cap gauge read in the source frame, `G = Ĝ_k ∘ C_k` (`excisionGauge_deep`). Hence the
conjugated operator has no zeroth-order term there:

* `excisionCoeffFormula_eq_zero_of_neck`: `excisionCoeffFormula M w = 0` at every open-disc point
  with `a_k + 1 < dep_k w`.

The proof reads the derivative of `G = Ĝ_k ∘ C_k ∘ Γ_k` through the chart: the literal frame
`Sₕ.first`/`Sₕ.second` is `∂_s`/`∂_t` of the end chart (`CylindricalOnEnds`), and `Γ_k` inverts the
end chart (`fderiv_chartCoordinate_first`, `fderiv_chartCoordinate_second`).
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
open JainFirst.Native.Slice.Block (stripFibreJetField)

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "rk" => Fintype.card Dt
local notation "J₀" => potentialProductStructure Dt
local notation "P⋆" => selectedPair G φ
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)
local notation "Kd" => FloerGeometry.polygonData (Base) n X d₀.val
local notation "Rh" => harmonicAffineEndRadii d₀.val hn
local notation "Sₕ" => harmonicPolygonSobolevData d₀.val hn (selectedWeight G φ)

variable (M : SelectedLocalModel G φ a hn X d₀ x z u)

/-- **The inverse chart reads the literal frame as the strip frame**: at an open point `q` of the deep
part of end `k`, `DΓ_k (Sₕ.first) = (1, 0)` and `DΓ_k (Sₕ.second) = (0, 1)` at `e_k q`. -/
theorem fderiv_chartCoordinate_frame {k : Fin (n + 1)} {q : Point} (hq : q ∈ openStrip)
    (hl : (selectedEndModel M k).start < signedStripTailLength (decide (k = 0)) q) :
    fderiv ℝ ((Rh).chartCoordinate k) (((Kd).endChart k).toFun q)
        ((Sₕ).first (((Kd).endChart k).toFun q)) = (1, 0) ∧
      fderiv ℝ ((Rh).chartCoordinate k) (((Kd).endChart k).toFun q)
        ((Sₕ).second (((Kd).endChart k).toFun q)) = (0, 1) := by
  have hqI : q ∈ interior (endHalfStrip (decide (k = 0))) := mem_endInterior_of_deep M k hq hl
  have hcyl := (selectedHarmonicSobolev (X := X) (d₀ := d₀) (hn := hn) (G := G) (φ := φ)).2 k q hqI
  obtain ⟨h1, h2, -, -⟩ := hcyl
  set e := ((Kd).endChart k).toFun with he
  have hH : endHalfStrip (decide (k = 0)) ∈ 𝓝 q := mem_interior_iff_mem_nhds.1 hqI
  have hed : DifferentiableAt ℝ e q :=
    ((((Kd).endChart k).smooth q (interior_subset hqI)).contDiffAt hH).differentiableAt (by simp)
  have heS : e q ∈ d₀.val.surface := ((Kd).endChart k).mapsTo_surface (interior_subset hqI)
  have hΓd : DifferentiableAt ℝ ((Rh).chartCoordinate k) (e q) :=
    ((Rh).chartCoordinate_contDiffAt k heS).differentiableAt (by simp)
  have hev : (fun p ↦ (Rh).chartCoordinate k (e p)) =ᶠ[𝓝 q] id := by
    filter_upwards [hH] with p hp
    rw [he, (selectedEndModel M k).end_eq hp]
    exact (Rh).chartCoordinate_chart k hp.2
  have hid : (fderiv ℝ ((Rh).chartCoordinate k) (e q)).comp (fderiv ℝ e q) =
      ContinuousLinearMap.id ℝ Point := by
    rw [← fderiv_comp q hΓd hed]
    exact (hev.fderiv_eq).trans fderiv_id
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact congrArg (fun T : Point →L[ℝ] Point ↦ T (1, 0)) hid
  · rw [h2]
    exact congrArg (fun T : Point →L[ℝ] Point ↦ T (0, 1)) hid

/-- **The zeroth-order coefficient vanishes on the necks**: at every open-disc point beyond depth
`a_k + 1` of end `k`. -/
theorem excisionCoeffFormula_eq_zero_of_neck {k : Fin (n + 1)} {w : ℂ} (hw : w ∈ openDisc)
    (hk : selectedDeepDepth M k + 1 < (Rh).endDepth k w) : excisionCoeffFormula M w = 0 := by
  have hwS := DiscBoundaryExpansion.openDisc_subset_surface d₀.val hw
  set q := (Rh).chartCoordinate k w with hqdef
  have hsign : (Rh).endDepth k w = signedStripTailLength (decide (k = 0)) q := endDepth_eq_signed k w
  have hl1 : selectedDeepDepth M k + 1 < signedStripTailLength (decide (k = 0)) q := hsign ▸ hk
  have hlc : selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) q := by linarith
  have hst' : (selectedEndModel M k).start < signedStripTailLength (decide (k = 0)) q :=
    start_lt_of_collar M k hlc
  have hst : (selectedEndModel M k).start < (Rh).endDepth k w := hsign ▸ hst'
  have hqO : q ∈ openStrip := chartCoordinate_mem_openStrip M hw hst
  have hqC : q ∈ Floer.closedStrip := Ioo_subset_Icc_self hqO
  have hdq : q ∈ endDeep (decide (k = 0)) (selectedEndModel M k).start := ⟨hst', hqC⟩
  have he : ((Kd).endChart k).toFun q = w := endChart_chartCoordinate M hwS hst
  -- the gauge near `w`
  have hcont : ContinuousOn ((Rh).endDepth k) openDisc := fun y hy ↦
    ((Rh).endDepth_contDiffAt k (DiscBoundaryExpansion.openDisc_subset_surface d₀.val hy)
      ).continuousAt.continuousWithinAt
  have hN : IsOpen (openDisc ∩ (Rh).endDepth k ⁻¹' Ioi (selectedDeepDepth M k + 1)) :=
    hcont.isOpen_inter_preimage isOpen_ball isOpen_Ioi
  have hloc : excisionGauge M =ᶠ[𝓝 w] fun y ↦
      excisionCapGauge M k ∘L (selectedEndModel M k).C ((Rh).chartCoordinate k y) := by
    filter_upwards [hN.mem_nhds ⟨hw, hk⟩] with y hy
    exact excisionGauge_deep M (DiscBoundaryExpansion.openDisc_subset_surface d₀.val hy.1)
      (le_of_lt hy.2)
  -- derivatives
  have hdeepN : {p : Point | p ∈ openStrip ∧ (selectedEndModel M k).start <
      signedStripTailLength (decide (k = 0)) p} ∈ 𝓝 q :=
    (isOpen_openStrip'.inter (isOpen_depth_gt k _)).mem_nhds ⟨hqO, hst'⟩
  have hCd : DifferentiableAt ℝ (selectedEndModel M k).C q :=
    (((selectedEndModel M k).C_smooth q hdq).contDiffAt
      (mem_of_superset hdeepN fun p hp ↦ ⟨hp.2, Ioo_subset_Icc_self hp.1⟩)).differentiableAt
      (by simp)
  have hΓd : DifferentiableAt ℝ ((Rh).chartCoordinate k) w :=
    ((Rh).chartCoordinate_contDiffAt k hwS).differentiableAt (by simp)
  have hCΓ : HasFDerivAt (fun y ↦ (selectedEndModel M k).C ((Rh).chartCoordinate k y))
      ((fderiv ℝ (selectedEndModel M k).C q).comp (fderiv ℝ ((Rh).chartCoordinate k) w)) w :=
    hCd.hasFDerivAt.comp w hΓd.hasFDerivAt
  have hGC : HasFDerivAt (fun y ↦ excisionCapGauge M k ∘L
      (selectedEndModel M k).C ((Rh).chartCoordinate k y))
      ((ContinuousLinearMap.compL ℝ Fibre Fibre (Fin rk → ℂ) (excisionCapGauge M k)).comp
        ((fderiv ℝ (selectedEndModel M k).C q).comp (fderiv ℝ ((Rh).chartCoordinate k) w))) w :=
    (ContinuousLinearMap.compL ℝ Fibre Fibre (Fin rk → ℂ)
      (excisionCapGauge M k)).hasFDerivAt.comp w hCΓ
  have hDG : fderiv ℝ (excisionGauge M) w =
      (ContinuousLinearMap.compL ℝ Fibre Fibre (Fin rk → ℂ) (excisionCapGauge M k)).comp
        ((fderiv ℝ (selectedEndModel M k).C q).comp (fderiv ℝ ((Rh).chartCoordinate k) w)) :=
    hloc.fderiv_eq.trans hGC.fderiv
  obtain ⟨hf1, hf2⟩ := fderiv_chartCoordinate_frame M hqO hst'
  rw [he] at hf1 hf2
  -- the deep coefficients at `w`
  obtain ⟨-, -, hA⟩ := excisionRow_deep_at M hw hst
  have hsym := ((selectedDeep_spec M).2.2.2.2 k).2.2.2.1 q hqO hl1.le
  -- the gauge on `rowC⁻¹`
  have hJe := excisionJ_eq_end M hwS (show selectedDeepDepth M k - 1 < (Rh).endDepth k w by
    linarith)
  have hG := excisionGauge_deep M hwS hk.le
  rw [← hqdef] at hJe hG
  have hT := selectedEnd_T_eq M k hdq
  rw [he] at hT
  have hJc : ∀ v, selectedBodyJ M w v =
      (selectedEndModel M k).Ci q ((selectedEndModel M k).T q v) := by
    intro v
    rw [hT, ContinuousLinearMap.comp_apply, ((selectedEndModel M k).C_inv q hdq _).1]
  have hP := endPrincipal_of_ge M k hl1.le
  have hGR : ∀ v, excisionGauge M w (excisionRowCInv M w v) =
      -(Complex.I • excisionCapGauge M k ((selectedEndModel M k).T q v)) := by
    intro v
    simp only [excisionRowCInv, neg_apply, ContinuousLinearMap.comp_apply, hJe, endStructure, hP,
      hJc, ((selectedEndModel M k).C_inv q hdq _).2, hG, map_neg,
      ← excisionCapGauge_complex M k]
  set f := (Sₕ).first w with hfdef
  have hf0 : f ≠ 0 := selectedFirst_ne_zero hwS
  have hc0 : (starRingEnd ℂ) f ≠ 0 := (map_ne_zero _).2 hf0
  refine ContinuousLinearMap.ext fun y ↦ ?_
  set v := excisionGaugeInv M w y with hv
  set Xv := fderiv ℝ (selectedEndModel M k).C q (1, 0) v +
    endJ M k (fderiv ℝ (selectedEndModel M k).C q (0, 1) v) with hX
  -- the first term
  have hrowA : excisionRowA M w v = (selectedEndModel M k).Ti q Xv := by
    rw [hA, ← hqdef, hsym, stripTailConstantSymbol_apply,
      JainFirst.Native.Slice.Block.stripFibreJetField_apply]
    simp only [map_zero, zero_add]
    rfl
  have hterm1 : ((-2 * Complex.I * (starRingEnd ℂ) f)⁻¹ : ℂ) •
      excisionGauge M w (excisionRowCInv M w (excisionRowA M w v)) =
      ((2 * (starRingEnd ℂ) f)⁻¹ : ℂ) • excisionCapGauge M k Xv := by
    rw [hrowA, hGR, (selectedEndModel M k).T_Ti hdq, smul_neg, smul_smul, ← neg_smul]
    congr 1
    field_simp
  -- the second term
  let Lv : ℂ →L[ℝ] (Fin rk → ℂ) := (fderiv ℝ (excisionGauge M) w).flip v
  have hLv : ∀ c, Lv c = excisionCapGauge M k (fderiv ℝ (selectedEndModel M k).C q
      (fderiv ℝ ((Rh).chartCoordinate k) w c) v) := by
    intro c
    change fderiv ℝ (excisionGauge M) w c v = _
    rw [hDG]
    rfl
  have hW := apply_add_I_smul_apply Lv f
  rw [hLv, hLv, ← selectedSecond_eq, hf1, hf2, ← excisionCapGauge_complex M k, ← map_add] at hW
  have hterm2 : conjWirtingerPartL Lv = ((2 * (starRingEnd ℂ) f)⁻¹ : ℂ) • excisionCapGauge M k Xv := by
    rw [hX, hW, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hc0), one_smul]
  simp only [excisionCoeffFormula, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    zero_apply]
  rw [← hv, hterm1]
  change _ - conjWirtingerPartL Lv = 0
  rw [hterm2, sub_self]

end JainFirst.Unconditional.Polygon.Caps.Excision
