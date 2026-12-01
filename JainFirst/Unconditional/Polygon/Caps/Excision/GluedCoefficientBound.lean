module

public import JainFirst.Unconditional.Polygon.Caps.Excision.GluedCoefficientNeck
public import JainFirst.DiscRiemannRoch
public import JainFirst.Unconditional.Polygon.Caps.Excision.DiscTransplant

/-!
# The bounded coefficient and the glued operator (node `linear-excision`, LE-2)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c (11.9) and (12.3): the glued operator is
the closed-disc operator `∂̄ + B_Σ` of McDuff–Salamon, *J-holomorphic curves*, 2nd ed.,
Theorem C.1.10, with the glued loop `excisionLoop M γ c` and the zeroth-order coefficient
`B_Σ`, supported in the truncated polygon.

* `excisionTruncated M c = {w ∈ openDisc | ∀ k, dep_k w < c.ρ k + 1}` (open);
* `excisionCoefficientFun M c := (excisionTruncated M c).indicator (excisionCoeffFormula M)`;
* `continuousOn_excisionRowA` (the literal `rowA` is continuous on the open disc: body formula off
  the ends, deep identity in the ends), `norm_excisionRowA_collar_le` (the collar bound through the
  LITERAL frames: `‖Ti‖ ‖sym'‖ ‖SFJ C‖`, `sym' = replaceJet sym J β`, the zeroth-order part of `sym` read
  from the end model's deep identity), `exists_bound_excisionCoeffFormula`;
* `memLp_excisionCoefficientFun`, `excisionCoefficient M c : DiscLp (ℂʳ →L[ℝ] ℂʳ) ∞`,
  `excisionCoefficient_ae`;
* `excisionOperator M γ c := boundaryDbarAddL two_lt_four id (circlePlanes (excisionLoop M γ c))
  (excisionCoefficient M c)`, with `excisionOperator_isFredholm_index` quoted from
  `boundaryDbarAddL_isFredholm_index_maslov` (MS C.1.10) and `excisionLoop_smooth`;
* the conjugation identities with the coefficient: `excision_truncated_conj` (on the truncated
  polygon), `excisionCoefficientFun_eq_zero_of_cap` (`c.ρ k < dep_k w`: no zeroth-order term on the
  cap cores), `excisionCoefficientFun_eq_zero_of_not_mem`.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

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

local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### Generic: the strip jet field -/

section JetField

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The strip jet field of a smooth frame is continuous on an open set. -/
theorem continuousOn_stripFibreJetField_of_isOpen {A : (ℝ × ℝ) → V →L[ℝ] V} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) : ContinuousOn (stripFibreJetField A) U := by
  have hc := hA.continuousOn
  have hd : ContinuousOn (fderiv ℝ A) U := hA.continuousOn_fderiv_of_isOpen hU (by simp)
  have h1 : ContinuousOn (fun q ↦ fderiv ℝ A q (1, 0)) U := hd.clm_apply continuousOn_const
  have h2 : ContinuousOn (fun q ↦ fderiv ℝ A q (0, 1)) U := hd.clm_apply continuousOn_const
  unfold stripFibreJetField
  dsimp only
  exact continuousOn_clm_prod (hc.clm_comp continuousOn_const)
    (continuousOn_clm_prod ((hc.clm_comp continuousOn_const).add (h1.clm_comp continuousOn_const))
      ((hc.clm_comp continuousOn_const).add (h2.clm_comp continuousOn_const)))

/-- The value part of the strip jet field is bounded by the frame and its derivative. -/
theorem norm_stripFibreJetField_inl_le (A : (ℝ × ℝ) → V →L[ℝ] V) (q : ℝ × ℝ) :
    ‖stripFibreJetField A q ∘L ContinuousLinearMap.inl ℝ V (V × V)‖ ≤ ‖A q‖ + ‖fderiv ℝ A q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hs : ‖fderiv ℝ A q (1, 0)‖ ≤ ‖fderiv ℝ A q‖ := by
    simpa using (fderiv ℝ A q).le_opNorm (1, 0)
  have ht : ‖fderiv ℝ A q (0, 1)‖ ≤ ‖fderiv ℝ A q‖ := by
    simpa using (fderiv ℝ A q).le_opNorm (0, 1)
  have h0 : ‖A q v‖ ≤ ‖A q‖ * ‖v‖ := (A q).le_opNorm v
  have h1 : ‖fderiv ℝ A q (1, 0) v‖ ≤ ‖fderiv ℝ A q‖ * ‖v‖ :=
    ((fderiv ℝ A q (1, 0)).le_opNorm v).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg v))
  have h2 : ‖fderiv ℝ A q (0, 1) v‖ ≤ ‖fderiv ℝ A q‖ * ‖v‖ :=
    ((fderiv ℝ A q (0, 1)).le_opNorm v).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg v))
  have heq : stripFibreJetField A q (v, (0 : V × V)) =
      (A q v, fderiv ℝ A q (1, 0) v, fderiv ℝ A q (0, 1) v) := by
    rw [JainFirst.Native.Slice.Block.stripFibreJetField_apply]
    simp
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, heq]
  have hA0 : 0 ≤ ‖A q‖ * ‖v‖ := by positivity
  have hD0 : 0 ≤ ‖fderiv ℝ A q‖ * ‖v‖ := by positivity
  have hsum : (‖A q‖ + ‖fderiv ℝ A q‖) * ‖v‖ = ‖A q‖ * ‖v‖ + ‖fderiv ℝ A q‖ * ‖v‖ := by ring
  refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
  · rw [hsum]; linarith
  · rw [hsum]; linarith
  · rw [hsum]; linarith

end JetField

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Jet" => (Fibre × Fibre × Fibre)
local notation "Point" => (ℝ × ℝ)
local notation "rk" => Fintype.card Dt
local notation "J₀" => potentialProductStructure Dt
local notation "P⋆" => selectedPair G φ

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Rh" => harmonicAffineEndRadii d₀.val hn
local notation "Sₕ" => harmonicPolygonSobolevData d₀.val hn (selectedWeight G φ)
local notation "Base" => blockFloerGeometry (P⋆) (J₀)
  (Native.Slice.Block.productStructure_compatible Dt) (selectedDegree G φ)
local notation "Kd" => FloerGeometry.polygonData (Base) n X d₀.val

variable (M : SelectedLocalModel G φ a hn X d₀ x z u)

/-! ### Continuity of the literal value coefficient -/

/-- The value coefficient as a composite through the literal frames on the deep part of end `k`. -/
theorem excisionRowA_deep_eq {k : Fin (n + 1)} {w : ℂ} (hw : w ∈ openDisc)
    (hl : (selectedEndModel M k).start < (Rh).endDepth k w) :
    excisionRowA M w = (selectedEndModel M k).Ti ((Rh).chartCoordinate k w) ∘L
      selectedDeepSymbol M k ((Rh).chartCoordinate k w) ∘L
        (stripFibreJetField (selectedEndModel M k).C ((Rh).chartCoordinate k w) ∘L
          ContinuousLinearMap.inl ℝ Fibre (Fibre × Fibre)) := by
  obtain ⟨-, -, hA⟩ := excisionRow_deep_at M hw hl
  exact ContinuousLinearMap.ext fun v ↦ hA v

theorem isOpen_endDeepOpen (k : Fin (n + 1)) :
    IsOpen {q : Point | q ∈ openStrip ∧
      (selectedEndModel M k).start < signedStripTailLength (decide (k = 0)) q} :=
  isOpen_openStrip'.inter (isOpen_depth_gt k _)

theorem continuousOn_endDepth_openDisc (k : Fin (n + 1)) :
    ContinuousOn ((Rh).endDepth k) openDisc := fun _ hy ↦
  ((Rh).endDepth_contDiffAt k (DiscBoundaryExpansion.openDisc_subset_surface d₀.val hy)
    ).continuousAt.continuousWithinAt

/-- **The literal value coefficient is continuous on the open disc.** -/
theorem continuousOn_excisionRowA : ContinuousOn (excisionRowA M) openDisc := by
  intro w₀ hw₀
  refine ContinuousAt.continuousWithinAt ?_
  have hw₀S := DiscBoundaryExpansion.openDisc_subset_surface d₀.val hw₀
  by_cases h : ∃ k, (selectedEndModel M k).start < (Rh).endDepth k w₀
  · obtain ⟨k, hk⟩ := h
    let U := openDisc ∩ (Rh).endDepth k ⁻¹' Ioi (selectedEndModel M k).start
    have hU : IsOpen U :=
      (continuousOn_endDepth_openDisc k).isOpen_inter_preimage isOpen_ball isOpen_Ioi
    let V := {q : Point | q ∈ openStrip ∧
      (selectedEndModel M k).start < signedStripTailLength (decide (k = 0)) q}
    have hV : IsOpen V := isOpen_endDeepOpen M k
    have hVd : V ⊆ endDeep (decide (k = 0)) (selectedEndModel M k).start :=
      fun q hq ↦ ⟨hq.2, Ioo_subset_Icc_self hq.1⟩
    have hmaps : MapsTo ((Rh).chartCoordinate k) U V := fun y hy ↦
      ⟨chartCoordinate_mem_openStrip M hy.1 hy.2, by rw [← endDepth_eq_signed]; exact hy.2⟩
    have hΓ : ContinuousOn ((Rh).chartCoordinate k) U := fun y hy ↦
      ((Rh).chartCoordinate_contDiffAt k (DiscBoundaryExpansion.openDisc_subset_surface d₀.val
        hy.1)).continuousAt.continuousWithinAt
    have hF : ContinuousOn (fun q ↦ (selectedEndModel M k).Ti q ∘L selectedDeepSymbol M k q ∘L
        (stripFibreJetField (selectedEndModel M k).C q ∘L
          ContinuousLinearMap.inl ℝ Fibre (Fibre × Fibre))) V :=
      ((selectedEndModel M k).Ti_smooth.continuousOn.mono hVd).clm_comp
        (((selectedDeep_spec M).2.2.2.2 k).2.2.2.2.2.2.continuousOn.clm_comp
          ((continuousOn_stripFibreJetField_of_isOpen hV
            ((selectedEndModel M k).C_smooth.mono hVd)).clm_comp continuousOn_const))
    have hcomp := (hF.comp hΓ hmaps).continuousAt (hU.mem_nhds ⟨hw₀, hk⟩)
    refine hcomp.congr ?_
    filter_upwards [hU.mem_nhds ⟨hw₀, hk⟩] with y hy
    exact (excisionRowA_deep_eq M hy.1 hy.2).symm
  · have hle : ∀ k, (Rh).endDepth k w₀ < selectedDeepDepth M k := fun k ↦ by
      have h1 := not_lt.1 fun hk ↦ h ⟨k, hk⟩
      have h2 := ((selectedDeep_spec M).2.2.2.2 k).1
      linarith [(selectedEndModel M k).start_nonneg]
    have hev : ∀ᶠ y in 𝓝 w₀, y ∈ openDisc ∧ ∀ k, (Rh).endDepth k y < selectedDeepDepth M k := by
      refine Filter.Eventually.and (show ∀ᶠ y in 𝓝 w₀, y ∈ openDisc from
        isOpen_ball.mem_nhds hw₀) (Filter.eventually_all.2 fun k ↦ ?_)
      exact ((Rh).endDepth_contDiffAt k hw₀S).continuousAt.eventually (Iio_mem_nhds (hle k))
    have hB : ContinuousAt (selectedBodyB M) w₀ :=
      ((selectedBody_spec M).2.1.continuousOn.continuousAt
        (surface_mem_nhds_of_mem_openDisc d₀.val hw₀))
    refine hB.congr ?_
    filter_upwards [hev] with y hy
    exact ((excisionRow_body M (DiscBoundaryExpansion.openDisc_subset_surface d₀.val hy.1)
      fun k ↦ (hy.2 k).le).1).symm

/-- **The zeroth-order coefficient is continuous on the open disc.** -/
theorem continuousOn_excisionCoeffFormula : ContinuousOn (excisionCoeffFormula M) openDisc := by
  have hS := harmonicPolygonSobolevData_valid d₀.val hn (selectedWeight G φ)
  have hsub := DiscBoundaryExpansion.openDisc_subset_surface d₀.val
  have hs : ContinuousOn (fun w ↦ ((-2 * Complex.I * (starRingEnd ℂ) ((Sₕ).first w))⁻¹ : ℂ))
      openDisc := by
    refine ContinuousOn.inv₀ ?_ fun w hw ↦ mul_ne_zero (mul_ne_zero (by norm_num)
      Complex.I_ne_zero) ((map_ne_zero _).2 (selectedFirst_ne_zero (hsub hw)))
    exact continuousOn_const.mul
      (Complex.continuous_conj.comp_continuousOn (hS.1.continuousOn.mono hsub))
  have hG := (contDiffOn_excisionGauge M).continuousOn.mono hsub
  have hGi := (contDiffOn_excisionGaugeInv M).continuousOn.mono hsub
  have hR := (contDiffOn_excisionRowCInv M).continuousOn.mono hsub
  have hD : ContinuousOn (fderiv ℝ (excisionGauge M)) openDisc :=
    ((contDiffOn_excisionGauge M).mono hsub).continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
  have hflip : ContinuousOn (fun w ↦ (fderiv ℝ (excisionGauge M) w).flip) openDisc :=
    (ContinuousLinearMap.flipₗᵢ ℝ ℂ Fibre (Fin rk → ℂ)).continuous.comp_continuousOn hD
  exact (hs.smul (hG.clm_comp (hR.clm_comp ((continuousOn_excisionRowA M).clm_comp hGi)))).sub
    (continuousOn_const.clm_comp (hflip.clm_comp hGi))


/-! ### The collar bound of the literal value coefficient -/

/-- **The zeroth-order part of the end symbol through the literal frames** (the end model's own deep
identity with the body row): `sym (v, 0, 0) = T (Bc (Ci v)) − ∂_s C (Ci v) − P̃ (∂_t C (Ci v))`. -/
theorem endSym_zeroth (k : Fin (n + 1)) {q : Point} (hq : q ∈ openStrip)
    (hl : (selectedEndModel M k).start < signedStripTailLength (decide (k = 0)) q) (v : Fibre) :
    (selectedEndModel M k).sym q (v, 0, 0) =
      (selectedEndModel M k).T q (selectedBodyB M (((Kd).endChart k).toFun q)
          ((selectedEndModel M k).Ci q v)) -
        fderiv ℝ (selectedEndModel M k).C q (1, 0) ((selectedEndModel M k).Ci q v) -
        endP M k q (fderiv ℝ (selectedEndModel M k).C q (0, 1) ((selectedEndModel M k).Ci q v)) := by
  have hdq : q ∈ endDeep (decide (k = 0)) (selectedEndModel M k).start :=
    ⟨hl, Ioo_subset_Icc_self hq⟩
  have hs : ((Kd).endChart k).toFun q ∈ d₀.val.surface := endChart_mem_surface k
    (endHalfStrip_of_deep M k (Ioo_subset_Icc_self hq) hl)
  set y := (selectedEndModel M k).Ci q v with hy
  have hCy : (selectedEndModel M k).C q y = v := ((selectedEndModel M k).C_inv q hdq v).2
  have hdeep := (selectedEndModel M k).deep q hq hl (y, 0, 0)
  rw [JainFirst.Native.Slice.Block.stripFibreJetField_apply, selectedReplacementRow_apply M hs] at hdeep
  simp only [map_zero, zero_add, sub_zero] at hdeep
  rw [hCy] at hdeep
  have hsplit : (selectedEndModel M k).sym q (v, fderiv ℝ (selectedEndModel M k).C q (1, 0) y,
      fderiv ℝ (selectedEndModel M k).C q (0, 1) y) =
      (selectedEndModel M k).sym q (v, 0, 0) + fderiv ℝ (selectedEndModel M k).C q (1, 0) y +
        endP M k q (fderiv ℝ (selectedEndModel M k).C q (0, 1) y) := by
    have h3 : ((v, fderiv ℝ (selectedEndModel M k).C q (1, 0) y,
        fderiv ℝ (selectedEndModel M k).C q (0, 1) y) : Jet) =
        (v, 0, 0) + (0, fderiv ℝ (selectedEndModel M k).C q (1, 0) y, 0) +
          (0, 0, fderiv ℝ (selectedEndModel M k).C q (0, 1) y) := by simp
    rw [h3, map_add, map_add, (selectedEndModel M k).sym_ds, ← selectedEnd_jetPrincipal M k hq hl,
      jetPrincipal_apply]
  rw [hsplit] at hdeep
  rw [← hdeep]
  abel

/-- **The collar bound of the literal value coefficient**, through the LITERAL frames: beyond
`a_k − 1`, `‖rowA‖ ≤ Mb (1 + ‖P'‖ + ‖jetZeroth sym‖) Mb` with `‖P'‖ ≤ (Mb² + 2 ‖J‖) ‖J‖²` and
`‖jetZeroth sym‖ ≤ (Mb ‖Bc‖ + Mb + Mb³) Mb`. -/
theorem norm_excisionRowA_collar_le {k : Fin (n + 1)} {w : ℂ} (hw : w ∈ openDisc)
    (hk : selectedDeepDepth M k - 1 < (Rh).endDepth k w) :
    ‖excisionRowA M w‖ ≤ (selectedEndModel M k).Mb * ((1 +
      ((selectedEndModel M k).Mb * (selectedEndModel M k).Mb + 2 * ‖endJ M k‖) * ‖endJ M k‖ *
        ‖endJ M k‖ + ((selectedEndModel M k).Mb * ‖selectedBodyB M w‖ + (selectedEndModel M k).Mb +
          (selectedEndModel M k).Mb * (selectedEndModel M k).Mb * (selectedEndModel M k).Mb) *
            (selectedEndModel M k).Mb) * (selectedEndModel M k).Mb) := by
  have hwS := DiscBoundaryExpansion.openDisc_subset_surface d₀.val hw
  set q := (Rh).chartCoordinate k w with hqdef
  set B := (selectedEndModel M k).Mb with hB
  have hsign : (Rh).endDepth k w = signedStripTailLength (decide (k = 0)) q := endDepth_eq_signed k w
  have hlc : selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) q := hsign ▸ hk
  have hst' : (selectedEndModel M k).start < signedStripTailLength (decide (k = 0)) q :=
    start_lt_of_collar M k hlc
  have hst : (selectedEndModel M k).start < (Rh).endDepth k w := hsign ▸ hst'
  have hqO : q ∈ openStrip := chartCoordinate_mem_openStrip M hw hst
  have hqC : q ∈ Floer.closedStrip := Ioo_subset_Icc_self hqO
  have he : ((Kd).endChart k).toFun q = w := endChart_chartCoordinate M hwS hst
  have hbd := (selectedEndModel M k).bound q hqO hst'
  have hB0 : 0 ≤ B := (selectedEndModel M k).Mb_nonneg
  have hCn : ‖(selectedEndModel M k).C q‖ + ‖fderiv ℝ (selectedEndModel M k).C q‖ ≤ B := by
    linarith [norm_nonneg ((selectedEndModel M k).Ci q),
      norm_nonneg (fderiv ℝ (selectedEndModel M k).Ci q), norm_nonneg ((selectedEndModel M k).T q),
      norm_nonneg ((selectedEndModel M k).Ti q)]
  have hDC : ‖fderiv ℝ (selectedEndModel M k).C q‖ ≤ B := by
    linarith [norm_nonneg ((selectedEndModel M k).C q)]
  have hCi : ‖(selectedEndModel M k).Ci q‖ ≤ B := by
    linarith [norm_nonneg ((selectedEndModel M k).C q),
      norm_nonneg (fderiv ℝ (selectedEndModel M k).C q),
      norm_nonneg (fderiv ℝ (selectedEndModel M k).Ci q), norm_nonneg ((selectedEndModel M k).T q),
      norm_nonneg ((selectedEndModel M k).Ti q)]
  have hT : ‖(selectedEndModel M k).T q‖ ≤ B := by
    linarith [norm_nonneg ((selectedEndModel M k).C q),
      norm_nonneg (fderiv ℝ (selectedEndModel M k).C q), norm_nonneg ((selectedEndModel M k).Ci q),
      norm_nonneg (fderiv ℝ (selectedEndModel M k).Ci q), norm_nonneg ((selectedEndModel M k).Ti q)]
  have hTi : ‖(selectedEndModel M k).Ti q‖ ≤ B := by
    linarith [norm_nonneg ((selectedEndModel M k).C q),
      norm_nonneg (fderiv ℝ (selectedEndModel M k).C q), norm_nonneg ((selectedEndModel M k).Ci q),
      norm_nonneg (fderiv ℝ (selectedEndModel M k).Ci q), norm_nonneg ((selectedEndModel M k).T q)]
  have hP : ‖endP M k q‖ ≤ B * B :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hT hCi (norm_nonneg _) hB0)
  -- the replaced principal part
  obtain ⟨hβ0, hβ1⟩ := endBeta_mem M k q
  have hinv := (isUnit_complexPathFrame_and_norm_inverse_le (endJ_mul_self M k) hβ0 hβ1
    (selectedEnd_small M k hqC hlc)).2
  have hFr : ‖endFrame M k q‖ ≤ B * B + 2 * ‖endJ M k‖ := by
    have h1 : ‖endFrame M k q‖ ≤ (1 - endBeta M k q) * ‖endP M k q‖ +
        (1 + endBeta M k q) * ‖endJ M k‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
    have hJ0 := norm_nonneg (endJ M k)
    have hP0 := norm_nonneg (endP M k q)
    nlinarith
  have hPr : ‖endPrincipal M k q‖ ≤ (B * B + 2 * ‖endJ M k‖) * ‖endJ M k‖ * ‖endJ M k‖ := by
    rw [endPrincipal_eq]
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_
    gcongr
    exact hinv
  -- the zeroth-order part
  have hZ : ‖jetZeroth ((selectedEndModel M k).sym q)‖ ≤
      (B * ‖selectedBodyB M w‖ + B + B * B * B) * B := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [jetZeroth_apply, endSym_zeroth M k hqO hst', he]
    set y := (selectedEndModel M k).Ci q v
    have hy : ‖y‖ ≤ B * ‖v‖ := ((selectedEndModel M k).Ci q).le_opNorm v |>.trans
      (mul_le_mul_of_nonneg_right hCi (norm_nonneg v))
    have hs : ‖fderiv ℝ (selectedEndModel M k).C q (1, 0)‖ ≤ B := by
      refine ((fderiv ℝ (selectedEndModel M k).C q).le_opNorm (1, 0)).trans ?_
      simpa using hDC
    have ht : ‖fderiv ℝ (selectedEndModel M k).C q (0, 1)‖ ≤ B := by
      refine ((fderiv ℝ (selectedEndModel M k).C q).le_opNorm (0, 1)).trans ?_
      simpa using hDC
    have e1 : ‖(selectedEndModel M k).T q (selectedBodyB M w y)‖ ≤
        B * ‖selectedBodyB M w‖ * ‖y‖ := by
      refine ((selectedEndModel M k).T q).le_opNorm _ |>.trans ?_
      rw [mul_assoc]
      exact mul_le_mul hT ((selectedBodyB M w).le_opNorm y) (norm_nonneg _) hB0
    have e2 : ‖fderiv ℝ (selectedEndModel M k).C q (1, 0) y‖ ≤ B * ‖y‖ :=
      ((fderiv ℝ (selectedEndModel M k).C q (1, 0)).le_opNorm y).trans
        (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
    have e3 : ‖endP M k q (fderiv ℝ (selectedEndModel M k).C q (0, 1) y)‖ ≤ B * B * B * ‖y‖ := by
      refine ((endP M k q).le_opNorm _).trans ?_
      have := ((fderiv ℝ (selectedEndModel M k).C q (0, 1)).le_opNorm y).trans
        (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
      calc ‖endP M k q‖ * ‖fderiv ℝ (selectedEndModel M k).C q (0, 1) y‖ ≤ (B * B) * (B * ‖y‖) :=
            mul_le_mul hP this (norm_nonneg _) (by positivity)
        _ = B * B * B * ‖y‖ := by ring
    calc ‖(selectedEndModel M k).T q (selectedBodyB M w y) -
          fderiv ℝ (selectedEndModel M k).C q (1, 0) y -
          endP M k q (fderiv ℝ (selectedEndModel M k).C q (0, 1) y)‖
        ≤ ‖(selectedEndModel M k).T q (selectedBodyB M w y)‖ +
          ‖fderiv ℝ (selectedEndModel M k).C q (1, 0) y‖ +
          ‖endP M k q (fderiv ℝ (selectedEndModel M k).C q (0, 1) y)‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _) |>.trans_eq (by ring)
      _ ≤ (B * ‖selectedBodyB M w‖ + B + B * B * B) * ‖y‖ := by nlinarith
      _ ≤ (B * ‖selectedBodyB M w‖ + B + B * B * B) * (B * ‖v‖) := by gcongr
      _ = (B * ‖selectedBodyB M w‖ + B + B * B * B) * B * ‖v‖ := by ring
  -- the replaced symbol
  have hsym : ‖selectedDeepSymbol M k q‖ ≤ 1 + (B * B + 2 * ‖endJ M k‖) * ‖endJ M k‖ *
      ‖endJ M k‖ + (B * ‖selectedBodyB M w‖ + B + B * B * B) * B := by
    rw [(selectedDeep_collar M k q hqO hlc).1, replaceJet]
    have h1 : complexPath (jetPrincipal ((selectedEndModel M k).sym q))
        ((selectedEndModel M k).c.principal 0)
        (stripTailModelCutoff (decide (k = 0)) (selectedDeepDepth M k) q) = endPrincipal M k q := by
      rw [selectedEnd_jetPrincipal M k hqO hst']
      rfl
    rw [h1]
    refine (norm_stripCRJetCoefficient_le _ _).trans ?_
    have h2 : ‖(1 - stripTailModelCutoff (decide (k = 0)) (selectedDeepDepth M k) q) •
        jetZeroth ((selectedEndModel M k).sym q)‖ ≤ ‖jetZeroth ((selectedEndModel M k).sym q)‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hb : |1 - stripTailModelCutoff (decide (k = 0)) (selectedDeepDepth M k) q| ≤ 1 := by
        change |1 - endBeta M k q| ≤ 1
        rw [abs_le]
        constructor <;> linarith
      exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq (one_mul _)
    linarith
  rw [excisionRowA_deep_eq M hw hst]
  have hJF := norm_stripFibreJetField_inl_le (selectedEndModel M k).C q
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine mul_le_mul hTi ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hsym (hJF.trans hCn) (norm_nonneg _) (by positivity))) (by positivity) hB0

/-! ### The bound on the truncated polygon -/

section Bound

variable {L : ℝ} (c : ExcisionCut M L)

/-- **The truncated polygon** of the cut: open-disc points with `dep_k < ρ_k + 1` for every end. -/
@[expose] def excisionTruncated : Set ℂ :=
  {w | w ∈ openDisc ∧ ∀ k, (Rh).endDepth k w < c.ρ k + 1}

theorem isOpen_excisionTruncated : IsOpen (excisionTruncated M c) := by
  refine isOpen_iff_mem_nhds.2 fun w hw ↦ ?_
  have hwS := DiscBoundaryExpansion.openDisc_subset_surface d₀.val hw.1
  exact Filter.Eventually.and (show ∀ᶠ y in 𝓝 w, y ∈ openDisc from
    isOpen_ball.mem_nhds hw.1) (Filter.eventually_all.2 fun k ↦
    ((Rh).endDepth_contDiffAt k hwS).continuousAt.eventually (Iio_mem_nhds (hw.2 k)))

/-- The truncated polygon lies in a compact subset of the surface. -/
theorem exists_compact_excisionTruncated :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ d₀.val.surface ∧ excisionTruncated M c ⊆ K := by
  set cut : ℝ := ∑ k, (|c.ρ k| + 1) with hcut
  have hcut0 : 0 ≤ cut := Finset.sum_nonneg fun k _ ↦ by positivity
  obtain ⟨K, hK, hKS, hmem⟩ := (Rh).exists_compact_bodyCutoff hcut0
  refine ⟨K, hK, hKS, fun w hw ↦ hmem w (DiscBoundaryExpansion.openDisc_subset_surface d₀.val hw.1) ?_⟩
  have hzero : ∀ k, (Rh).endCutoff cut k w = 0 := by
    intro k
    refine ((Rh).endCutoff_eq_zero_iff cut k w).2 ?_
    have h1 := hw.2 k
    have h2 : |c.ρ k| + 1 ≤ cut :=
      Finset.single_le_sum (f := fun k ↦ |c.ρ k| + 1) (fun k _ ↦ by positivity) (Finset.mem_univ k)
    linarith [le_abs_self (c.ρ k)]
  simp [AffineEndRadii.bodyCutoff, hzero]

/-- **The zeroth-order coefficient is bounded on the truncated polygon.** -/
theorem exists_bound_excisionCoeffFormula :
    ∃ C, ∀ w ∈ excisionTruncated M c, ‖excisionCoeffFormula M w‖ ≤ C := by
  obtain ⟨K, hK, hKS, hsub⟩ := exists_compact_excisionTruncated M c
  have hS := harmonicPolygonSobolevData_valid d₀.val hn (selectedWeight G φ)
  have hs : ContinuousOn (fun w ↦ ((-2 * Complex.I * (starRingEnd ℂ) ((Sₕ).first w))⁻¹ : ℂ))
      d₀.val.surface := by
    refine ContinuousOn.inv₀ ?_ fun w hw ↦ mul_ne_zero (mul_ne_zero (by norm_num)
      Complex.I_ne_zero) ((map_ne_zero _).2 (selectedFirst_ne_zero hw))
    exact continuousOn_const.mul (Complex.continuous_conj.comp_continuousOn hS.1.continuousOn)
  obtain ⟨Kb, hKb⟩ := hK.exists_bound_of_continuousOn
    ((selectedBody_spec M).2.1.continuousOn.mono hKS)
  obtain ⟨Ks, hKs⟩ := hK.exists_bound_of_continuousOn (hs.mono hKS)
  obtain ⟨KG, hKG⟩ := hK.exists_bound_of_continuousOn
    ((contDiffOn_excisionGauge M).continuousOn.mono hKS)
  obtain ⟨KGi, hKGi⟩ := hK.exists_bound_of_continuousOn
    ((contDiffOn_excisionGaugeInv M).continuousOn.mono hKS)
  obtain ⟨KR, hKR⟩ := hK.exists_bound_of_continuousOn
    ((contDiffOn_excisionRowCInv M).continuousOn.mono hKS)
  obtain ⟨KD, hKD⟩ := hK.exists_bound_of_continuousOn
    (((contDiffOn_excisionGauge M).continuousOn_fderivWithin d₀.val.uniqueDiffOn_surface
      (by simp)).mono hKS)
  set Kb' := max Kb 0 with hKb'
  set Bk : Fin (n + 1) → ℝ := fun k ↦ (selectedEndModel M k).Mb * ((1 +
      ((selectedEndModel M k).Mb * (selectedEndModel M k).Mb + 2 * ‖endJ M k‖) * ‖endJ M k‖ *
        ‖endJ M k‖ + ((selectedEndModel M k).Mb * Kb' + (selectedEndModel M k).Mb +
          (selectedEndModel M k).Mb * (selectedEndModel M k).Mb * (selectedEndModel M k).Mb) *
            (selectedEndModel M k).Mb) * (selectedEndModel M k).Mb) with hBk
  have hBk0 : ∀ k, 0 ≤ Bk k := fun k ↦ by
    have := (selectedEndModel M k).Mb_nonneg
    have : 0 ≤ Kb' := le_max_right _ _
    positivity
  set Ka := Kb' + ∑ k, Bk k with hKa
  have hsum0 : 0 ≤ ∑ k, Bk k := Finset.sum_nonneg fun k _ ↦ hBk0 k
  have hA : ∀ w ∈ excisionTruncated M c, ‖excisionRowA M w‖ ≤ Ka := by
    intro w hw
    have hwK := hsub hw
    have hwS := DiscBoundaryExpansion.openDisc_subset_surface d₀.val hw.1
    have hBw : ‖selectedBodyB M w‖ ≤ Kb' := (hKb w hwK).trans (le_max_left _ _)
    by_cases h : ∃ k, selectedDeepDepth M k < (Rh).endDepth k w
    · obtain ⟨k, hk⟩ := h
      have h1 := norm_excisionRowA_collar_le M hw.1 (show selectedDeepDepth M k - 1 <
        (Rh).endDepth k w by linarith)
      have hMb := (selectedEndModel M k).Mb_nonneg
      have h2 : ‖excisionRowA M w‖ ≤ Bk k := by
        refine h1.trans ?_
        simp only [hBk]
        gcongr
      have h3 : Bk k ≤ ∑ k, Bk k :=
        Finset.single_le_sum (f := Bk) (fun k _ ↦ hBk0 k) (Finset.mem_univ k)
      linarith [le_max_right Kb 0]
    · have hle : ∀ k, (Rh).endDepth k w ≤ selectedDeepDepth M k := fun k ↦
        not_lt.1 fun hk ↦ h ⟨k, hk⟩
      rw [(excisionRow_body M hwS hle).1]
      linarith
  refine ⟨max Ks 0 * (max KG 0 * (max KR 0 * (Ka * max KGi 0))) +
    ‖conjWirtingerPartL (E := Fin rk → ℂ)‖ * (max KD 0 * max KGi 0), fun w hw ↦ ?_⟩
  have hwK := hsub hw
  have hwS := DiscBoundaryExpansion.openDisc_subset_surface d₀.val hw.1
  have hDw : fderiv ℝ (excisionGauge M) w = fderivWithin ℝ (excisionGauge M) d₀.val.surface w :=
    (fderivWithin_of_mem_nhds (surface_mem_nhds_of_mem_openDisc d₀.val hw.1)).symm
  have hKa0 : 0 ≤ Ka := by linarith [le_max_right Kb 0]
  rw [excisionCoeffFormula]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    refine mul_le_mul ((hKs w hwK).trans (le_max_left _ _)) ?_ (norm_nonneg _) (le_max_right _ _)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
      ((hKG w hwK).trans (le_max_left _ _)) ?_ (norm_nonneg _) (le_max_right _ _))
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
      ((hKR w hwK).trans (le_max_left _ _)) ?_ (norm_nonneg _) (le_max_right _ _))
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hA w hw)
      ((hKGi w hwK).trans (le_max_left _ _)) (norm_nonneg _) hKa0)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ?_
      (norm_nonneg _))
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul ?_
      ((hKGi w hwK).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
    rw [ContinuousLinearMap.opNorm_flip, hDw]
    exact (hKD w hwK).trans (le_max_left _ _)

/-! ### The coefficient and the glued operator -/

/-- **The zeroth-order coefficient of the glued operator**: the formula on the truncated polygon,
`0` elsewhere. -/
@[expose] def excisionCoefficientFun (w : ℂ) : (Fin rk → ℂ) →L[ℝ] (Fin rk → ℂ) :=
  (excisionTruncated M c).indicator (excisionCoeffFormula M) w

/-- **The coefficient is essentially bounded.** -/
theorem memLp_excisionCoefficientFun : MemLp (excisionCoefficientFun M c) ∞ discMeasure := by
  obtain ⟨C, hC⟩ := exists_bound_excisionCoeffFormula M c
  have hm : AEStronglyMeasurable (excisionCoefficientFun M c) discMeasure := by
    change AEStronglyMeasurable ((excisionTruncated M c).indicator (excisionCoeffFormula M)) _
    refine (aestronglyMeasurable_indicator_iff
      (isOpen_excisionTruncated M c).measurableSet).2 ?_
    exact ((continuousOn_excisionCoeffFormula M).mono fun w (hw : w ∈ excisionTruncated M c) ↦
      hw.1).aestronglyMeasurable
      (isOpen_excisionTruncated M c).measurableSet
  refine memLp_top_of_bound hm (max C 0) (Filter.Eventually.of_forall fun w ↦ ?_)
  by_cases hw : w ∈ excisionTruncated M c
  · rw [excisionCoefficientFun, Set.indicator_of_mem hw]
    exact (hC w hw).trans (le_max_left _ _)
  · rw [excisionCoefficientFun, Set.indicator_of_notMem hw, norm_zero]
    exact le_max_right _ _

/-- **LE-2: the bounded coefficient `B_Σ`** (an element of `L∞`, not defined through an index). -/
@[expose] def excisionCoefficient : DiscLp ((Fin rk → ℂ) →L[ℝ] (Fin rk → ℂ)) ∞ :=
  (memLp_excisionCoefficientFun M c).toLp _

theorem excisionCoefficient_ae :
    (excisionCoefficient M c : ℂ → (Fin rk → ℂ) →L[ℝ] (Fin rk → ℂ)) =ᵐ[discMeasure]
      excisionCoefficientFun M c :=
  MemLp.coeFn_toLp _

/-- **The coefficient is supported in the truncated polygon** (almost everywhere on the disc). -/
theorem excisionCoefficient_support :
    ∀ᵐ w ∂discMeasure, w ∉ excisionTruncated M c →
      (excisionCoefficient M c : ℂ → (Fin rk → ℂ) →L[ℝ] (Fin rk → ℂ)) w = 0 := by
  filter_upwards [excisionCoefficient_ae M c] with w hw hnot
  rw [hw]
  exact Set.indicator_of_notMem hnot _

theorem excisionCoefficientFun_of_mem {w : ℂ} (hw : w ∈ excisionTruncated M c) :
    excisionCoefficientFun M c w = excisionCoeffFormula M w :=
  Set.indicator_of_mem hw _

theorem excisionCoefficientFun_eq_zero_of_not_mem {w : ℂ} (hw : w ∉ excisionTruncated M c) :
    excisionCoefficientFun M c w = 0 :=
  Set.indicator_of_notMem hw _

/-- **The coefficient vanishes on the cap cores** `c.ρ k < dep_k w`. -/
theorem excisionCoefficientFun_eq_zero_of_cap {k : Fin (n + 1)} {w : ℂ}
    (hk : c.ρ k < (Rh).endDepth k w) : excisionCoefficientFun M c w = 0 := by
  by_cases hw : w ∈ excisionTruncated M c
  · rw [excisionCoefficientFun_of_mem M c hw]
    exact excisionCoeffFormula_eq_zero_of_neck M hw.1 (by linarith [c.deep k])
  · exact excisionCoefficientFun_eq_zero_of_not_mem M c hw

/-- **LE-2, polygon part, with the coefficient**: on the truncated polygon,
`∂̄ (G ξ) + B_Σ (G ξ) = excisionTarget (row (weighted jet of ξ))`. -/
theorem excision_truncated_conj {ξ : ℂ → Fibre} {w : ℂ} (hw : w ∈ openDisc)
    (hdep : ∀ k, (Rh).endDepth k w < c.ρ k + 1) (hξ : DifferentiableAt ℝ ξ w) :
    conjWirtingerPartL (fderiv ℝ (fun y ↦ excisionGauge M y (ξ y)) w) +
        excisionCoefficientFun M c w (excisionGauge M w (ξ w)) =
      excisionTarget M w (selectedDeepRow M w (weightedJet (Sₕ) d₀.val ξ w)) := by
  rw [excisionCoefficientFun_of_mem M c ⟨hw, hdep⟩]
  exact excision_polygon_conj M hw hξ

/-- **LE-2, cap cores, with the coefficient**: on `c.ρ k < dep_k w` the coefficient vanishes and
`∂̄ (Ĝ_k η) = excisionCapTarget (capSymbol J_k (weighted cap jet of η))`. -/
theorem excision_capCore_conj (k : Fin (n + 1)) {η : ℂ → Fibre} {w : ℂ} (hw : w ∈ openDisc)
    (hk : c.ρ k < (Rh).endDepth k w) (hη : DifferentiableAt ℝ η w) :
    conjWirtingerPartL (fderiv ℝ (fun y ↦ excisionCapGauge M k (η y)) w) +
        excisionCoefficientFun M c w (excisionCapGauge M k (η w)) =
      excisionCapTarget M L k w (capSymbol ((selectedEndModel M k).c.principal 0)
        (weightedJet (excisionCapData d₀ hn (selectedWeight G φ) L k) (excisionCapDomain d₀ hn k)
          η w)) := by
  rw [excisionCoefficientFun_eq_zero_of_cap M c hk, zero_apply, add_zero]
  exact excision_cap_conj M c.L_nonneg k hw hη

end Bound

/-! ### The glued operator -/

section Operator

variable (γ : SelectedCapPaths M) {L : ℝ} (c : ExcisionCut M L)

theorem two_lt_four : (2 : ℝ≥0) < 4 := by norm_num

/-- **LE-2: the glued operator** `D_Σ = ∂̄ + B_Σ` on the closed disc with the glued loop (McDuff–Salamon
Theorem C.1.10, exponent `4`). -/
@[expose] def excisionOperator :
    boundarySubmodule two_lt_four id (circlePlanes (excisionLoop M γ c)) →L[ℝ]
      DiscLp (Fin rk → ℂ) ((4 : ℝ≥0) : ℝ≥0∞) :=
  boundaryDbarAddL two_lt_four id (circlePlanes (excisionLoop M γ c)) (excisionCoefficient M c)

/-- **The glued operator is Fredholm of index `r + μ`**, quoted from McDuff–Salamon Theorem C.1.10
(`boundaryDbarAddL_isFredholm_index_maslov`) with the smooth glued loop. -/
theorem excisionOperator_isFredholm_index :
    (excisionOperator M γ c).IsFredholm ∧
      (excisionOperator M γ c).index = (rk : ℤ) + (excisionLoop M γ c).maslovIndex :=
  boundaryDbarAddL_isFredholm_index_maslov two_lt_four (excisionLoop M γ c)
    (excisionLoop_smooth M γ c).isC1TotallyRealBoundary (excisionCoefficient M c)

end Operator

end JainFirst.Unconditional.Polygon.Caps.Excision
