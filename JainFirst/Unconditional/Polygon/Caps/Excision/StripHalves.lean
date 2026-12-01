module

public import JainFirst.Unconditional.Polygon.Caps.Excision.StripIdentities

/-!
# Strip halves of `one₁` and `one₂` (node `linear-excision`, item 4)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, the excision proof of (11.9): writing a field to the
strips and back multiplies it by `sin² θ` (polygon side) or `cos² θ` (cap side); together with the closed-disc half
(`b₃₁ ∘ a₁₃`, `b₃₂ ∘ a₂₃`, owned by `excision-loop`) this gives `one₁`, `one₂` by `cos² + sin² = 1`.

* `stripB₄₁_stripA₁₄_ae`: `b₄₁ ∘ a₁₄` is, on the image of end `k`, the jet lift of `sin² θ(dep_k)`, zero elsewhere;
  `stripB₄₁Y_stripA₁₄Y_ae`: multiplication by `sin² θ(dep_k)` on the image of end `k` (`Ti ∘ T = 1` deep);
* `capWriteIn_capReadIn_ae`, `capWriteOut_capReadOut_ae`: `b₄₂ ∘ a₂₄` on each cap is the jet lift of `cos² θ`
  (output: conjugated by the jet reflection `jetSign`); targets `capWriteInY_capReadInY_ae`,
  `capWriteOutY_capReadOutY_ae`: multiplication by `cos² θ` (weight ratios and the signs `−1` cancel).
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512

namespace JainFirst.Unconditional.Polygon.Caps.Excision

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Chart
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Centre
open AffineEndRadiiCaps
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

/-! ### Transfer of strip statements to the caps -/

section InputTransfer

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn) (i : Fin (n + 1))
  {L δ ρ : ℝ} (hρ : ρ + 1 < L) (hρ0 : 0 ≤ ρ)
  {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  {form : SmoothTwoForm IM M} (K₀ : Perturbation (form := form) (inputCapDomain d))

local notation "Kc" => capPerturbation K₀ (shiftedInputCapEnd R i (L + 1))
local notation "Sc" => inputCapSobolevData R i L δ
local notation "Gc" => CapDisplacement.endInverse (shiftedInputCapDisplacement R i (L + 1))

include hρ hρ0 K₀ in
/-- A statement holding a.e. on the strip holds at `R.chartCoordinate i z` for a.e. cap point `z` of depth `< L + 1`. -/
theorem ae_inputCap_of_ae_strip {P : Point → Prop} (h : ∀ᵐ q ∂μ, P q) :
    ∀ᵐ z ∂(Sc).measure, (R.chartCoordinate i z).1 < L + 1 →
      R.chartCoordinate i z ∈ openStrip ∧ P (R.chartCoordinate i z) := by
  have h₂ := Caps.ae_endImage_of_ae_strip (Kc) 0 (Gc)
    (shiftedInputCapData_valid' R i (δ := δ) (inputCap_L_nonneg hρ hρ0))
    (shiftedInputCapData_cylindrical' R i (L := L) (δ := δ) K₀) (ae_stripShift (L + 1) h)
  filter_upwards [h₂, ae_mem_polygonOpenDisc (Sc)] with z e hz hlt
  obtain ⟨hI, hback, hx⟩ := e (mem_endImage_shiftedInputCapEnd R i hz hlt)
  change (shiftedInputCapEnd R i (L + 1)).toFun ((Gc).toFun z) = z at hback
  rw [shiftedInputCap_chartCoordinate R i hI hback]
  have hO : (Gc).toFun z ∈ openStrip := endInterior_subset_openStrip 0 hI
  exact ⟨hO, hx⟩

end InputTransfer

section OutputTransfer

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)
  {L δ ρ : ℝ} (hρ : ρ + 1 < L) (hρ0 : 0 ≤ ρ)
  {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  {form : SmoothTwoForm IM M} (K₀ : Perturbation (form := form) (outputCapDomain d hn))

local notation "Kc" => capPerturbation K₀ (shiftedOutputCapEnd R (L + 1))
local notation "Sc" => outputCapSobolevData R L δ
local notation "Gc" => CapDisplacement.endInverse (shiftedOutputCapDisplacement R (L + 1))

include hρ hρ0 K₀ in
/-- The output version: cap points of depth `> −(L + 1)`. -/
theorem ae_outputCap_of_ae_strip {P : Point → Prop} (h : ∀ᵐ q ∂μ, P q) :
    ∀ᵐ z ∂(Sc).measure, -(L + 1) < (R.chartCoordinate 0 z).1 →
      R.chartCoordinate 0 z ∈ openStrip ∧ P (R.chartCoordinate 0 z) := by
  have h₂ := Caps.ae_endImage_of_ae_strip (Kc) 0 (Gc)
    (shiftedOutputCapData_valid' R (δ := δ) (inputCap_L_nonneg hρ hρ0))
    (shiftedOutputCapData_cylindrical' R (L := L) (δ := δ) K₀)
    (ae_reflect (ae_stripShift (-(L + 1)) h))
  filter_upwards [h₂, ae_mem_polygonOpenDisc (Sc)] with z e hz hlt
  obtain ⟨hI, hback, hx⟩ := e (mem_endImage_shiftedOutputCapEnd R hz hlt)
  change (shiftedOutputCapEnd R (L + 1)).toFun ((Gc).toFun z) = z at hback
  rw [shiftedOutputCap_chartCoordinate R hI hback]
  refine ⟨?_, hx⟩
  have hO := endInterior_subset_openStrip 0 hI
  have h2 : (stripShift (-(L + 1)) (stripReflect ((Gc).toFun z))).2 = 1 - ((Gc).toFun z).2 := by
    simp [stripShift]
  show (stripShift (-(L + 1)) (stripReflect ((Gc).toFun z))).2 ∈ Ioo (0 : ℝ) 1
  rw [h2]
  exact ⟨by linarith [hO.2], by linarith [hO.1]⟩

end OutputTransfer

/-! ### The selected centre -/

section Selected

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "J₀" => potentialProductStructure Dt
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Jet" => (Fibre × Fibre × Fibre)
local notation "δ⋆" => selectedWeight G φ
local notation "P⋆" => selectedPair G φ
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Sₕ" => harmonicPolygonSobolevData d₀.val hn (selectedWeight G φ)
local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)
local notation "Kd" => FloerGeometry.polygonData (Base) n X d₀.val
local notation "Rh" => harmonicAffineEndRadii d₀.val hn

variable (M : SelectedLocalModel G φ a hn X d₀ x z u) {L : ℝ} (γ : SelectedCapPaths M)
  (c : ExcisionCut M L)

/-- **`b₄₁ ∘ a₁₄`** (strip half of `one₁`): on the image of end `k`, the jet lift of `sin² θ(dep_k)`. -/
theorem stripB₄₁_stripA₁₄_ae (v : M.W) :
    ((stripB₄₁ M c (stripA₁₄ M c v)).val : ℂ → Jet) =ᵐ[(Sₕ).measure] fun w ↦ ∑ k : Fin (n + 1),
      (endImage ((Kd).endChart k)).indicator (fun w ↦ stripFibreJetField
        (windowFrame (decide (k = 0)) (fun s ↦ excisionSin (c.ρ k) s ^ 2)
          (fun _ ↦ ContinuousLinearMap.id ℝ Fibre)) ((Rh).chartCoordinate k w) (v.val w)) w := by
  have hS := (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).1
  have hC := (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).2
  have h := fun k : Fin (n + 1) ↦ Centre.ae_endImage_of_ae_strip (Kd) (Rh) k hS hC
    (selectedEndModel M k).end_eq ((stripA₁₄_ae M c v k).and
      (ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet))
  filter_upwards [stripB₄₁_ae M c (stripA₁₄ M c v), ae_all_iff.2 h] with w e1 e2
  rw [e1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hw : w ∈ endImage ((Kd).endChart k)
  · rw [indicator_of_mem hw, indicator_of_mem hw]
    obtain ⟨hI, hback, hP, hq⟩ := e2 k hw
    rw [hP, indicator_of_mem hI, hback]
    have hsC := (tailFrame_spec (selectedEndModel M k) (polySinCutoff M c k) (selectedEndModel M k).C
      (selectedEndModel M k).C_smooth (endFrame_bound_C (selectedEndModel M k))).1
    have hsCi := (tailFrame_spec (selectedEndModel M k) (polySinCutoff M c k) (selectedEndModel M k).Ci
      (selectedEndModel M k).Ci_smooth (endFrame_bound_Ci (selectedEndModel M k))).1
    have hN : closedStrip ∈ 𝓝 ((Rh).chartCoordinate k w) :=
      mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hq)
        (fun _ h ↦ Ioo_subset_Icc_self h)
    have hd1 : DifferentiableAt ℝ (windowFrame (decide (k = 0)) (excisionSin (c.ρ k))
        (selectedEndModel M k).Ci) ((Rh).chartCoordinate k w) :=
      (hsCi.contDiffAt hN).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (windowFrame (decide (k = 0)) (excisionSin (c.ρ k))
        (selectedEndModel M k).C) ((Rh).chartCoordinate k w) :=
      (hsC.contDiffAt hN).differentiableAt (by simp)
    rw [stripFibreJetField_comp _ _ hd1 hd2,
      stripFibreJetField_congr (windowFrame_comp_sq (decide (k = 0)) (start_lt_ρ_sub_one M c k)
        (sin_tsupport_Ioi M c k) (selectedEndModel M k).Ci (selectedEndModel M k).C
        (fun r hr w ↦ ((selectedEndModel M k).C_inv r hr w).1) hq)]
  · rw [indicator_of_notMem hw, indicator_of_notMem hw]

/-- **`Q.b₄₁ ∘ Q.a₁₄`** (strip half of `one₁`, targets): on the image of end `k`, multiplication by
`sin² θ(dep_k)` (`Ti ∘ T = 1` deep). -/
theorem stripB₄₁Y_stripA₁₄Y_ae (y : PolygonLp (V := Fibre) (Sₕ) 4) :
    (stripB₄₁Y M c (stripA₁₄Y M c y) : ℂ → Fibre) =ᵐ[(Sₕ).measure] fun w ↦ ∑ k : Fin (n + 1),
      (endImage ((Kd).endChart k)).indicator (fun w ↦
        excisionSin (c.ρ k) (signedStripTailLength (decide (k = 0)) ((Rh).chartCoordinate k w)) ^ 2 •
          y w) w := by
  have hS := (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).1
  have hC := (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).2
  have h := fun k : Fin (n + 1) ↦ Centre.ae_endImage_of_ae_strip (Kd) (Rh) k hS hC
    (selectedEndModel M k).end_eq ((stripA₁₄Y_ae M c y k).and
      (ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet))
  filter_upwards [stripB₄₁Y_ae M c (stripA₁₄Y M c y), ae_all_iff.2 h] with w e1 e2
  rw [e1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hw : w ∈ endImage ((Kd).endChart k)
  · rw [indicator_of_mem hw, indicator_of_mem hw]
    obtain ⟨hI, hback, hP, hq⟩ := e2 k hw
    rw [hP, indicator_of_mem hI, hback, windowFrame_apply, windowFrame_apply, map_smul, smul_smul, ← sq]
    by_cases hd : (selectedEndModel M k).start <
        signedStripTailLength (decide (k = 0)) ((Rh).chartCoordinate k w)
    · rw [(selectedEndModel M k).T_inv _ ⟨hd, Ioo_subset_Icc_self hq⟩]
    · have h0 : excisionSin (c.ρ k) (signedStripTailLength (decide (k = 0)) ((Rh).chartCoordinate k w)) = 0 :=
        excisionSin_of_le (by linarith [start_lt_ρ_sub_one M c k, not_lt.1 hd])
      rw [h0]
      simp
  · rw [indicator_of_notMem hw, indicator_of_notMem hw]

/-- **`b₄₂ ∘ a₂₄` on the input cap `j`** (strip half of `one₂`): the jet lift of `cos² θ(s)`. -/
theorem capWriteIn_capReadIn_ae (j : Fin n) (η : selectedInputCapW M j.succ L (γ.inp j)) :
    ((capWriteIn M γ c j (capReadIn M γ c j η)).val : ℂ → Jet)
      =ᵐ[(inputCapSobolevData (Rh) j.succ L (δ⋆)).measure] fun w ↦
      stripFibreJetField (windowFrame false (fun s ↦ excisionCos (c.ρ j.succ) s ^ 2)
        (fun _ ↦ ContinuousLinearMap.id ℝ Fibre)) ((Rh).chartCoordinate j.succ w) (η.val w) := by
  filter_upwards [capWriteIn_ae M γ c j (capReadIn M γ c j η),
    ae_inputCap_of_ae_strip (Rh) j.succ (c.cap j.succ) (c.ρ_nonneg j.succ)
      (inputCapBase (G := G) (φ := φ) X d₀) (capReadIn_ae M γ c j η),
    ae_mem_polygonOpenDisc (inputCapSobolevData (Rh) j.succ L (δ⋆))] with w e1 e2 hw
  rw [e1]
  by_cases hlt : ((Rh).chartCoordinate j.succ w).1 < L + 1
  · obtain ⟨hO, hP⟩ := e2 hlt
    rw [hP, strip_chartCoordinate_of_openDisc (Rh) j.succ hw, map_smul, smul_smul,
      inv_mul_cancel₀ (capStripRatio_pos (Rh) j.succ (Ioo_subset_Icc_self hO)).ne', one_smul,
      stripCosFrame_eq_windowFrame, stripFibreJetField_windowFrame_sq false (contDiff_excisionCos _)]
  · have hge : c.ρ j.succ + 1 < ((Rh).chartCoordinate j.succ w).1 := by linarith [c.cap j.succ]
    rw [stripFibreJetField_stripCosFrame_eq_zero hge, smul_zero,
      stripFibreJetField_cos_sq_eq_zero false (by simpa [signedStripTailLength] using hge)]

/-- **`b₄₂ ∘ a₂₄` on the output cap** (strip half of `one₂`): the jet lift of `cos² θ(−s)`, conjugated by the jet
reflection `jetSign` (the cap frame is `(−∂_s, −∂_t)` in the end coordinates). -/
theorem capWriteOut_capReadOut_ae (η : selectedOutputCapW M L γ.out) :
    ((capWriteOut M γ c (capReadOut M γ c η)).val : ℂ → Jet)
      =ᵐ[(outputCapSobolevData (Rh) L (δ⋆)).measure] fun w ↦
      jetSign (stripFibreJetField (windowFrame true (fun s ↦ excisionCos (c.ρ 0) s ^ 2)
        (fun _ ↦ ContinuousLinearMap.id ℝ Fibre)) ((Rh).chartCoordinate 0 w) (jetSign (η.val w))) := by
  filter_upwards [capWriteOut_ae M γ c (capReadOut M γ c η),
    ae_outputCap_of_ae_strip (Rh) (c.cap 0) (c.ρ_nonneg 0)
      (outputCapBase (G := G) (φ := φ) X d₀ hn) (capReadOut_ae M γ c η),
    ae_mem_polygonOpenDisc (outputCapSobolevData (Rh) L (δ⋆))] with w e1 e2 hw
  rw [e1]
  by_cases hlt : -(L + 1) < ((Rh).chartCoordinate 0 w).1
  · obtain ⟨hO, hP⟩ := e2 hlt
    rw [hP, strip_chartCoordinate_of_openDisc (Rh) 0 hw, map_smul, map_smul, smul_smul,
      inv_mul_cancel₀ (outputCapStripRatio_pos (Rh) (Ioo_subset_Icc_self hO)).ne', one_smul,
      stripCosFrameRev_eq_windowFrame, stripFibreJetField_windowFrame_sq true (contDiff_excisionCos _)]
  · have hge : c.ρ 0 + 1 < -((Rh).chartCoordinate 0 w).1 := by linarith [c.cap 0]
    rw [stripFibreJetField_stripCosFrameRev_eq_zero hge, map_zero, smul_zero,
      stripFibreJetField_cos_sq_eq_zero true (by simpa [signedStripTailLength] using hge), map_zero]

/-- **`Q.b₄₂ ∘ Q.a₂₄` on the input cap `j`**: multiplication by `cos² θ(s)` (the weight ratios cancel). -/
theorem capWriteInY_capReadInY_ae (j : Fin n) (y : selectedInputCapY M j.succ L) :
    (capWriteInY M c j (capReadInY M c j y) : ℂ → Fibre)
      =ᵐ[(inputCapSobolevData (Rh) j.succ L (δ⋆)).measure] fun w ↦
      excisionCos (c.ρ j.succ) ((Rh).chartCoordinate j.succ w).1 ^ 2 • y w := by
  filter_upwards [capWriteInY_ae M c j (capReadInY M c j y),
    ae_inputCap_of_ae_strip (Rh) j.succ (c.cap j.succ) (c.ρ_nonneg j.succ)
      (inputCapBase (G := G) (φ := φ) X d₀) (capReadInY_ae M c j y),
    ae_mem_polygonOpenDisc (inputCapSobolevData (Rh) j.succ L (δ⋆))] with w e1 e2 hw
  rw [e1]
  by_cases hlt : ((Rh).chartCoordinate j.succ w).1 < L + 1
  · obtain ⟨hO, hP⟩ := e2 hlt
    rw [hP, strip_chartCoordinate_of_openDisc (Rh) j.succ hw, smul_smul, smul_smul, smul_smul]
    congr 1
    field_simp [(capStripRatio_pos (Rh) j.succ (L := L) (δ := δ⋆) (Ioo_subset_Icc_self hO)).ne']
  · have hge : c.ρ j.succ + 1 ≤ ((Rh).chartCoordinate j.succ w).1 := by linarith [c.cap j.succ]
    rw [excisionCos_of_ge hge]
    simp

/-- **`Q.b₄₂ ∘ Q.a₂₄` on the output cap**: multiplication by `cos² θ(−s)` (the signs `−1` cancel). -/
theorem capWriteOutY_capReadOutY_ae (y : selectedOutputCapY M L) :
    (capWriteOutY M c (capReadOutY M c y) : ℂ → Fibre)
      =ᵐ[(outputCapSobolevData (Rh) L (δ⋆)).measure] fun w ↦
      excisionCos (c.ρ 0) (-((Rh).chartCoordinate 0 w).1) ^ 2 • y w := by
  filter_upwards [capWriteOutY_ae M c (capReadOutY M c y),
    ae_outputCap_of_ae_strip (Rh) (c.cap 0) (c.ρ_nonneg 0)
      (outputCapBase (G := G) (φ := φ) X d₀ hn) (capReadOutY_ae M c y),
    ae_mem_polygonOpenDisc (outputCapSobolevData (Rh) L (δ⋆))] with w e1 e2 hw
  rw [e1]
  by_cases hlt : -(L + 1) < ((Rh).chartCoordinate 0 w).1
  · obtain ⟨hO, hP⟩ := e2 hlt
    rw [hP, strip_chartCoordinate_of_openDisc (Rh) 0 hw, smul_neg, smul_neg, neg_neg, smul_smul,
      smul_smul, smul_smul]
    congr 1
    field_simp [(outputCapStripRatio_pos (Rh) (L := L) (δ := δ⋆) (Ioo_subset_Icc_self hO)).ne']
  · have hge : c.ρ 0 + 1 ≤ -((Rh).chartCoordinate 0 w).1 := by linarith [c.cap 0]
    rw [excisionCos_of_ge hge]
    simp

end Selected

end JainFirst.Unconditional.Polygon.Caps.Excision
