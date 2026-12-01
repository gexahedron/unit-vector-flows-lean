module

public import JainFirst.Unconditional.Polygon.Caps.Excision.StripCross

/-!
# Strip halves of `cross₂` (node `linear-excision`, item 4)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, the excision proof of (11.9): a polygon field read to
its strip with `sin θ` and written to a cap with `cos θ` is the polygon → cap neck transplant with the cutoff
`cos θ · sin θ` (the weight ratio is `1` on its support).

* `capWriteIn_stripA₁₄`, `capWriteOut_stripA₁₄`, **`stripB₄₂_stripA₁₄`**: sources, with `selectedInputNeckX`,
  `selectedOutputNeckX`;
* `capWriteInY_stripA₁₄Y`, `capWriteOutY_stripA₁₄Y`, **`stripB₄₂Y_stripA₁₄Y`**: targets, with `selectedInputNeckY`,
  `selectedOutputNeckY` (literal frame `T`, output factor `−1`).
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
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


include M in
theorem endChart_chartCoordinate_of_mem {k : Fin (n + 1)} {w : ℂ} (hw : w ∈ Floer.openDisc)
    (hI : (Rh).chartCoordinate k w ∈ endInterior k) :
    ((Kd).endChart k).toFun ((Rh).chartCoordinate k w) = w :=
  ((selectedEndModel M k).end_eq (interior_subset hI)).trans
    ((Rh).chart_chartCoordinate k (DiscBoundaryExpansion.openDisc_subset_surface d₀.val hw))

theorem notMem_neck_of_notMem_endInterior {k : Fin (n + 1)} {w : ℂ}
    (hI : (Rh).chartCoordinate k w ∉ endInterior k) :
    w ∉ capNeckRegion (Rh) k (selectedDeepDepth M k + 1) L := fun h ↦
  hI (capNeckRegion_spec (Rh) k (selectedDeepDepth_add_one_nonneg M k) h).2.1

/-- **`b₄₂ ∘ a₁₄` on the input cap `j`**: the polygon → cap neck transplant with the cutoff `cos θ · sin θ`. -/
theorem capWriteIn_stripA₁₄ (j : Fin n) (v : M.W) :
    capWriteIn M γ c j (stripA₁₄ M c v j.succ) =
      selectedInputNeckX M (Fin.succ_ne_zero j) L (γ.inp j) (a₁ := selectedDeepDepth M j.succ + 1)
        (b₁ := L) le_rfl le_rfl (excisionCosSin (c.ρ j.succ)) (contDiff_excisionCosSin _)
        (cosSin_tsupport M c j.succ) v := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [capWriteIn_ae M γ c j (stripA₁₄ M c v j.succ),
    ae_inputCap_of_ae_strip (Rh) j.succ (c.cap j.succ) (c.ρ_nonneg j.succ)
      (inputCapBase (G := G) (φ := φ) X d₀) (stripA₁₄_ae M c v j.succ),
    selectedInputNeckX_ae M (Fin.succ_ne_zero j) L (γ.inp j) (a₁ := selectedDeepDepth M j.succ + 1)
      (b₁ := L) le_rfl le_rfl (contDiff_excisionCosSin _) (cosSin_tsupport M c j.succ) v,
    ae_mem_polygonOpenDisc (inputCapSobolevData (Rh) j.succ L (δ⋆))] with w e1 e2 e3 hw
  rw [e1, e3]
  have hd : decide (j.succ = (0 : Fin (n + 1))) = false := by simp [Fin.succ_ne_zero]
  by_cases hlt : ((Rh).chartCoordinate j.succ w).1 < L + 1
  · obtain ⟨hO, hP⟩ := e2 hlt
    rw [hP]
    by_cases hI : (Rh).chartCoordinate j.succ w ∈ endInterior j.succ
    · rw [indicator_of_mem hI, endChart_chartCoordinate_of_mem M hw hI, hd]
      have hN : closedStrip ∈ 𝓝 ((Rh).chartCoordinate j.succ w) :=
        mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hO) (fun _ h ↦ Ioo_subset_Icc_self h)
      have hsC := (tailFrame_spec (selectedEndModel M j.succ) (polySinCutoff M c j.succ)
        (selectedEndModel M j.succ).C (selectedEndModel M j.succ).C_smooth
        (endFrame_bound_C (selectedEndModel M j.succ))).1
      have hd1 : DifferentiableAt ℝ (windowFrame (decide (j.succ = 0)) (excisionSin (c.ρ j.succ))
          (selectedEndModel M j.succ).C) ((Rh).chartCoordinate j.succ w) :=
        (hsC.contDiffAt hN).differentiableAt (by simp)
      rw [hd] at hd1
      rw [stripCosFrame_eq_windowFrame, stripFibreJetField_comp _ _
          (differentiable_windowFrame_id (V := Fibre) false (contDiff_excisionCos _) _) hd1,
        show (fun r ↦ (windowFrame false (excisionCos (c.ρ j.succ)) (fun _ ↦ ContinuousLinearMap.id ℝ Fibre)
            r).comp (windowFrame false (excisionSin (c.ρ j.succ)) (selectedEndModel M j.succ).C r)) =
          windowFrame false (excisionCosSin (c.ρ j.succ)) (selectedEndModel M j.succ).C from
          funext (windowFrame_comp_scalar_left (V := Fibre) false _ _ _)]
      have hratio : (capStripRatio (Rh) j.succ (L := L) (δ := δ⋆) ((Rh).chartCoordinate j.succ w))⁻¹ •
          stripFibreJetField (windowFrame false (excisionCosSin (c.ρ j.succ)) (selectedEndModel M j.succ).C)
            ((Rh).chartCoordinate j.succ w) (v.val w) =
          stripFibreJetField (windowFrame false (excisionCosSin (c.ρ j.succ)) (selectedEndModel M j.succ).C)
            ((Rh).chartCoordinate j.succ w) (v.val w) := by
        by_cases hs : signedStripTailLength false ((Rh).chartCoordinate j.succ w) ∈
            tsupport (excisionCosSin (c.ρ j.succ))
        · have hw' := tsupport_excisionCosSin_subset hs
          simp only [signedStripTailLength, Bool.false_eq_true, ↓reduceIte] at hw'
          rw [capStripRatio_eq_one (Rh) j.succ (Ioo_subset_Icc_self hO)
            (by linarith [hw'.1, c.one_le_ρ j.succ]) (by linarith [hw'.2, c.cap j.succ]), inv_one, one_smul]
        · rw [stripFibreJetField_windowFrame_eq_zero false _ hs, smul_zero]
      rw [hratio]
      by_cases hNk : w ∈ capNeckRegion (Rh) j.succ (selectedDeepDepth M j.succ + 1) L
      · rw [indicator_of_mem hNk]
      · rw [indicator_of_notMem hNk]
        have := cosSin_jet_eq_zero_of_notMem M c j.succ hw hNk (selectedEndModel M j.succ).C (v.val w)
        rw [hd] at this
        exact this
    · rw [indicator_of_notMem hI, map_zero, smul_zero,
        indicator_of_notMem (notMem_neck_of_notMem_endInterior M hI)]
  · have hge : c.ρ j.succ + 1 < ((Rh).chartCoordinate j.succ w).1 := by linarith [c.cap j.succ]
    rw [stripFibreJetField_stripCosFrame_eq_zero hge, smul_zero, indicator_of_notMem]
    rintro ⟨-, -, h2⟩
    rw [hd] at h2
    simp only [signedStripTailLength, Bool.false_eq_true, ↓reduceIte] at h2
    linarith

/-- **`b₄₂ ∘ a₁₄` on the output cap**: the polygon → output cap neck transplant with the cutoff `cos θ · sin θ`. -/
theorem capWriteOut_stripA₁₄ (v : M.W) :
    capWriteOut M γ c (stripA₁₄ M c v 0) =
      selectedOutputNeckX M L γ.out (a₁ := selectedDeepDepth M 0 + 1) (b₁ := L) le_rfl le_rfl
        (excisionCosSin (c.ρ 0)) (contDiff_excisionCosSin _) (cosSin_tsupport M c 0) v := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [capWriteOut_ae M γ c (stripA₁₄ M c v 0),
    ae_outputCap_of_ae_strip (Rh) (c.cap 0) (c.ρ_nonneg 0)
      (outputCapBase (G := G) (φ := φ) X d₀ hn) (stripA₁₄_ae M c v 0),
    selectedOutputNeckX_ae M L γ.out (a₁ := selectedDeepDepth M 0 + 1) (b₁ := L) le_rfl le_rfl
      (contDiff_excisionCosSin _) (cosSin_tsupport M c 0) v,
    ae_mem_polygonOpenDisc (outputCapSobolevData (Rh) L (δ⋆))] with w e1 e2 e3 hw
  rw [e1, e3]
  have hd : decide ((0 : Fin (n + 1)) = 0) = true := by simp
  by_cases hlt : -(L + 1) < ((Rh).chartCoordinate 0 w).1
  · obtain ⟨hO, hP⟩ := e2 hlt
    rw [hP]
    by_cases hI : (Rh).chartCoordinate 0 w ∈ endInterior (0 : Fin (n + 1))
    · rw [indicator_of_mem hI, endChart_chartCoordinate_of_mem M hw hI, hd]
      have hN : closedStrip ∈ 𝓝 ((Rh).chartCoordinate 0 w) :=
        mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hO) (fun _ h ↦ Ioo_subset_Icc_self h)
      have hsC := (tailFrame_spec (selectedEndModel M 0) (polySinCutoff M c 0)
        (selectedEndModel M 0).C (selectedEndModel M 0).C_smooth (endFrame_bound_C (selectedEndModel M 0))).1
      have hd1 : DifferentiableAt ℝ (windowFrame (decide ((0 : Fin (n + 1)) = 0)) (excisionSin (c.ρ 0))
          (selectedEndModel M 0).C) ((Rh).chartCoordinate 0 w) :=
        (hsC.contDiffAt hN).differentiableAt (by simp)
      rw [hd] at hd1
      rw [stripCosFrameRev_eq_windowFrame, stripFibreJetField_comp _ _
          (differentiable_windowFrame_id (V := Fibre) true (contDiff_excisionCos _) _) hd1,
        show (fun r ↦ (windowFrame true (excisionCos (c.ρ 0)) (fun _ ↦ ContinuousLinearMap.id ℝ Fibre)
            r).comp (windowFrame true (excisionSin (c.ρ 0)) (selectedEndModel M 0).C r)) =
          windowFrame true (excisionCosSin (c.ρ 0)) (selectedEndModel M 0).C from
          funext (windowFrame_comp_scalar_left (V := Fibre) true _ _ _)]
      have hratio : (outputCapStripRatio (Rh) (L := L) (δ := δ⋆) ((Rh).chartCoordinate 0 w))⁻¹ •
          jetSign (stripFibreJetField (windowFrame true (excisionCosSin (c.ρ 0)) (selectedEndModel M 0).C)
            ((Rh).chartCoordinate 0 w) (v.val w)) =
          jetSign (stripFibreJetField (windowFrame true (excisionCosSin (c.ρ 0)) (selectedEndModel M 0).C)
            ((Rh).chartCoordinate 0 w) (v.val w)) := by
        by_cases hs : signedStripTailLength true ((Rh).chartCoordinate 0 w) ∈ tsupport (excisionCosSin (c.ρ 0))
        · have hw' := tsupport_excisionCosSin_subset hs
          simp only [signedStripTailLength, ↓reduceIte] at hw'
          rw [outputCapStripRatio_eq_one (Rh) (Ioo_subset_Icc_self hO)
            (by linarith [hw'.1, c.one_le_ρ 0]) (by linarith [hw'.2, c.cap 0]), inv_one, one_smul]
        · rw [stripFibreJetField_windowFrame_eq_zero true _ hs, map_zero, smul_zero]
      rw [hratio]
      by_cases hNk : w ∈ capNeckRegion (Rh) 0 (selectedDeepDepth M 0 + 1) L
      · rw [indicator_of_mem hNk]
      · rw [indicator_of_notMem hNk]
        have := cosSin_jet_eq_zero_of_notMem M c 0 hw hNk (selectedEndModel M 0).C (v.val w)
        rw [hd] at this
        rw [this, map_zero]
    · rw [indicator_of_notMem hI, map_zero, map_zero, smul_zero,
        indicator_of_notMem (notMem_neck_of_notMem_endInterior M hI)]
  · have hge : c.ρ 0 + 1 < -((Rh).chartCoordinate 0 w).1 := by linarith [c.cap 0]
    rw [stripFibreJetField_stripCosFrameRev_eq_zero hge, map_zero, smul_zero, indicator_of_notMem]
    rintro ⟨-, -, h2⟩
    rw [hd] at h2
    simp only [signedStripTailLength, ↓reduceIte] at h2
    linarith

/-- **The strip half of `cross₂`, sources**: `R.b₄₂ ∘ R.a₁₄` is the pair of polygon → cap neck transplants with the
cutoff `cos θ · sin θ` (output cap, and every input cap). -/
theorem stripB₄₂_stripA₁₄ :
    (stripB₄₂ M γ c).comp (stripA₁₄ M c) =
      (selectedOutputNeckX M L γ.out (a₁ := selectedDeepDepth M 0 + 1) (b₁ := L) le_rfl le_rfl
          (excisionCosSin (c.ρ 0)) (contDiff_excisionCosSin _) (cosSin_tsupport M c 0)).prod
        (ContinuousLinearMap.pi fun j : Fin n ↦ selectedInputNeckX M (Fin.succ_ne_zero j) L (γ.inp j)
          (a₁ := selectedDeepDepth M j.succ + 1) (b₁ := L) le_rfl le_rfl (excisionCosSin (c.ρ j.succ))
          (contDiff_excisionCosSin _) (cosSin_tsupport M c j.succ)) :=
  ContinuousLinearMap.ext fun v ↦ Prod.ext (capWriteOut_stripA₁₄ M γ c v)
    (funext fun j ↦ capWriteIn_stripA₁₄ M γ c j v)

/-! ### Targets -/

/-- **`Q.b₄₂ ∘ Q.a₁₄` on the input cap `j`**: the target neck transplant polygon → cap with `cos θ · sin θ`. -/
theorem capWriteInY_stripA₁₄Y (j : Fin n) (y : PolygonLp (V := Fibre) (Sₕ) 4) :
    capWriteInY M c j (stripA₁₄Y M c y j.succ) =
      selectedInputNeckY M (Fin.succ_ne_zero j) L (γ.inp j) (a₁ := selectedDeepDepth M j.succ + 1)
        (b₁ := L) le_rfl le_rfl (excisionCosSin (c.ρ j.succ)) (contDiff_excisionCosSin _)
        (cosSin_tsupport M c j.succ) y := by
  apply Lp.ext
  filter_upwards [capWriteInY_ae M c j (stripA₁₄Y M c y j.succ),
    ae_inputCap_of_ae_strip (Rh) j.succ (c.cap j.succ) (c.ρ_nonneg j.succ)
      (inputCapBase (G := G) (φ := φ) X d₀) (stripA₁₄Y_ae M c y j.succ),
    selectedInputNeckY_ae M (Fin.succ_ne_zero j) L (γ.inp j) (a₁ := selectedDeepDepth M j.succ + 1)
      (b₁ := L) le_rfl le_rfl (contDiff_excisionCosSin _) (cosSin_tsupport M c j.succ) y,
    ae_mem_polygonOpenDisc (inputCapSobolevData (Rh) j.succ L (δ⋆))] with w e1 e2 e3 hw
  rw [e1, e3]
  have hd : decide (j.succ = (0 : Fin (n + 1))) = false := by simp [Fin.succ_ne_zero]
  have hsf : signedStripTailLength false ((Rh).chartCoordinate j.succ w) = ((Rh).chartCoordinate j.succ w).1 := by
    simp [signedStripTailLength]
  by_cases hlt : ((Rh).chartCoordinate j.succ w).1 < L + 1
  · obtain ⟨hO, hP⟩ := e2 hlt
    rw [hP]
    by_cases hI : (Rh).chartCoordinate j.succ w ∈ endInterior j.succ
    · rw [indicator_of_mem hI, endChart_chartCoordinate_of_mem M hw hI, hd, windowFrame_apply,
        hsf, smul_smul, smul_smul]
      have hr : (capStripRatio (Rh) j.succ (L := L) (δ := δ⋆) ((Rh).chartCoordinate j.succ w))⁻¹ *
          (excisionCos (c.ρ j.succ) ((Rh).chartCoordinate j.succ w).1 *
            excisionSin (c.ρ j.succ) ((Rh).chartCoordinate j.succ w).1) =
          excisionCosSin (c.ρ j.succ) ((Rh).chartCoordinate j.succ w).1 := by
        by_cases hs : ((Rh).chartCoordinate j.succ w).1 ∈ Icc (c.ρ j.succ) (c.ρ j.succ + 1)
        · rw [capStripRatio_eq_one (Rh) j.succ (Ioo_subset_Icc_self hO)
            (by linarith [hs.1, c.one_le_ρ j.succ]) (by linarith [hs.2, c.cap j.succ]), inv_one, one_mul]
          rfl
        · have h0 := excisionCosSin_eq_zero_of_notMem hs
          rw [excisionCosSin] at h0
          rw [h0, mul_zero, excisionCosSin, h0]
      rw [mul_assoc, hr]
      by_cases hNk : w ∈ capNeckRegion (Rh) j.succ (selectedDeepDepth M j.succ + 1) L
      · rw [indicator_of_mem hNk, one_smul, windowFrame_apply, hsf]
      · rw [indicator_of_notMem hNk]
        have hs : ((Rh).chartCoordinate j.succ w).1 ∉ Icc (c.ρ j.succ) (c.ρ j.succ + 1) := fun h ↦ hNk ⟨hw,
          by rw [hd, hsf]; linarith [h.1, c.deep j.succ], by rw [hd, hsf]; linarith [h.2, c.cap j.succ]⟩
        rw [excisionCosSin_eq_zero_of_notMem hs, zero_smul]
    · rw [indicator_of_notMem hI, smul_zero, smul_zero,
        indicator_of_notMem (notMem_neck_of_notMem_endInterior M hI)]
  · have hge : c.ρ j.succ + 1 ≤ ((Rh).chartCoordinate j.succ w).1 := by linarith [c.cap j.succ]
    rw [excisionCos_of_ge hge, zero_smul, smul_zero, indicator_of_notMem]
    rintro ⟨-, -, h2⟩
    rw [hd, hsf] at h2
    linarith

/-- **`Q.b₄₂ ∘ Q.a₁₄` on the output cap**: the target neck transplant polygon → output cap (factor `−1`). -/
theorem capWriteOutY_stripA₁₄Y (y : PolygonLp (V := Fibre) (Sₕ) 4) :
    capWriteOutY M c (stripA₁₄Y M c y 0) =
      selectedOutputNeckY M L γ.out (a₁ := selectedDeepDepth M 0 + 1) (b₁ := L) le_rfl le_rfl
        (excisionCosSin (c.ρ 0)) (contDiff_excisionCosSin _) (cosSin_tsupport M c 0) y := by
  apply Lp.ext
  filter_upwards [capWriteOutY_ae M c (stripA₁₄Y M c y 0),
    ae_outputCap_of_ae_strip (Rh) (c.cap 0) (c.ρ_nonneg 0)
      (outputCapBase (G := G) (φ := φ) X d₀ hn) (stripA₁₄Y_ae M c y 0),
    selectedOutputNeckY_ae M L γ.out (a₁ := selectedDeepDepth M 0 + 1) (b₁ := L) le_rfl le_rfl
      (contDiff_excisionCosSin _) (cosSin_tsupport M c 0) y,
    ae_mem_polygonOpenDisc (outputCapSobolevData (Rh) L (δ⋆))] with w e1 e2 e3 hw
  rw [e1, e3]
  have hd : decide ((0 : Fin (n + 1)) = 0) = true := by simp
  have hst : signedStripTailLength true ((Rh).chartCoordinate 0 w) = -((Rh).chartCoordinate 0 w).1 := by
    simp [signedStripTailLength]
  by_cases hlt : -(L + 1) < ((Rh).chartCoordinate 0 w).1
  · obtain ⟨hO, hP⟩ := e2 hlt
    rw [hP]
    by_cases hI : (Rh).chartCoordinate 0 w ∈ endInterior (0 : Fin (n + 1))
    · rw [indicator_of_mem hI, endChart_chartCoordinate_of_mem M hw hI, hd, windowFrame_apply,
        hst, smul_smul, smul_smul]
      have hr : (outputCapStripRatio (Rh) (L := L) (δ := δ⋆) ((Rh).chartCoordinate 0 w))⁻¹ *
          (excisionCos (c.ρ 0) (-((Rh).chartCoordinate 0 w).1) *
            excisionSin (c.ρ 0) (-((Rh).chartCoordinate 0 w).1)) =
          excisionCosSin (c.ρ 0) (-((Rh).chartCoordinate 0 w).1) := by
        by_cases hs : -((Rh).chartCoordinate 0 w).1 ∈ Icc (c.ρ 0) (c.ρ 0 + 1)
        · rw [outputCapStripRatio_eq_one (Rh) (Ioo_subset_Icc_self hO)
            (by linarith [hs.1, c.one_le_ρ 0]) (by linarith [hs.2, c.cap 0]), inv_one, one_mul]
          rfl
        · have h0 := excisionCosSin_eq_zero_of_notMem hs
          rw [excisionCosSin] at h0
          rw [h0, mul_zero, excisionCosSin, h0]
      rw [mul_assoc, hr]
      by_cases hNk : w ∈ capNeckRegion (Rh) 0 (selectedDeepDepth M 0 + 1) L
      · rw [indicator_of_mem hNk, windowFrame_apply, hst, smul_smul, neg_one_mul, neg_smul]
      · rw [indicator_of_notMem hNk]
        have hs : -((Rh).chartCoordinate 0 w).1 ∉ Icc (c.ρ 0) (c.ρ 0 + 1) := fun h ↦ hNk ⟨hw,
          by rw [hd, hst]; linarith [h.1, c.deep 0], by rw [hd, hst]; linarith [h.2, c.cap 0]⟩
        rw [excisionCosSin_eq_zero_of_notMem hs, zero_smul, neg_zero]
    · rw [indicator_of_notMem hI, smul_zero, smul_zero, neg_zero,
        indicator_of_notMem (notMem_neck_of_notMem_endInterior M hI)]
  · have hge : c.ρ 0 + 1 ≤ -((Rh).chartCoordinate 0 w).1 := by linarith [c.cap 0]
    rw [excisionCos_of_ge hge, zero_smul, smul_zero, neg_zero, indicator_of_notMem]
    rintro ⟨-, -, h2⟩
    rw [hd, hst] at h2
    linarith

/-- **The strip half of `cross₂`, targets**: `Q.b₄₂ ∘ Q.a₁₄` is the pair of target polygon → cap neck transplants
with the cutoff `cos θ · sin θ` (literal `T`, output factor `−1`). -/
theorem stripB₄₂Y_stripA₁₄Y :
    (stripB₄₂Y M c).comp (stripA₁₄Y M c) =
      (selectedOutputNeckY M L γ.out (a₁ := selectedDeepDepth M 0 + 1) (b₁ := L) le_rfl le_rfl
          (excisionCosSin (c.ρ 0)) (contDiff_excisionCosSin _) (cosSin_tsupport M c 0)).prod
        (ContinuousLinearMap.pi fun j : Fin n ↦ selectedInputNeckY M (Fin.succ_ne_zero j) L (γ.inp j)
          (a₁ := selectedDeepDepth M j.succ + 1) (b₁ := L) le_rfl le_rfl (excisionCosSin (c.ρ j.succ))
          (contDiff_excisionCosSin _) (cosSin_tsupport M c j.succ)) :=
  ContinuousLinearMap.ext fun y ↦ Prod.ext (capWriteOutY_stripA₁₄Y M γ c y)
    (funext fun j ↦ capWriteInY_stripA₁₄Y M γ c j y)

end Selected

end JainFirst.Unconditional.Polygon.Caps.Excision
