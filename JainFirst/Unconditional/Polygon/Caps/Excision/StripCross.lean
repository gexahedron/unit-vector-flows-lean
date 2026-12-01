module

public import JainFirst.Unconditional.Polygon.Caps.Excision.StripHalves

/-!
# Strip halves of `cross₁` (node `linear-excision`, item 4)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, the excision proof of (11.9): a cap field read to its
strip with `cos θ` and written to the polygon with `sin θ` is the cap → polygon neck transplant with the cutoff
`cos θ · sin θ` (the weight ratio is `1` on its support `ρ ≤ dep ≤ ρ + 1 ⊂ [1, L]`).

* `endWriteX_capReadIn`, `endWriteX_capReadOut`: per cap, equality with `selectedInputNeckXInv`,
  `selectedOutputNeckXInv` at the cutoff `excisionCosSin (c.ρ k)` on the window `(selectedDeepDepth M k + 1, L)`;
* **`stripB₄₁_stripA₂₄`**: `b₄₁ ∘ a₂₄ = XInv_out ∘ fst + ∑_j XInv_j ∘ proj_j ∘ snd` (sources);
* `endWriteY_capReadInY`, `endWriteY_capReadOutY`, **`stripB₄₁Y_stripA₂₄Y`**: the same on targets with
  `selectedInputNeckYInv`, `selectedOutputNeckYInv` (literal frame `Ti`, output factor `−1`).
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

section Generic

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A window frame whose depth lies outside the support of its cutoff has zero jet lift. -/
theorem stripFibreJetField_windowFrame_eq_zero (out : Bool) {χ : ℝ → ℝ} (A : Point → V →L[ℝ] V)
    {q : Point} (hq : signedStripTailLength out q ∉ tsupport χ) (j : V × V × V) :
    stripFibreJetField (windowFrame out χ A) q j = 0 := by
  have hz : stripFibreJetField (windowFrame out χ A) q = 0 := by
    rw [stripFibreJetField_congr (windowFrame_eventually_zero out A hq)]
    refine ContinuousLinearMap.ext fun j ↦ ?_
    simp [stripFibreJetField_apply]
  rw [hz]
  rfl

/-- A window frame composed with a scalar window frame. -/
theorem windowFrame_comp_scalar_right (out : Bool) (χ ψ : ℝ → ℝ) (A : Point → V →L[ℝ] V) (r : Point) :
    (windowFrame out χ A r).comp (windowFrame out ψ (fun _ ↦ ContinuousLinearMap.id ℝ V) r) =
      windowFrame out (fun s ↦ ψ s * χ s) A r := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, windowFrame_apply, windowFrame_apply, windowFrame_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_smul, mul_comm]

/-- A scalar window frame composed with a window frame. -/
theorem windowFrame_comp_scalar_left (out : Bool) (χ ψ : ℝ → ℝ) (A : Point → V →L[ℝ] V) (r : Point) :
    (windowFrame out ψ (fun _ ↦ ContinuousLinearMap.id ℝ V) r).comp (windowFrame out χ A r) =
      windowFrame out (fun s ↦ ψ s * χ s) A r := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, windowFrame_apply, windowFrame_apply, windowFrame_apply,
    ContinuousLinearMap.id_apply, smul_smul]

end Generic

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

/-- The product cutoff `cos θ · sin θ` lives in the neck window `(selectedDeepDepth M k + 1, L)`. -/
theorem cosSin_tsupport (k : Fin (n + 1)) :
    tsupport (excisionCosSin (c.ρ k)) ⊆ Ioo (selectedDeepDepth M k + 1) L :=
  tsupport_excisionCosSin_subset_Ioo (c.deep k) (c.cap k)

include M in
/-- The neck region of end `k` lies in the image of the polygon end `k`. -/
theorem capNeckRegion_subset_endImage (k : Fin (n + 1)) {a₁ b₁ : ℝ} (ha : 0 ≤ a₁) :
    capNeckRegion (Rh) k a₁ b₁ ⊆ endImage ((Kd).endChart k) := fun w hw ↦ by
  obtain ⟨-, hI, hqz, -⟩ := capNeckRegion_spec (Rh) k ha hw
  rw [endImage_eq_image]
  exact ⟨_, hI, ((selectedEndModel M k).end_eq (interior_subset hI)).trans hqz⟩

theorem selectedDeepDepth_add_one_nonneg (k : Fin (n + 1)) : 0 ≤ selectedDeepDepth M k + 1 :=
  (selectedEndModel M k).start_nonneg.trans (selectedDeep_start_lt M k le_rfl).le

/-- On an end image, outside the neck region of the window, the `cos θ · sin θ` frame has zero jet lift. -/
theorem cosSin_jet_eq_zero_of_notMem (k : Fin (n + 1)) {w : ℂ} (hw : w ∈ Floer.openDisc)
    (hN : w ∉ capNeckRegion (Rh) k (selectedDeepDepth M k + 1) L) (A : Point → Fibre →L[ℝ] Fibre)
    (j : Jet) :
    stripFibreJetField (windowFrame (decide (k = 0)) (excisionCosSin (c.ρ k)) A)
      ((Rh).chartCoordinate k w) j = 0 :=
  stripFibreJetField_windowFrame_eq_zero _ A (fun h ↦ hN ⟨hw, (cosSin_tsupport M c k h).1,
    (cosSin_tsupport M c k h).2⟩) j

/-- **`b₄₁ ∘ a₂₄` on the input cap `j`**: the cap → polygon neck transplant with the cutoff `cos θ · sin θ`. -/
theorem endWriteX_capReadIn (j : Fin n) (η : selectedInputCapW M j.succ L (γ.inp j)) :
    endWriteX (selectedEndModel M j.succ) (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).1 (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).2 (polySinCutoff M c j.succ) (capReadIn M γ c j η) =
      selectedInputNeckXInv M (Fin.succ_ne_zero j) L (γ.inp j) (a₁ := selectedDeepDepth M j.succ + 1)
        (b₁ := L) le_rfl le_rfl (excisionCosSin (c.ρ j.succ)) (contDiff_excisionCosSin _)
        (cosSin_tsupport M c j.succ) η := by
  apply Subtype.ext
  apply Lp.ext
  have hR := Centre.ae_endImage_of_ae_strip (Kd) (Rh) j.succ (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).1 (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).2 (selectedEndModel M j.succ).end_eq
    (capReadIn_ae M γ c j η)
  filter_upwards [endWriteX_ae (selectedEndModel M j.succ) (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).1 (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).2 (polySinCutoff M c j.succ)
      (capReadIn M γ c j η),
    selectedInputNeckXInv_ae M (Fin.succ_ne_zero j) L (γ.inp j) (a₁ := selectedDeepDepth M j.succ + 1)
      (b₁ := L) le_rfl le_rfl (contDiff_excisionCosSin _) (cosSin_tsupport M c j.succ) η,
    hR, ae_mem_polygonOpenDisc (Sₕ)] with w e1 e2 e3 hw
  rw [e1, e2]
  have hd : decide (j.succ = (0 : Fin (n + 1))) = false := by simp [Fin.succ_ne_zero]
  by_cases hE : w ∈ endImage ((Kd).endChart j.succ)
  · obtain ⟨hI, -, hP⟩ := e3 hE
    rw [indicator_of_mem hE, hP, strip_chartCoordinate_of_openDisc (Rh) j.succ hw]
    set p := (Rh).chartCoordinate j.succ w
    have hqO : p ∈ openStrip := endInterior_subset_openStrip _ hI
    have hN : closedStrip ∈ 𝓝 p :=
      mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hqO) (fun _ h ↦ Ioo_subset_Icc_self h)
    have hsCi := (tailFrame_spec (selectedEndModel M j.succ) (polySinCutoff M c j.succ)
      (selectedEndModel M j.succ).Ci (selectedEndModel M j.succ).Ci_smooth
      (endFrame_bound_Ci (selectedEndModel M j.succ))).1
    have hd1 : DifferentiableAt ℝ (windowFrame (decide (j.succ = 0)) (excisionSin (c.ρ j.succ))
        (selectedEndModel M j.succ).Ci) p := (hsCi.contDiffAt hN).differentiableAt (by simp)
    rw [hd] at hd1 ⊢
    have hval : stripFibreJetField (windowFrame false (excisionSin (c.ρ j.succ)) (selectedEndModel M j.succ).Ci) p
        (capStripRatio (Rh) j.succ (L := L) (δ := δ⋆) p •
          stripFibreJetField (stripCosFrame (c.ρ j.succ)) p (η.val w)) =
        capStripRatio (Rh) j.succ (L := L) (δ := δ⋆) p •
          stripFibreJetField (windowFrame false (excisionCosSin (c.ρ j.succ)) (selectedEndModel M j.succ).Ci) p
            (η.val w) := by
      rw [map_smul, stripCosFrame_eq_windowFrame,
        stripFibreJetField_comp _ _ hd1 (differentiable_windowFrame_id (V := Fibre) false (contDiff_excisionCos _) p)]
      rw [show (fun r ↦ (windowFrame false (excisionSin (c.ρ j.succ)) (selectedEndModel M j.succ).Ci r).comp
          (windowFrame false (excisionCos (c.ρ j.succ)) (fun _ ↦ ContinuousLinearMap.id ℝ Fibre) r)) =
          windowFrame false (excisionCosSin (c.ρ j.succ)) (selectedEndModel M j.succ).Ci from
        funext (windowFrame_comp_scalar_right (V := Fibre) false _ _ _)]
    rw [polySinCutoff_χ, hval]
    have hratio : capStripRatio (Rh) j.succ (L := L) (δ := δ⋆) p •
        stripFibreJetField (windowFrame false (excisionCosSin (c.ρ j.succ)) (selectedEndModel M j.succ).Ci) p
          (η.val w) =
        stripFibreJetField (windowFrame false (excisionCosSin (c.ρ j.succ)) (selectedEndModel M j.succ).Ci) p
          (η.val w) := by
      by_cases hs : signedStripTailLength false p ∈ tsupport (excisionCosSin (c.ρ j.succ))
      · have hw' := tsupport_excisionCosSin_subset hs
        simp only [signedStripTailLength, Bool.false_eq_true, ↓reduceIte] at hw'
        rw [capStripRatio_eq_one (Rh) j.succ (Ioo_subset_Icc_self hqO)
          (by linarith [hw'.1, c.one_le_ρ j.succ]) (by linarith [hw'.2, c.cap j.succ]), one_smul]
      · rw [stripFibreJetField_windowFrame_eq_zero false _ hs, smul_zero]
    rw [hratio]
    by_cases hNk : w ∈ capNeckRegion (Rh) j.succ (selectedDeepDepth M j.succ + 1) L
    · rw [indicator_of_mem hNk]
    · rw [indicator_of_notMem hNk]
      have := cosSin_jet_eq_zero_of_notMem M c j.succ hw hNk (selectedEndModel M j.succ).Ci (η.val w)
      rw [hd] at this
      exact this
  · rw [indicator_of_notMem hE, indicator_of_notMem fun h ↦
      hE (capNeckRegion_subset_endImage M j.succ (selectedDeepDepth_add_one_nonneg M j.succ) h)]

/-- **`b₄₁ ∘ a₂₄` on the output cap**: the output cap → polygon neck transplant with the cutoff `cos θ · sin θ`. -/
theorem endWriteX_capReadOut (η : selectedOutputCapW M L γ.out) :
    endWriteX (selectedEndModel M 0) (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).1 (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).2 (polySinCutoff M c 0) (capReadOut M γ c η) =
      selectedOutputNeckXInv M L γ.out (a₁ := selectedDeepDepth M 0 + 1) (b₁ := L) le_rfl le_rfl
        (excisionCosSin (c.ρ 0)) (contDiff_excisionCosSin _) (cosSin_tsupport M c 0) η := by
  apply Subtype.ext
  apply Lp.ext
  have hR := Centre.ae_endImage_of_ae_strip (Kd) (Rh) 0 (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).1 (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).2 (selectedEndModel M 0).end_eq
    (capReadOut_ae M γ c η)
  filter_upwards [endWriteX_ae (selectedEndModel M 0) (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).1 (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).2 (polySinCutoff M c 0) (capReadOut M γ c η),
    selectedOutputNeckXInv_ae M L γ.out (a₁ := selectedDeepDepth M 0 + 1) (b₁ := L) le_rfl le_rfl
      (contDiff_excisionCosSin _) (cosSin_tsupport M c 0) η,
    hR, ae_mem_polygonOpenDisc (Sₕ)] with w e1 e2 e3 hw
  rw [e1, e2]
  have hd : decide ((0 : Fin (n + 1)) = 0) = true := by simp
  by_cases hE : w ∈ endImage ((Kd).endChart 0)
  · obtain ⟨hI, -, hP⟩ := e3 hE
    rw [indicator_of_mem hE, hP, strip_chartCoordinate_of_openDisc (Rh) 0 hw]
    set p := (Rh).chartCoordinate 0 w
    have hqO : p ∈ openStrip := endInterior_subset_openStrip _ hI
    have hN : closedStrip ∈ 𝓝 p :=
      mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hqO) (fun _ h ↦ Ioo_subset_Icc_self h)
    have hsCi := (tailFrame_spec (selectedEndModel M 0) (polySinCutoff M c 0)
      (selectedEndModel M 0).Ci (selectedEndModel M 0).Ci_smooth (endFrame_bound_Ci (selectedEndModel M 0))).1
    have hd1 : DifferentiableAt ℝ (windowFrame (decide ((0 : Fin (n + 1)) = 0)) (excisionSin (c.ρ 0))
        (selectedEndModel M 0).Ci) p := (hsCi.contDiffAt hN).differentiableAt (by simp)
    rw [hd] at hd1 ⊢
    have hval : stripFibreJetField (windowFrame true (excisionSin (c.ρ 0)) (selectedEndModel M 0).Ci) p
        (outputCapStripRatio (Rh) (L := L) (δ := δ⋆) p •
          stripFibreJetField (stripCosFrameRev (c.ρ 0)) p (jetSign (η.val w))) =
        outputCapStripRatio (Rh) (L := L) (δ := δ⋆) p •
          stripFibreJetField (windowFrame true (excisionCosSin (c.ρ 0)) (selectedEndModel M 0).Ci) p
            (jetSign (η.val w)) := by
      rw [map_smul, stripCosFrameRev_eq_windowFrame,
        stripFibreJetField_comp _ _ hd1 (differentiable_windowFrame_id (V := Fibre) true (contDiff_excisionCos _) p)]
      rw [show (fun r ↦ (windowFrame true (excisionSin (c.ρ 0)) (selectedEndModel M 0).Ci r).comp
          (windowFrame true (excisionCos (c.ρ 0)) (fun _ ↦ ContinuousLinearMap.id ℝ Fibre) r)) =
          windowFrame true (excisionCosSin (c.ρ 0)) (selectedEndModel M 0).Ci from
        funext (windowFrame_comp_scalar_right (V := Fibre) true _ _ _)]
    rw [polySinCutoff_χ, hval]
    have hratio : outputCapStripRatio (Rh) (L := L) (δ := δ⋆) p •
        stripFibreJetField (windowFrame true (excisionCosSin (c.ρ 0)) (selectedEndModel M 0).Ci) p
          (jetSign (η.val w)) =
        stripFibreJetField (windowFrame true (excisionCosSin (c.ρ 0)) (selectedEndModel M 0).Ci) p
          (jetSign (η.val w)) := by
      by_cases hs : signedStripTailLength true p ∈ tsupport (excisionCosSin (c.ρ 0))
      · have hw' := tsupport_excisionCosSin_subset hs
        simp only [signedStripTailLength, ↓reduceIte] at hw'
        rw [outputCapStripRatio_eq_one (Rh) (Ioo_subset_Icc_self hqO)
          (by linarith [hw'.1, c.one_le_ρ 0]) (by linarith [hw'.2, c.cap 0]), one_smul]
      · rw [stripFibreJetField_windowFrame_eq_zero true _ hs, smul_zero]
    rw [hratio]
    by_cases hNk : w ∈ capNeckRegion (Rh) 0 (selectedDeepDepth M 0 + 1) L
    · rw [indicator_of_mem hNk]
    · rw [indicator_of_notMem hNk]
      have := cosSin_jet_eq_zero_of_notMem M c 0 hw hNk (selectedEndModel M 0).Ci (jetSign (η.val w))
      rw [hd] at this
      exact this
  · rw [indicator_of_notMem hE, indicator_of_notMem fun h ↦
      hE (capNeckRegion_subset_endImage M 0 (selectedDeepDepth_add_one_nonneg M 0) h)]

/-- **The strip half of `cross₁`, sources**: `R.b₄₁ ∘ R.a₂₄` is the sum of the cap → polygon neck transplants with
the cutoff `cos θ · sin θ` (output cap and every input cap). -/
theorem stripB₄₁_stripA₂₄ :
    (stripB₄₁ M c).comp (stripA₂₄ M γ c) =
      (selectedOutputNeckXInv M L γ.out (a₁ := selectedDeepDepth M 0 + 1) (b₁ := L) le_rfl le_rfl
          (excisionCosSin (c.ρ 0)) (contDiff_excisionCosSin _) (cosSin_tsupport M c 0)).comp
          (ContinuousLinearMap.fst ℝ _ _) +
        ∑ j : Fin n, (selectedInputNeckXInv M (Fin.succ_ne_zero j) L (γ.inp j)
          (a₁ := selectedDeepDepth M j.succ + 1) (b₁ := L) le_rfl le_rfl (excisionCosSin (c.ρ j.succ))
          (contDiff_excisionCosSin _) (cosSin_tsupport M c j.succ)).comp
          ((ContinuousLinearMap.proj (R := ℝ)
            (φ := fun j : Fin n ↦ selectedInputCapW M j.succ L (γ.inp j)) j).comp
            (ContinuousLinearMap.snd ℝ _ _)) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, stripB₄₁_apply, Fin.sum_univ_succ, add_apply, sum_apply]
  exact congrArg₂ (· + ·) (endWriteX_capReadOut M γ c v.1)
    (Finset.sum_congr rfl fun j _ ↦ endWriteX_capReadIn M γ c j (v.2 j))

/-! ### Targets of `cross₁` -/

theorem excisionCosSin_eq_zero_of_notMem {ρ s : ℝ} (hs : s ∉ Icc ρ (ρ + 1)) : excisionCosSin ρ s = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hs (tsupport_excisionCosSin_subset h)

/-- **`Q.b₄₁ ∘ Q.a₂₄` on the input cap `j`**: the target neck transplant cap → polygon with `cos θ · sin θ`. -/
theorem endWriteY_capReadInY (j : Fin n) (y : selectedInputCapY M j.succ L) :
    endWriteY (selectedEndModel M j.succ) (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).1 (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).2 (polySinCutoff M c j.succ) (capReadInY M c j y) =
      selectedInputNeckYInv M (Fin.succ_ne_zero j) L (γ.inp j) (a₁ := selectedDeepDepth M j.succ + 1)
        (b₁ := L) le_rfl le_rfl (excisionCosSin (c.ρ j.succ)) (contDiff_excisionCosSin _)
        (cosSin_tsupport M c j.succ) y := by
  apply Lp.ext
  have hR := Centre.ae_endImage_of_ae_strip (Kd) (Rh) j.succ (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).1 (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).2 (selectedEndModel M j.succ).end_eq
    (capReadInY_ae M c j y)
  filter_upwards [endWriteY_ae (selectedEndModel M j.succ) (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).1 (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).2 (polySinCutoff M c j.succ)
      (capReadInY M c j y),
    selectedInputNeckYInv_ae M (Fin.succ_ne_zero j) L (γ.inp j) (a₁ := selectedDeepDepth M j.succ + 1)
      (b₁ := L) le_rfl le_rfl (contDiff_excisionCosSin _) (cosSin_tsupport M c j.succ) y,
    hR, ae_mem_polygonOpenDisc (Sₕ)] with w e1 e2 e3 hw
  rw [e1, e2]
  have hd : decide (j.succ = (0 : Fin (n + 1))) = false := by simp [Fin.succ_ne_zero]
  by_cases hE : w ∈ endImage ((Kd).endChart j.succ)
  · obtain ⟨hI, -, hP⟩ := e3 hE
    rw [indicator_of_mem hE, hP, strip_chartCoordinate_of_openDisc (Rh) j.succ hw, polySinCutoff_χ, hd]
    set p := (Rh).chartCoordinate j.succ w
    have hqO : p ∈ openStrip := endInterior_subset_openStrip _ hI
    have hsf : signedStripTailLength false p = p.1 := by simp [signedStripTailLength]
    have hL : windowFrame false (excisionSin (c.ρ j.succ)) (selectedEndModel M j.succ).Ti p
        (capStripRatio (Rh) j.succ (L := L) (δ := δ⋆) p • (excisionCos (c.ρ j.succ) p.1 • y w)) =
        (capStripRatio (Rh) j.succ (L := L) (δ := δ⋆) p * excisionCosSin (c.ρ j.succ) p.1) •
          (selectedEndModel M j.succ).Ti p (y w) := by
      rw [windowFrame_apply, map_smul, map_smul, smul_smul, smul_smul, hsf, excisionCosSin]
      congr 1
      ring
    rw [hL]
    have hr : capStripRatio (Rh) j.succ (L := L) (δ := δ⋆) p * excisionCosSin (c.ρ j.succ) p.1 =
        excisionCosSin (c.ρ j.succ) p.1 := by
      by_cases hs : p.1 ∈ Icc (c.ρ j.succ) (c.ρ j.succ + 1)
      · rw [capStripRatio_eq_one (Rh) j.succ (Ioo_subset_Icc_self hqO)
          (by linarith [hs.1, c.one_le_ρ j.succ]) (by linarith [hs.2, c.cap j.succ]), one_mul]
      · rw [excisionCosSin_eq_zero_of_notMem hs, mul_zero]
    rw [hr]
    by_cases hNk : w ∈ capNeckRegion (Rh) j.succ (selectedDeepDepth M j.succ + 1) L
    · rw [indicator_of_mem hNk, one_smul, windowFrame_apply, hsf]
    · rw [indicator_of_notMem hNk]
      have hs : p.1 ∉ Icc (c.ρ j.succ) (c.ρ j.succ + 1) := fun h ↦ hNk ⟨hw,
        by rw [hd, hsf]; linarith [h.1, c.deep j.succ], by rw [hd, hsf]; linarith [h.2, c.cap j.succ]⟩
      rw [excisionCosSin_eq_zero_of_notMem hs, zero_smul]
  · rw [indicator_of_notMem hE, indicator_of_notMem fun h ↦
      hE (capNeckRegion_subset_endImage M j.succ (selectedDeepDepth_add_one_nonneg M j.succ) h)]

/-- **`Q.b₄₁ ∘ Q.a₂₄` on the output cap**: the target neck transplant output cap → polygon (factor `−1`). -/
theorem endWriteY_capReadOutY (y : selectedOutputCapY M L) :
    endWriteY (selectedEndModel M 0) (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).1 (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).2 (polySinCutoff M c 0) (capReadOutY M c y) =
      selectedOutputNeckYInv M L γ.out (a₁ := selectedDeepDepth M 0 + 1) (b₁ := L) le_rfl le_rfl
        (excisionCosSin (c.ρ 0)) (contDiff_excisionCosSin _) (cosSin_tsupport M c 0) y := by
  apply Lp.ext
  have hR := Centre.ae_endImage_of_ae_strip (Kd) (Rh) 0 (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).1 (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).2 (selectedEndModel M 0).end_eq
    (capReadOutY_ae M c y)
  filter_upwards [endWriteY_ae (selectedEndModel M 0) (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).1 (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).2 (polySinCutoff M c 0) (capReadOutY M c y),
    selectedOutputNeckYInv_ae M L γ.out (a₁ := selectedDeepDepth M 0 + 1) (b₁ := L) le_rfl le_rfl
      (contDiff_excisionCosSin _) (cosSin_tsupport M c 0) y,
    hR, ae_mem_polygonOpenDisc (Sₕ)] with w e1 e2 e3 hw
  rw [e1, e2]
  have hd : decide ((0 : Fin (n + 1)) = 0) = true := by simp
  by_cases hE : w ∈ endImage ((Kd).endChart 0)
  · obtain ⟨hI, -, hP⟩ := e3 hE
    rw [indicator_of_mem hE, hP, strip_chartCoordinate_of_openDisc (Rh) 0 hw, polySinCutoff_χ, hd]
    set p := (Rh).chartCoordinate 0 w
    have hqO : p ∈ openStrip := endInterior_subset_openStrip _ hI
    have hst : signedStripTailLength true p = -p.1 := by simp [signedStripTailLength]
    have hL : windowFrame true (excisionSin (c.ρ 0)) (selectedEndModel M 0).Ti p
        (-(outputCapStripRatio (Rh) (L := L) (δ := δ⋆) p • (excisionCos (c.ρ 0) (-p.1) • y w))) =
        (-(outputCapStripRatio (Rh) (L := L) (δ := δ⋆) p * excisionCosSin (c.ρ 0) (-p.1))) •
          (selectedEndModel M 0).Ti p (y w) := by
      rw [windowFrame_apply, map_neg, map_smul, map_smul, smul_neg, smul_smul, smul_smul, ← neg_smul, hst,
        excisionCosSin]
      congr 1
      ring
    rw [hL]
    have hr : outputCapStripRatio (Rh) (L := L) (δ := δ⋆) p * excisionCosSin (c.ρ 0) (-p.1) =
        excisionCosSin (c.ρ 0) (-p.1) := by
      by_cases hs : -p.1 ∈ Icc (c.ρ 0) (c.ρ 0 + 1)
      · rw [outputCapStripRatio_eq_one (Rh) (Ioo_subset_Icc_self hqO)
          (by linarith [hs.1, c.one_le_ρ 0]) (by linarith [hs.2, c.cap 0]), one_mul]
      · rw [excisionCosSin_eq_zero_of_notMem hs, mul_zero]
    rw [hr]
    by_cases hNk : w ∈ capNeckRegion (Rh) 0 (selectedDeepDepth M 0 + 1) L
    · rw [indicator_of_mem hNk, windowFrame_apply, hst, smul_smul, neg_one_mul, neg_smul]
    · rw [indicator_of_notMem hNk]
      have hs : -p.1 ∉ Icc (c.ρ 0) (c.ρ 0 + 1) := fun h ↦ hNk ⟨hw,
        by rw [hd, hst]; linarith [h.1, c.deep 0], by rw [hd, hst]; linarith [h.2, c.cap 0]⟩
      rw [excisionCosSin_eq_zero_of_notMem hs, neg_zero, zero_smul]
  · rw [indicator_of_notMem hE, indicator_of_notMem fun h ↦
      hE (capNeckRegion_subset_endImage M 0 (selectedDeepDepth_add_one_nonneg M 0) h)]

/-- **The strip half of `cross₁`, targets**: `Q.b₄₁ ∘ Q.a₂₄` is the sum of the target cap → polygon neck
transplants with the cutoff `cos θ · sin θ` (literal `Ti`, output factor `−1`). -/
theorem stripB₄₁Y_stripA₂₄Y :
    (stripB₄₁Y M c).comp (stripA₂₄Y M c) =
      (selectedOutputNeckYInv M L γ.out (a₁ := selectedDeepDepth M 0 + 1) (b₁ := L) le_rfl le_rfl
          (excisionCosSin (c.ρ 0)) (contDiff_excisionCosSin _) (cosSin_tsupport M c 0)).comp
          (ContinuousLinearMap.fst ℝ _ _) +
        ∑ j : Fin n, (selectedInputNeckYInv M (Fin.succ_ne_zero j) L (γ.inp j)
          (a₁ := selectedDeepDepth M j.succ + 1) (b₁ := L) le_rfl le_rfl (excisionCosSin (c.ρ j.succ))
          (contDiff_excisionCosSin _) (cosSin_tsupport M c j.succ)).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun j : Fin n ↦ selectedInputCapY M j.succ L) j).comp
            (ContinuousLinearMap.snd ℝ _ _)) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, stripB₄₁Y_apply, Fin.sum_univ_succ, add_apply, sum_apply]
  exact congrArg₂ (· + ·) (endWriteY_capReadOutY M γ c v.1)
    (Finset.sum_congr rfl fun j _ ↦ endWriteY_capReadInY M γ c j (v.2 j))

end Selected

end JainFirst.Unconditional.Polygon.Caps.Excision
