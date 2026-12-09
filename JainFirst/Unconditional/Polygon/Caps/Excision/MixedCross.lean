module

public import JainFirst.Unconditional.Polygon.Caps.Excision.DiscMaps
public import JainFirst.Unconditional.Polygon.Caps.Excision.StripCrossCap

/-!
# The mixed excision identities into the glued disc (node `linear-excision`, assembly)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, linear gluing (11.9) (printed
pp. 154–156), applied to all ends at once as in (12.3), proved by excision: the rotation
`e(x₁, x₂) = (a₁₃x₁ + a₂₃x₂, a₂₄x₂ − a₁₄x₁)` of `Caps/ExcisionAlgebra.lean` is inverted by its transpose
once the strip → disc routes agree (`cross₃ : a₁₃ b₄₁ = a₂₃ b₄₂`).

Both routes carry the cutoff `cos θ_k · sin θ_k (dep_k)` of end `k`: the polygon route the body cutoff
`β = cos θ_k` times the strip write cutoff `sin θ_k`, the cap route the cap cutoff `σ_k = sin θ_k` times the
strip write cutoff `cos θ_k` (`bodyCutoffOf_mul_capCutoffOf`). It is supported in
`[ρ_k, ρ_k + 1] ⊂ (a_k + 1, L)`, where the gauge is the cap gauge read in the LITERAL source frame
(`excisionGauge_deep`: `G = Ĝ_k ∘ C_k`, `C_k ∘ Ci_k = 1`), the target transports are related through the
LITERAL target frame (`excisionTarget_neck`; `T_k ∘ Ti_k = 1` from `T_inv` by finite dimension, no relation
`T = J C`), the cap weight ratio is `1` (`capStripRatio_eq_one`) and the weights of the polygon and the caps
agree (`inputCapSobolevData_eq_polygon`, `outputCapSobolevData_eq_polygon_reflect`).

* `mixedCross₃ : (discA₁₃ M γ c).comp (stripB₄₁ M c) = (discA₂₃ M γ c).comp (stripB₄₂ M γ c)` (values,
  `valueL_injective`);
* `mixedCross₃Y : (discA₁₃Y M c).comp (stripB₄₁Y M c) = (discA₂₃Y M c).comp (stripB₄₂Y M c)`.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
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
  JainFirst.Unconditional.Polygon.Centre JainFirst.DiscSobolev
open AffineEndRadiiCaps
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply)

local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "J₀" => potentialProductStructure Dt
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Jet" => (Fibre × Fibre × Fibre)
local notation "Point" => (ℝ × ℝ)
local notation "rk" => Fintype.card Dt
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
local notation "W₄" => DiscW1p (Fin rk → ℂ) ((4 : ℝ≥0) : ℝ≥0∞)

variable (M : SelectedLocalModel G φ a hn X d₀ x z u) {L : ℝ} (γ : SelectedCapPaths M)
  (c : ExcisionCut M L)

/-! ### Frames and cutoffs on the neck -/

/-- **`T_k ∘ Ti_k = 1` on the deep strip**, from the proved left inverse `T_inv` by finite dimension. -/
theorem mixed_T_Ti (k : Fin (n + 1)) {q : Point}
    (hq : q ∈ endDeep (decide (k = 0)) (selectedEndModel M k).start) (v : Fibre) :
    (selectedEndModel M k).T q ((selectedEndModel M k).Ti q v) = v := by
  have hinj : Function.Injective ((selectedEndModel M k).T q : Fibre →ₗ[ℝ] Fibre) := fun a b h ↦ by
    have h' := congrArg ((selectedEndModel M k).Ti q) h
    simpa only [ContinuousLinearMap.coe_coe, (selectedEndModel M k).T_inv q hq] using h'
  obtain ⟨w, rfl⟩ := (LinearMap.injective_iff_surjective.1 hinj) v
  change (selectedEndModel M k).T q ((selectedEndModel M k).Ti q ((selectedEndModel M k).T q w)) =
    (selectedEndModel M k).T q w
  rw [(selectedEndModel M k).T_inv q hq]

theorem mixed_stripFibreJetField_fst {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (A : Point → V →L[ℝ] W) (q : Point) (y : V × V × V) :
    (stripFibreJetField A q y).1 = A q y.1 := rfl

/-- The cap cutoff at an open-disc point. -/
theorem mixed_capCutoff (k : Fin (n + 1)) {w : ℂ} (hw : w ∈ Floer.openDisc) :
    excisionCapCutoff M c k w = excisionSin (c.ρ k) ((Rh).endDepth k w) :=
  capCutoffOf_of_mem k (openDisc_subset_surface' hw)

/-- **The neck product at an open-disc point**: `β · sin θ_k (dep_k) = cos θ_k sin θ_k (dep_k)`. -/
theorem mixed_polyCutoff_mul (k : Fin (n + 1)) {w : ℂ} (hw : w ∈ Floer.openDisc) :
    excisionPolyCutoff M c w * excisionSin (c.ρ k) ((Rh).endDepth k w) =
      excisionCosSin (c.ρ k) ((Rh).endDepth k w) := by
  rw [← mixed_capCutoff M c k hw]
  exact bodyCutoffOf_mul_capCutoffOf (excisionCut_nonneg M c) k (openDisc_subset_surface' hw)

/-- Where the neck cutoff of end `k` does not vanish, the depth lies in `[ρ_k, ρ_k + 1] ⊂ (a_k + 1, L)`. -/
theorem mixed_neck (k : Fin (n + 1)) {s : ℝ} (h0 : excisionCosSin (c.ρ k) s ≠ 0) :
    selectedDeepDepth M k + 1 < s ∧ s < L ∧ c.ρ k ≤ s ∧ s ≤ c.ρ k + 1 := by
  have hs := tsupport_excisionCosSin_subset (subset_tsupport _ h0)
  exact ⟨by linarith [hs.1, c.deep k], by linarith [hs.2, c.cap k], hs.1, hs.2⟩

/-- On the neck of end `k` an open-disc point lies in the image of the polygon end `k`, and its chart
coordinate lies in the deep strip. -/
theorem mixed_neck_mem (k : Fin (n + 1)) {w : ℂ} (hw : w ∈ Floer.openDisc)
    (h1 : selectedDeepDepth M k + 1 < (Rh).endDepth k w) (h2 : (Rh).endDepth k w < L) :
    w ∈ endImage ((Kd).endChart k) ∧
      (Rh).chartCoordinate k w ∈ endDeep (decide (k = 0)) (selectedEndModel M k).start := by
  rw [endDepth_eq_signed] at h1 h2
  refine ⟨capNeckRegion_subset_endImage M k (selectedDeepDepth_add_one_nonneg M k) ⟨hw, h1, h2⟩,
    endDeep_of_collar M k ((Rh).chartCoordinate_mem_closedStrip k (openDisc_subset_surface' hw))
      (by linarith)⟩

/-! ### Sources: the terms of the two routes -/

/-- **The polygon route, end `k`** (`a₁₃ ∘ b₄₁`): the value of the polygon field `β G` on the write of
strip `k` is the neck cutoff times the cap gauge `Ĝ_k`. -/
theorem mixed_polyValue (k : Fin (n + 1)) {w : ℂ} (hw : w ∈ Floer.openDisc) (F : ℂ → Jet) (y : Jet)
    (hF : F w = stripFibreJetField (windowFrame (decide (k = 0)) (excisionSin (c.ρ k))
      (selectedEndModel M k).Ci) ((Rh).chartCoordinate k w) y) :
    excisionPolyField M c w (((Sₕ).weight w)⁻¹ • ((endImage ((Kd).endChart k)).indicator F w).1) =
      excisionCosSin (c.ρ k) ((Rh).endDepth k w) • excisionCapGauge M k (((Sₕ).weight w)⁻¹ • y.1) := by
  have hβ := mixed_polyCutoff_mul M c k hw
  have hval : w ∈ endImage ((Kd).endChart k) →
      excisionPolyField M c w (((Sₕ).weight w)⁻¹ • ((endImage ((Kd).endChart k)).indicator F w).1) =
        excisionCosSin (c.ρ k) ((Rh).endDepth k w) •
          excisionGauge M w (((Sₕ).weight w)⁻¹ • (selectedEndModel M k).Ci ((Rh).chartCoordinate k w) y.1) := by
    intro hE
    rw [indicator_of_mem hE, hF, mixed_stripFibreJetField_fst, windowFrame_apply, ← endDepth_eq_signed,
      smul_apply, smul_comm ((Sₕ).weight w)⁻¹, map_smul, smul_smul, hβ]
  by_cases h0 : excisionCosSin (c.ρ k) ((Rh).endDepth k w) = 0
  · rw [h0, zero_smul]
    by_cases hE : w ∈ endImage ((Kd).endChart k)
    · rw [hval hE, h0, zero_smul]
    · rw [indicator_of_notMem hE]
      simp
  · obtain ⟨h1, h2, -, -⟩ := mixed_neck M c k h0
    obtain ⟨hE, hq⟩ := mixed_neck_mem M k hw h1 h2
    rw [hval hE, excisionGauge_deep M (openDisc_subset_surface' hw) h1.le,
      ContinuousLinearMap.comp_apply, map_smul, ((selectedEndModel M k).C_inv _ hq _).2]

/-- **The cap route, input cap `j`** (`a₂₃ ∘ b₄₂`): the value of the cap field `σ_{j+1} Ĝ_{j+1}` on the
write of strip `j.succ` is the neck cutoff times `Ĝ_{j+1}`, in the polygon weight. -/
theorem mixed_inputCapValue (j : Fin n) {w : ℂ} (hw : w ∈ Floer.openDisc) (y : Jet) :
    excisionCapField M c j.succ w (((inputCapSobolevData (Rh) j.succ L (δ⋆)).weight w)⁻¹ •
      ((capStripRatio (Rh) j.succ (L := L) (δ := δ⋆) ((Rh).chartCoordinate j.succ w))⁻¹ •
        stripFibreJetField (stripCosFrame (c.ρ j.succ)) ((Rh).chartCoordinate j.succ w) y).1) =
      excisionCosSin (c.ρ j.succ) ((Rh).endDepth j.succ w) •
        excisionCapGauge M j.succ (((Sₕ).weight w)⁻¹ • y.1) := by
  have hdep : (Rh).endDepth j.succ w = ((Rh).chartCoordinate j.succ w).1 := by
    rw [endDepth_eq_signed]
    simp [signedStripTailLength, Fin.succ_ne_zero]
  have hσ := mixed_capCutoff M c j.succ hw
  simp only [Prod.smul_fst, mixed_stripFibreJetField_fst, stripCosFrame, smul_apply,
    ContinuousLinearMap.id_apply]
  rw [hσ, smul_comm _ (excisionCos _ _), smul_comm _ (excisionCos _ _), map_smul, smul_smul, ← hdep,
    mul_comm, ← excisionCosSin]
  by_cases h0 : excisionCosSin (c.ρ j.succ) ((Rh).endDepth j.succ w) = 0
  · rw [h0, zero_smul, zero_smul]
  · obtain ⟨h1, h2, -, -⟩ := mixed_neck M c j.succ h0
    have hws := openDisc_subset_surface' (d := d₀.val) hw
    have hqC := (Rh).chartCoordinate_mem_closedStrip j.succ hws
    have hsep : 1 ≤ (Rh).endDepth j.succ w := by
      linarith [selectedDeep_start_add_four_le M j.succ (le_refl (selectedDeepDepth M j.succ + 1)),
        (selectedEndModel M j.succ).start_nonneg]
    rw [hdep] at hsep h2
    rw [capStripRatio_eq_one (Rh) j.succ hqC hsep h2.le, inv_one, one_smul]
    obtain ⟨-, -, -, hwt⟩ := inputCapSobolevData_eq_polygon (Rh) j.succ (Fin.succ_ne_zero j)
      (L := L) (δ := δ⋆) hsep h2.le hqC
    rw [strip_chartCoordinate_of_openDisc (Rh) j.succ hw, ← harmonicPolygonSobolevData_eq] at hwt
    rw [hwt]

/-- **The cap route, output cap** (`a₂₃ ∘ b₄₂`, end `0`; the cap jet is reflected by `jetSign`, which does
not change the value). -/
theorem mixed_outputCapValue {w : ℂ} (hw : w ∈ Floer.openDisc) (y : Jet) :
    excisionCapField M c 0 w (((outputCapSobolevData (Rh) L (δ⋆)).weight w)⁻¹ •
      ((outputCapStripRatio (Rh) (L := L) (δ := δ⋆) ((Rh).chartCoordinate 0 w))⁻¹ •
        jetSign (stripFibreJetField (stripCosFrameRev (c.ρ 0)) ((Rh).chartCoordinate 0 w) y)).1) =
      excisionCosSin (c.ρ 0) ((Rh).endDepth 0 w) • excisionCapGauge M 0 (((Sₕ).weight w)⁻¹ • y.1) := by
  have hdep : (Rh).endDepth 0 w = -((Rh).chartCoordinate 0 w).1 := by
    rw [endDepth_eq_signed]
    simp [signedStripTailLength]
  have hσ := mixed_capCutoff M c 0 hw
  simp only [Prod.smul_fst, jetSign_apply, mixed_stripFibreJetField_fst, stripCosFrameRev, smul_apply,
    ContinuousLinearMap.id_apply]
  rw [hσ, smul_comm _ (excisionCos _ _), smul_comm _ (excisionCos _ _), map_smul, smul_smul, ← hdep,
    mul_comm, ← excisionCosSin]
  by_cases h0 : excisionCosSin (c.ρ 0) ((Rh).endDepth 0 w) = 0
  · rw [h0, zero_smul, zero_smul]
  · obtain ⟨h1, h2, -, -⟩ := mixed_neck M c 0 h0
    have hws := openDisc_subset_surface' (d := d₀.val) hw
    have hqC := (Rh).chartCoordinate_mem_closedStrip 0 hws
    have hsep : 1 ≤ (Rh).endDepth 0 w := by
      linarith [selectedDeep_start_add_four_le M 0 (le_refl (selectedDeepDepth M 0 + 1)),
        (selectedEndModel M 0).start_nonneg]
    rw [hdep] at hsep h2
    rw [outputCapStripRatio_eq_one (Rh) hqC hsep h2.le, inv_one, one_smul]
    obtain ⟨-, -, -, hwt⟩ := outputCapSobolevData_eq_polygon_reflect (Rh) (L := L) (δ := δ⋆)
      hsep h2.le hqC
    rw [strip_chartCoordinate_of_openDisc (Rh) 0 hw, ← harmonicPolygonSobolevData_eq] at hwt
    rw [hwt]

/-! ### `cross₃` on sources -/

/-- The value of `R.a₁₃ ∘ R.b₄₁` on a family of strips: `Σ_k cos θ_k sin θ_k (dep_k) Ĝ_k (w_k ∘ Γ_k)`. -/
theorem mixedCross₃_lhs (w : stripSourceSpace M) :
    valueL (((discA₁₃ M γ c) (stripB₄₁ M c w) : discSourceSpace M γ c) : W₄) =ᵐ[discMeasure]
      fun p ↦ ∑ k : Fin (n + 1), excisionCosSin (c.ρ k) ((Rh).endDepth k p) •
        excisionCapGauge M k (((Sₕ).weight p)⁻¹ • ((w k).val ((Rh).chartCoordinate k p)).1) := by
  have hS := (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).1
  have hacP : discMeasure ≪ (Sₕ).measure := polygonVolume_absolutelyContinuous hS
  filter_upwards [discA₁₃_value M γ c (stripB₄₁ M c w), hacP.ae_eq (stripB₄₁_ae M c w),
    ae_restrict_mem isOpen_ball.measurableSet] with p h1 h2 hp
  rw [h1, discForwardValue_apply, polygonEuclideanJetCoefficient_apply, Prod.smul_fst, h2,
    Prod.fst_sum, Finset.smul_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ mixed_polyValue M c k hp _ _ rfl

omit [Fintype Vg] in
/-- The value of a sum of disc Sobolev fields, almost everywhere. -/
theorem mixed_valueL_add_ae (f g : W₄) :
    (valueL (f + g) : ℂ → Fin rk → ℂ) =ᵐ[discMeasure] fun p ↦ valueL f p + valueL g p := by
  rw [map_add]
  exact Lp.coeFn_add _ _

omit [Fintype Vg] in
/-- The value of a finite sum of disc Sobolev fields, almost everywhere. -/
theorem mixed_valueL_sum_ae {ι : Type} (s : Finset ι) (f : ι → W₄) :
    (valueL (∑ i ∈ s, f i) : ℂ → Fin rk → ℂ) =ᵐ[discMeasure] fun p ↦ ∑ i ∈ s, valueL (f i) p := by
  rw [map_sum]
  filter_upwards [Lp.coeFn_finsetSum s fun i ↦ valueL (f i)] with p hp
  rw [hp, Finset.sum_apply]

/-- The value of `R.a₂₃` on a family of cap fields is the sum of the cap values. -/
theorem mixed_valueL_discA₂₃ (η : capSourceSpace M L γ) :
    valueL (((discA₂₃ M γ c) η : discSourceSpace M γ c) : W₄) =ᵐ[discMeasure] fun p ↦
      valueL ((discA₂₃Out M γ c η.1 : discSourceSpace M γ c) : W₄) p +
        ∑ j : Fin n, valueL ((discA₂₃In M γ c j (η.2 j) : discSourceSpace M γ c) : W₄) p := by
  have h : ((discA₂₃ M γ c η : discSourceSpace M γ c) : W₄) =
      ((discA₂₃Out M γ c η.1 : discSourceSpace M γ c) : W₄) +
        ∑ j : Fin n, ((discA₂₃In M γ c j (η.2 j) : discSourceSpace M γ c) : W₄) := by
    rw [discA₂₃_apply, Submodule.coe_add, Submodule.coe_sum]
  refine (EventuallyEq.of_eq (congrArg (fun f : W₄ ↦ (valueL f : ℂ → Fin rk → ℂ)) h)).trans
    ((mixed_valueL_add_ae _ _).trans ?_)
  filter_upwards [mixed_valueL_sum_ae (Finset.univ : Finset (Fin n))
    fun j ↦ ((discA₂₃In M γ c j (η.2 j) : discSourceSpace M γ c) : W₄)] with p hp
  exact congrArg (fun t ↦ valueL ((discA₂₃Out M γ c η.1 : discSourceSpace M γ c) : W₄) p + t) hp

/-- The value of `R.a₂₃ ∘ R.b₄₂` on a family of strips: the same sum as for `R.a₁₃ ∘ R.b₄₁`. -/
theorem mixedCross₃_rhs (w : stripSourceSpace M) :
    valueL (((discA₂₃ M γ c) (stripB₄₂ M γ c w) : discSourceSpace M γ c) : W₄) =ᵐ[discMeasure]
      fun p ↦ ∑ k : Fin (n + 1), excisionCosSin (c.ρ k) ((Rh).endDepth k p) •
        excisionCapGauge M k (((Sₕ).weight p)⁻¹ • ((w k).val ((Rh).chartCoordinate k p)).1) := by
  have hacOut : discMeasure ≪ (outputCapSobolevData (Rh) L (δ⋆)).measure :=
    polygonVolume_absolutelyContinuous (capDataₖ_valid M c 0)
  have hacIn : ∀ j : Fin n, discMeasure ≪ (inputCapSobolevData (Rh) j.succ L (δ⋆)).measure :=
    fun j ↦ polygonVolume_absolutelyContinuous (capDataₖ_valid M c j.succ)
  filter_upwards [mixed_valueL_discA₂₃ M γ c (stripB₄₂ M γ c w),
    discA₂₃Out_value M γ c (capWriteOut M γ c (w 0)),
    ae_all_iff.2 fun j ↦ discA₂₃In_value M γ c j (capWriteIn M γ c j (w j.succ)),
    hacOut.ae_eq (capWriteOut_ae M γ c (w 0)),
    ae_all_iff.2 fun j ↦ (hacIn j).ae_eq (capWriteIn_ae M γ c j (w j.succ)),
    ae_restrict_mem isOpen_ball.measurableSet] with p h1 h2 h3 h4 h5 hp
  rw [h1, stripB₄₂_apply]
  dsimp only
  rw [h2, discForwardValue_apply, polygonEuclideanJetCoefficient_apply, Prod.smul_fst, h4,
    mixed_outputCapValue M c hp, Fin.sum_univ_succ]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [h3 j, discForwardValue_apply, polygonEuclideanJetCoefficient_apply, Prod.smul_fst, h5 j,
    mixed_inputCapValue M c j hp]

/-- **The mixed cross `cross₃` on sources**: the two routes strip → glued disc agree,
`R.a₁₃ ∘ R.b₄₁ = R.a₂₃ ∘ R.b₄₂`. -/
theorem mixedCross₃ :
    (discA₁₃ M γ c).comp (stripB₄₁ M c) = (discA₂₃ M γ c).comp (stripB₄₂ M γ c) := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  apply Subtype.ext
  apply valueL_injective
  apply Lp.ext
  exact (mixedCross₃_lhs M γ c w).trans (mixedCross₃_rhs M γ c w).symm

/-! ### Targets: the terms of the two routes -/

/-- **The polygon target route, end `k`** (`Q.a₁₃ ∘ Q.b₄₁`): `β excisionTarget` on the write of strip
`k` (LITERAL `Ti_k`) is the neck cutoff times `ε_k excisionCapTarget_k`. -/
theorem mixed_polyTarget (k : Fin (n + 1)) {w : ℂ} (hw : w ∈ Floer.openDisc) (F : ℂ → Fibre)
    (y : Fibre) (hF : F w = windowFrame (decide (k = 0)) (excisionSin (c.ρ k))
      (selectedEndModel M k).Ti ((Rh).chartCoordinate k w) y) :
    excisionPolyCutoff M c w • excisionTarget M w ((endImage ((Kd).endChart k)).indicator F w) =
      (if k = 0 then (-1 : ℝ) else 1) •
        (excisionCosSin (c.ρ k) ((Rh).endDepth k w) • excisionCapTarget M L k w y) := by
  have hβ := mixed_polyCutoff_mul M c k hw
  have hval : w ∈ endImage ((Kd).endChart k) →
      excisionPolyCutoff M c w • excisionTarget M w ((endImage ((Kd).endChart k)).indicator F w) =
        excisionCosSin (c.ρ k) ((Rh).endDepth k w) •
          excisionTarget M w ((selectedEndModel M k).Ti ((Rh).chartCoordinate k w) y) := by
    intro hE
    rw [indicator_of_mem hE, hF, windowFrame_apply, ← endDepth_eq_signed, map_smul, smul_smul, hβ]
  by_cases h0 : excisionCosSin (c.ρ k) ((Rh).endDepth k w) = 0
  · rw [h0, zero_smul, smul_zero]
    by_cases hE : w ∈ endImage ((Kd).endChart k)
    · rw [hval hE, h0, zero_smul]
    · rw [indicator_of_notMem hE, map_zero, smul_zero]
  · obtain ⟨h1, h2, -, -⟩ := mixed_neck M c k h0
    obtain ⟨hE, hq⟩ := mixed_neck_mem M k hw h1 h2
    rw [hval hE, excisionTarget_neck M (openDisc_subset_surface' hw) h1.le h2.le,
      smul_apply, ContinuousLinearMap.comp_apply, mixed_T_Ti M k hq,
      smul_comm]

/-- **The cap target route, input cap `j`** (`Q.a₂₃ ∘ Q.b₄₂`). -/
theorem mixed_inputCapTarget (j : Fin n) {w : ℂ} (hw : w ∈ Floer.openDisc) (y : Fibre) :
    excisionCapCutoff M c j.succ w • excisionCapTarget M L j.succ w
      ((capStripRatio (Rh) j.succ (L := L) (δ := δ⋆) ((Rh).chartCoordinate j.succ w))⁻¹ •
        (excisionCos (c.ρ j.succ) ((Rh).chartCoordinate j.succ w).1 • y)) =
      excisionCosSin (c.ρ j.succ) ((Rh).endDepth j.succ w) • excisionCapTarget M L j.succ w y := by
  have hdep : (Rh).endDepth j.succ w = ((Rh).chartCoordinate j.succ w).1 := by
    rw [endDepth_eq_signed]
    simp [signedStripTailLength, Fin.succ_ne_zero]
  rw [mixed_capCutoff M c j.succ hw, smul_comm _ (excisionCos _ _), map_smul, map_smul, smul_smul,
    ← hdep, mul_comm, ← excisionCosSin]
  by_cases h0 : excisionCosSin (c.ρ j.succ) ((Rh).endDepth j.succ w) = 0
  · rw [h0, zero_smul, zero_smul]
  · obtain ⟨h1, h2, -, -⟩ := mixed_neck M c j.succ h0
    have hqC := (Rh).chartCoordinate_mem_closedStrip j.succ (openDisc_subset_surface' (d := d₀.val) hw)
    have hsep : 1 ≤ (Rh).endDepth j.succ w := by
      linarith [selectedDeep_start_add_four_le M j.succ (le_refl (selectedDeepDepth M j.succ + 1)),
        (selectedEndModel M j.succ).start_nonneg]
    rw [hdep] at hsep h2
    rw [capStripRatio_eq_one (Rh) j.succ hqC hsep h2.le, inv_one, one_smul]

/-- **The cap target route, output cap** (`Q.a₂₃ ∘ Q.b₄₂`, end `0`, factor `−1`). -/
theorem mixed_outputCapTarget {w : ℂ} (hw : w ∈ Floer.openDisc) (y : Fibre) :
    excisionCapCutoff M c 0 w • excisionCapTarget M L 0 w
      (-((outputCapStripRatio (Rh) (L := L) (δ := δ⋆) ((Rh).chartCoordinate 0 w))⁻¹ •
        (excisionCos (c.ρ 0) (-((Rh).chartCoordinate 0 w).1) • y))) =
      -(excisionCosSin (c.ρ 0) ((Rh).endDepth 0 w) • excisionCapTarget M L 0 w y) := by
  have hdep : (Rh).endDepth 0 w = -((Rh).chartCoordinate 0 w).1 := by
    rw [endDepth_eq_signed]
    simp [signedStripTailLength]
  rw [map_neg, smul_neg, mixed_capCutoff M c 0 hw, smul_comm _ (excisionCos _ _), map_smul, map_smul,
    smul_smul, ← hdep, mul_comm, ← excisionCosSin]
  by_cases h0 : excisionCosSin (c.ρ 0) ((Rh).endDepth 0 w) = 0
  · rw [h0, zero_smul, zero_smul]
  · obtain ⟨h1, h2, -, -⟩ := mixed_neck M c 0 h0
    have hqC := (Rh).chartCoordinate_mem_closedStrip 0 (openDisc_subset_surface' (d := d₀.val) hw)
    have hsep : 1 ≤ (Rh).endDepth 0 w := by
      linarith [selectedDeep_start_add_four_le M 0 (le_refl (selectedDeepDepth M 0 + 1)),
        (selectedEndModel M 0).start_nonneg]
    rw [hdep] at hsep h2
    rw [outputCapStripRatio_eq_one (Rh) hqC hsep h2.le, inv_one, one_smul]

/-! ### `cross₃` on targets -/

/-- `Q.a₁₃ ∘ Q.b₄₁` on a family of strip targets: `Σ_k ε_k cos θ_k sin θ_k (dep_k) excisionCapTarget_k (w_k ∘ Γ_k)`. -/
theorem mixedCross₃Y_lhs (w : stripTargetSpace M) :
    ((discA₁₃Y M c (stripB₄₁Y M c w) : discTargetSpace M) : ℂ → Fin rk → ℂ) =ᵐ[discMeasure]
      fun p ↦ ∑ k : Fin (n + 1), (if k = 0 then (-1 : ℝ) else 1) •
        (excisionCosSin (c.ρ k) ((Rh).endDepth k p) •
          excisionCapTarget M L k p (w k ((Rh).chartCoordinate k p))) := by
  have hS := (selectedHarmonicSobolev (G := G) (φ := φ) (X := X) (hn := hn) (d₀ := d₀)).1
  have hacP : discMeasure ≪ (Sₕ).measure := polygonVolume_absolutelyContinuous hS
  filter_upwards [discA₁₃Y_ae M c (stripB₄₁Y M c w), hacP.ae_eq (stripB₄₁Y_ae M c w),
    ae_restrict_mem isOpen_ball.measurableSet] with p h1 h2 hp
  rw [h1, h2, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ mixed_polyTarget M c k hp _ _ rfl

/-- `Q.a₂₃` on a family of cap targets is the sum of the cap transplants. -/
theorem mixed_discA₂₃Y_ae (y : capTargetSpace M L) :
    ((discA₂₃Y M c y : discTargetSpace M) : ℂ → Fin rk → ℂ) =ᵐ[discMeasure] fun p ↦
      (discA₂₃OutY M c y.1 : ℂ → Fin rk → ℂ) p + ∑ j : Fin n, (discA₂₃InY M c j (y.2 j) : ℂ → Fin rk → ℂ) p := by
  rw [discA₂₃Y_apply]
  filter_upwards [Lp.coeFn_add (discA₂₃OutY M c y.1) (∑ j : Fin n, discA₂₃InY M c j (y.2 j)),
    Lp.coeFn_finsetSum (Finset.univ : Finset (Fin n)) fun j ↦ discA₂₃InY M c j (y.2 j)] with p h1 h2
  rw [h1, Pi.add_apply, h2, Finset.sum_apply]

/-- `Q.a₂₃ ∘ Q.b₄₂` on a family of strip targets: the same sum as for `Q.a₁₃ ∘ Q.b₄₁`. -/
theorem mixedCross₃Y_rhs (w : stripTargetSpace M) :
    ((discA₂₃Y M c (stripB₄₂Y M c w) : discTargetSpace M) : ℂ → Fin rk → ℂ) =ᵐ[discMeasure]
      fun p ↦ ∑ k : Fin (n + 1), (if k = 0 then (-1 : ℝ) else 1) •
        (excisionCosSin (c.ρ k) ((Rh).endDepth k p) •
          excisionCapTarget M L k p (w k ((Rh).chartCoordinate k p))) := by
  have hacOut : discMeasure ≪ (outputCapSobolevData (Rh) L (δ⋆)).measure :=
    polygonVolume_absolutelyContinuous (capDataₖ_valid M c 0)
  have hacIn : ∀ j : Fin n, discMeasure ≪ (inputCapSobolevData (Rh) j.succ L (δ⋆)).measure :=
    fun j ↦ polygonVolume_absolutelyContinuous (capDataₖ_valid M c j.succ)
  filter_upwards [mixed_discA₂₃Y_ae M c (stripB₄₂Y M c w),
    discA₂₃OutY_ae M c (capWriteOutY M c (w 0)),
    ae_all_iff.2 fun j ↦ discA₂₃InY_ae M c j (capWriteInY M c j (w j.succ)),
    hacOut.ae_eq (capWriteOutY_ae M c (w 0)),
    ae_all_iff.2 fun j ↦ (hacIn j).ae_eq (capWriteInY_ae M c j (w j.succ)),
    ae_restrict_mem isOpen_ball.measurableSet] with p h1 h2 h3 h4 h5 hp
  rw [h1, stripB₄₂Y_apply]
  dsimp only
  rw [h2, h4, mixed_outputCapTarget M c hp, Fin.sum_univ_succ, ite_eq_left rfl, neg_one_smul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [h3 j, h5 j, mixed_inputCapTarget M c j hp, ite_eq_right (Fin.succ_ne_zero j), one_smul]

/-- **The mixed cross `cross₃` on targets**: `Q.a₁₃ ∘ Q.b₄₁ = Q.a₂₃ ∘ Q.b₄₂`. -/
theorem mixedCross₃Y :
    (discA₁₃Y M c).comp (stripB₄₁Y M c) = (discA₂₃Y M c).comp (stripB₄₂Y M c) := by
  refine ContinuousLinearMap.ext fun w ↦ Lp.ext ?_
  exact (mixedCross₃Y_lhs M c w).trans (mixedCross₃Y_rhs M c w).symm

end JainFirst.Unconditional.Polygon.Caps.Excision
