module

public import JainFirst.Unconditional.Polygon.Caps.CapNeckInstances
public import JainFirst.Unconditional.Polygon.Caps.SelectedCapFredholm
public import JainFirst.NativeInterface.V2.BlockPolygonSobolev

/-!
# The neck identifications of the literal selected caps (node `cap-end-identification`)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c (the excision proof of the linear
gluing formula (11.9)) with the half plane `H` of §11g, in the weighted norms (8.15)–(8.18): on the
neck the polygon end and the cap core are the same strip piece, fields are moved by a cutoff of the
neck coordinate and the frames of the end model, and the two operators agree there up to the
derivative of the cutoff.

This module instantiates the generic neck package (`NeckCore`, `NeckMaps`, `NeckConjugacy`,
`CapNeckInstances`) at the literal selected centre `M` (radii `Rh`, datum `Sₕ`, weight `δ⋆`):

* `selectedDeepOperator M`, `selectedDeepRow M`, `selectedDeepDepth M`, `selectedDeepSymbol M`: the
  deep replacement `D'` of Lemma 2 of C3 for the selected end models (third component of
  `selectedEndModel_spec`), fixed once; `selectedDeep_spec` restates its properties for these names;
* `selectedInputCapNeck` (every input end `i ≠ 0`) and `selectedOutputCapNeck`: the literal caps are
  glued to the polygon along every window `selectedDeepDepth M i + 1 ≤ a ≤ b ≤ L`;
* the four maps of each end in the original norms (`selectedInputNeckX`, `…XInv`, `…Y`, `…YInv`;
  output likewise with the target factor `-1`), with (1) a.e. formulas, (2) core-field identities,
  (3) neck norm comparison, (4) conjugacy with compact commutators against the literal cap operators
  and `selectedDeepOperator M`, (5) composition identities. The target maps use the LITERAL frames `T`,
  `Ti` of the selected end model; no relation between `T` and `J ∘ C` is used.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Unconditional.Polygon.Caps

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Chart
  JainFirst.Unconditional.Polygon.Capping
open JainFirst.Native.Slice.Block (stripFibreJetField)
open AffineEndRadiiCaps

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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

local notation "labels" => FloerGeometry.sideLabels X
local notation "planes" A:max => GraphPolygonReferenceField.planes G φ (labels) A u.onSide
local notation "Sₕ" => harmonicPolygonSobolevData d₀.val hn (selectedWeight G φ)
local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)
local notation "Kd" => FloerGeometry.polygonData (Base) n X d₀.val
local notation "Rh" => harmonicAffineEndRadii d₀.val hn

/-! ### The deep replacement `D'`, fixed once -/

/-- **The deep replacement operator `D'`** of Lemma 2 of C3 for the selected end models. -/
@[expose] def selectedDeepOperator (M : SelectedLocalModel G φ a hn X d₀ x z u) :
    M.W →L[ℝ] PolygonLp (V := Fibre) (Sₕ) 4 :=
  Classical.choose (selectedEndModel_spec M).2.2

/-- The jet row of `selectedDeepOperator M`. -/
@[expose] def selectedDeepRow (M : SelectedLocalModel G φ a hn X d₀ x z u) :
    ℂ → Jet →L[ℝ] Fibre :=
  Classical.choose (Classical.choose_spec (selectedEndModel_spec M).2.2)

/-- The deep depths `a'` of `selectedDeepOperator M` (beyond `a' k + 1` its symbol is constant). -/
@[expose] def selectedDeepDepth (M : SelectedLocalModel G φ a hn X d₀ x z u) : Fin (n + 1) → ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (selectedEndModel_spec M).2.2))

/-- The end symbols `sym'` of `selectedDeepOperator M`. -/
@[expose] def selectedDeepSymbol (M : SelectedLocalModel G φ a hn X d₀ x z u) :
    Fin (n + 1) → ℝ × ℝ → Jet →L[ℝ] Fibre :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (selectedEndModel_spec M).2.2)))

private theorem sd₁ (M : SelectedLocalModel G φ a hn X d₀ x z u) :
    (selectedDeepOperator M).IsFredholm :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (selectedEndModel_spec M).2.2)))).1

private theorem sd₂ (M : SelectedLocalModel G φ a hn X d₀ x z u) :
    (selectedDeepOperator M).index = M.centreDerivative.index :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (selectedEndModel_spec M).2.2)))).2.1

private theorem sd₃ (M : SelectedLocalModel G φ a hn X d₀ x z u) :
    ∀ v : M.W, (selectedDeepOperator M v : ℂ → Fibre) =ᵐ[(Sₕ).measure]
      fun w ↦ selectedDeepRow M w (v.val w) :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (selectedEndModel_spec M).2.2)))).2.2.1

private theorem sd₄ (M : SelectedLocalModel G φ a hn X d₀ x z u) :
    ∀ w, (∀ k, ∀ q ∈ endInterior k, ((Kd).endChart k).toFun q = w →
      signedStripTailLength (decide (k = 0)) q ≤ selectedDeepDepth M k) →
        selectedDeepRow M w = selectedReplacementRow M w :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (selectedEndModel_spec M).2.2)))).2.2.2.1

private theorem sdk1 (M : SelectedLocalModel G φ a hn X d₀ x z u) (k : Fin (n + 1)) :
    (selectedEndModel M k).start + 3 ≤ selectedDeepDepth M k :=
  ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (selectedEndModel_spec M).2.2)))).2.2.2.2.1 k).1

private theorem sdk2 (M : SelectedLocalModel G φ a hn X d₀ x z u) (k : Fin (n + 1)) :
    ∀ q ∈ openStrip, (selectedEndModel M k).start <
      signedStripTailLength (decide (k = 0)) q → ∀ j,
        selectedDeepSymbol M k q (stripFibreJetField (selectedEndModel M k).C q j) =
          (selectedEndModel M k).T q (selectedDeepRow M (((Kd).endChart k).toFun q) j) :=
  ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (selectedEndModel_spec M).2.2)))).2.2.2.2.1 k).2.1

private theorem sdk3 (M : SelectedLocalModel G φ a hn X d₀ x z u) (k : Fin (n + 1)) :
    ∀ q ∈ openStrip, signedStripTailLength (decide (k = 0)) q ≤ selectedDeepDepth M k →
      selectedDeepSymbol M k q = (selectedEndModel M k).sym q :=
  ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (selectedEndModel_spec M).2.2)))).2.2.2.2.1 k).2.2.1

private theorem sdk4 (M : SelectedLocalModel G φ a hn X d₀ x z u) (k : Fin (n + 1)) :
    ∀ q ∈ openStrip, selectedDeepDepth M k + 1 ≤ signedStripTailLength (decide (k = 0)) q →
      selectedDeepSymbol M k q = stripTailConstantSymbol ((selectedEndModel M k).c.principal 0) :=
  ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (selectedEndModel_spec M).2.2)))).2.2.2.2.1 k).2.2.2.1

private theorem sdk5 (M : SelectedLocalModel G φ a hn X d₀ x z u) (k : Fin (n + 1)) :
    ∀ q c, selectedDeepSymbol M k q (0, c, 0) = c :=
  ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (selectedEndModel_spec M).2.2)))).2.2.2.2.1 k).2.2.2.2.1

private theorem sdk6 (M : SelectedLocalModel G φ a hn X d₀ x z u) (k : Fin (n + 1)) :
    ∀ q ∈ openStrip, (selectedEndModel M k).start < signedStripTailLength (decide (k = 0)) q →
      jetPrincipal (selectedDeepSymbol M k q) * jetPrincipal (selectedDeepSymbol M k q) = -1 :=
  ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (selectedEndModel_spec M).2.2)))).2.2.2.2.1 k).2.2.2.2.2.1

private theorem sdk7 (M : SelectedLocalModel G φ a hn X d₀ x z u) (k : Fin (n + 1)) :
    ContDiffOn ℝ ∞ (selectedDeepSymbol M k)
      {q | q ∈ openStrip ∧ (selectedEndModel M k).start <
        signedStripTailLength (decide (k = 0)) q} :=
  ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (selectedEndModel_spec M).2.2)))).2.2.2.2.1 k).2.2.2.2.2.2.1

/-- **Lemma 2 of C3 for the fixed choice `D' = selectedDeepOperator M`.** -/
theorem selectedDeep_spec (M : SelectedLocalModel G φ a hn X d₀ x z u) :
    (selectedDeepOperator M).IsFredholm ∧
      (selectedDeepOperator M).index = M.centreDerivative.index ∧
      (∀ v : M.W, (selectedDeepOperator M v : ℂ → Fibre) =ᵐ[(Sₕ).measure]
        fun w ↦ selectedDeepRow M w (v.val w)) ∧
      (∀ w, (∀ k, ∀ q ∈ endInterior k, ((Kd).endChart k).toFun q = w →
        signedStripTailLength (decide (k = 0)) q ≤ selectedDeepDepth M k) →
          selectedDeepRow M w = selectedReplacementRow M w) ∧
      ∀ k, (selectedEndModel M k).start + 3 ≤ selectedDeepDepth M k ∧
        (∀ q ∈ openStrip, (selectedEndModel M k).start <
            signedStripTailLength (decide (k = 0)) q → ∀ j,
          selectedDeepSymbol M k q (stripFibreJetField (selectedEndModel M k).C q j) =
            (selectedEndModel M k).T q (selectedDeepRow M (((Kd).endChart k).toFun q) j)) ∧
        (∀ q ∈ openStrip, signedStripTailLength (decide (k = 0)) q ≤ selectedDeepDepth M k →
          selectedDeepSymbol M k q = (selectedEndModel M k).sym q) ∧
        (∀ q ∈ openStrip, selectedDeepDepth M k + 1 ≤ signedStripTailLength (decide (k = 0)) q →
          selectedDeepSymbol M k q =
            stripTailConstantSymbol ((selectedEndModel M k).c.principal 0)) ∧
        (∀ q c, selectedDeepSymbol M k q (0, c, 0) = c) ∧
        (∀ q ∈ openStrip, (selectedEndModel M k).start <
            signedStripTailLength (decide (k = 0)) q →
          jetPrincipal (selectedDeepSymbol M k q) * jetPrincipal (selectedDeepSymbol M k q) = -1) ∧
        ContDiffOn ℝ ∞ (selectedDeepSymbol M k)
          {q | q ∈ openStrip ∧ (selectedEndModel M k).start <
            signedStripTailLength (decide (k = 0)) q} := by
  exact ⟨sd₁ M, sd₂ M, sd₃ M, sd₄ M, fun k ↦ ⟨sdk1 M k, sdk2 M k, sdk3 M k, sdk4 M k, sdk5 M k,
    sdk6 M k, sdk7 M k⟩⟩

/-- **The collar formula of the fixed deep replacement** (Lemma 2 of C3): beyond depth
`selectedDeepDepth M k - 1` the replaced symbol is `replaceJet (sym q) J_k β_k` with the cutoff
`β_k = stripTailModelCutoff _ (selectedDeepDepth M k)`, and the end symbol is within `1 / ‖J_k‖`
of the constant symbol there (so the conjugating frame `complexPathFrame` is invertible). -/
theorem selectedDeep_collar (M : SelectedLocalModel G φ a hn X d₀ x z u) (k : Fin (n + 1)) :
    ∀ q ∈ openStrip, selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) q →
      selectedDeepSymbol M k q = replaceJet ((selectedEndModel M k).sym q)
          ((selectedEndModel M k).c.principal 0)
          (stripTailModelCutoff (decide (k = 0)) (selectedDeepDepth M k) q) ∧
        ‖(selectedEndModel M k).c.principal 0‖ *
          ‖(selectedEndModel M k).sym q -
            stripTailConstantSymbol ((selectedEndModel M k).c.principal 0)‖ ≤ 1 :=
  ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (selectedEndModel_spec M).2.2)))).2.2.2.2.1 k).2.2.2.2.2.2.2.1

/-- **The total-reality margin of the fixed deep replacement** (Lemma 2 of C3): a margin `θ > 0` of
the two constant end planes (every `P` with `‖P − J_k‖ ≤ θ` keeps them totally real) and
`(2 ‖J_k‖² + 1) ‖sym q − const‖ ≤ θ / 2` beyond depth `selectedDeepDepth M k − 1`, so every interpolated
structure `complexPath (jetPrincipal (sym q)) J_k β` of the collar keeps the end planes totally real. -/
theorem selectedDeep_collar_margin (M : SelectedLocalModel G φ a hn X d₀ x z u) (k : Fin (n + 1)) :
    ∃ θ > (0 : ℝ), (∀ P : Fibre →L[ℝ] Fibre, ‖P - (selectedEndModel M k).c.principal 0‖ ≤ θ →
        ∀ b s, Disjoint ((selectedEndModel M k).c.planes b s)
          (((selectedEndModel M k).c.planes b s).map (P : Fibre →ₗ[ℝ] Fibre))) ∧
      ∀ q ∈ openStrip, selectedDeepDepth M k - 1 < signedStripTailLength (decide (k = 0)) q →
        (2 * ‖(selectedEndModel M k).c.principal 0‖ ^ 2 + 1) *
          ‖(selectedEndModel M k).sym q -
            stripTailConstantSymbol ((selectedEndModel M k).c.principal 0)‖ ≤ θ / 2 :=
  ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (selectedEndModel_spec M).2.2)))).2.2.2.2.1 k).2.2.2.2.2.2.2.2

/-- **The body form of the selected centre row** (the row of `centre_endFrameData`, kept through
Lemma 2): `selectedReplacementRow M w = nativeBodyJetRow (partner coordinates) (Jc w) (Bc w)` with
`Jc w` an almost complex structure compatible with the CONSTANT form
`GraphPolygonReferenceField.modelSymplecticForm u.toFun`, and `Jc`, `Bc` smooth on the surface. -/
theorem selectedReplacementRow_body (M : SelectedLocalModel G φ a hn X d₀ x z u) :
    ∃ (C : ℂ → AlmostComplexStructure Fibre) (Jc Bc : ℂ → Fibre →L[ℝ] Fibre),
      ContDiffOn ℝ ∞ Jc d₀.val.surface ∧ ContDiffOn ℝ ∞ Bc d₀.val.surface ∧
      (∀ w, (GraphPolygonReferenceField.modelSymplecticForm u.toFun).Compatible (C w)) ∧
      EqOn (fun w ↦ (C w).toLinearMap.toContinuousLinearMap) Jc d₀.val.surface ∧
      selectedReplacementRow M = fun w ↦ PolygonBodyLocalization.nativeBodyJetRow
        (polygonPartnerCoordinates (Sₕ) d₀.val d₀.val
          ((harmonicNormalizedSource hn d₀).discTransport (harmonicNormalizedSourceCenter hn d₀))
          ((harmonicNormalizedSource hn d₀).discTransportInverse
            (harmonicNormalizedSourceCenter hn d₀)) w) (Jc w) (Bc w) := by
  obtain ⟨_, _, _, _, h⟩ := (selectedEndModel_spec M).2.2
  exact h.2.2.2.2.2

/-- A window beyond the deep depth lies beyond `start + 4`. -/
theorem selectedDeep_start_add_four_le (M : SelectedLocalModel G φ a hn X d₀ x z u)
    (i : Fin (n + 1)) {a₁ : ℝ} (ha : selectedDeepDepth M i + 1 ≤ a₁) :
    (selectedEndModel M i).start + 4 ≤ a₁ := by
  have := ((selectedDeep_spec M).2.2.2.2 i).1
  linarith

theorem selectedDeep_start_lt (M : SelectedLocalModel G φ a hn X d₀ x z u)
    (i : Fin (n + 1)) {a₁ : ℝ} (ha : selectedDeepDepth M i + 1 ≤ a₁) :
    (selectedEndModel M i).start < a₁ := by
  linarith [selectedDeep_start_add_four_le M i ha]

theorem selectedDeep_one_lt (M : SelectedLocalModel G φ a hn X d₀ x z u)
    (i : Fin (n + 1)) {a₁ : ℝ} (ha : selectedDeepDepth M i + 1 ≤ a₁) : 1 < a₁ := by
  linarith [selectedDeep_start_add_four_le M i ha, (selectedEndModel M i).start_nonneg]

/-- On a window beyond the deep depth the deep symbol is the constant cap symbol. -/
theorem selectedDeepSymbol_eq_capSymbol (M : SelectedLocalModel G φ a hn X d₀ x z u)
    (i : Fin (n + 1)) {a₁ : ℝ} (ha : selectedDeepDepth M i + 1 ≤ a₁) :
    ∀ q ∈ openStrip, a₁ ≤ signedStripTailLength (decide (i = 0)) q →
      selectedDeepSymbol M i q = capSymbol ((selectedEndModel M i).c.principal 0) :=
  fun q hq hqa ↦ (((selectedDeep_spec M).2.2.2.2 i).2.2.2.1 q hq (ha.trans hqa)).trans
    (stripTailConstantSymbol_eq_capSymbol _)

/-- The literal polygon datum is valid and cylindrical on the ends of the selected polygon. -/
theorem selectedHarmonicSobolev : (Sₕ).Valid d₀.val ∧ CylindricalOnEnds (Kd) (Sₕ) (δ⋆) :=
  blockFloerGeometry_harmonicSobolev (P⋆) (J₀) (hJ) (selectedDegree G φ) X d₀.val hn (δ⋆)

/-! ### Input ends -/

section Input

variable (M : SelectedLocalModel G φ a hn X d₀ x z u) {i : Fin (n + 1)} (hi : i ≠ 0) (L : ℝ)
  (γ : CapPath (selectedEndModel M i).c.form (selectedEndModel M i).c.complexStructure
    (selectedEndModel M i).c.lowerPlane (selectedEndModel M i).c.upperPlane)
  {a₁ b₁ : ℝ} (ha : selectedDeepDepth M i + 1 ≤ a₁) (hb : b₁ ≤ L)

include hi ha hb in
/-- **The literal input cap of an input end is glued to the selected polygon along the neck.** -/
theorem selectedInputCapNeck :
    CapNeck (selectedEndModel M i) (Sₕ) (inputCapSobolevData (Rh) i L (δ⋆)) (inputCapDomain d₀.val)
      (inputCapPlanes (Rh) γ i L) (ContinuousLinearMap.id ℝ Jet) a₁ b₁ :=
  inputCapNeck hi (selectedEndModel M i) γ (harmonicPolygonSobolevData_eq d₀.val hn (δ⋆))
    (selectedDeep_start_lt M i ha) (selectedDeep_one_lt M i ha).le hb

include hi ha hb in
/-- **The selected transplant polygon → input cap** (`W^{1,4}`, original norms). -/
@[expose] def selectedInputNeckX (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hsupp : tsupport χ ⊆ Ioo a₁ b₁) : M.W →L[ℝ] selectedInputCapW M i L γ :=
  (selectedInputCapNeck M hi L γ ha hb).toCapX selectedHarmonicSobolev.2 χ hχ hsupp

include hi ha hb in
/-- **The selected transplant input cap → polygon** (`W^{1,4}`, original norms). -/
@[expose] def selectedInputNeckXInv (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hsupp : tsupport χ ⊆ Ioo a₁ b₁) : selectedInputCapW M i L γ →L[ℝ] M.W :=
  (selectedInputCapNeck M hi L γ ha hb).toPolyX selectedHarmonicSobolev.2 χ hχ hsupp

include hi ha hb in
/-- **The selected target transplant polygon → input cap** (`L⁴`, literal frame `T`). -/
@[expose] def selectedInputNeckY (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hsupp : tsupport χ ⊆ Ioo a₁ b₁) :
    PolygonLp (V := Fibre) (Sₕ) 4 →L[ℝ] selectedInputCapY M i L :=
  (selectedInputCapNeck M hi L γ ha hb).toCapY 1 χ hχ hsupp

include hi ha hb in
/-- **The selected target transplant input cap → polygon** (`L⁴`, literal frame `Ti`). -/
@[expose] def selectedInputNeckYInv (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hsupp : tsupport χ ⊆ Ioo a₁ b₁) :
    selectedInputCapY M i L →L[ℝ] PolygonLp (V := Fibre) (Sₕ) 4 :=
  (selectedInputCapNeck M hi L γ ha hb).toPolyY 1 χ hχ hsupp

/-- **(5) Composition polygon → input cap → polygon**: the jet lift of multiplication by `χ₁ χ₂`. -/
theorem selectedInputNeckXInv_X_ae {χ₁ χ₂ : ℝ → ℝ} (hχ₁ : ContDiff ℝ ∞ χ₁)
    (hsupp₁ : tsupport χ₁ ⊆ Ioo a₁ b₁) (hχ₂ : ContDiff ℝ ∞ χ₂) (hsupp₂ : tsupport χ₂ ⊆ Ioo a₁ b₁)
    (v : M.W) :
    ((selectedInputNeckXInv M hi L γ ha hb χ₁ hχ₁ hsupp₁
        (selectedInputNeckX M hi L γ ha hb χ₂ hχ₂ hsupp₂ v)).val : ℂ → Jet) =ᵐ[(Sₕ).measure]
      (capNeckRegion (Rh) i a₁ b₁).indicator (fun w ↦ stripFibreJetField
        (fun q ↦ (χ₁ (signedStripTailLength (decide (i = 0)) q) *
          χ₂ (signedStripTailLength (decide (i = 0)) q)) • ContinuousLinearMap.id ℝ Fibre)
        ((Rh).chartCoordinate i w) (v.val w)) :=
  (selectedInputCapNeck M hi L γ ha hb).toPolyX_toCapX_ae _ hχ₁ hsupp₁ hχ₂ hsupp₂ v

/-- **(5) Composition input cap → polygon → input cap**: the jet lift of multiplication by `χ₁ χ₂`. -/
theorem selectedInputNeckX_XInv_ae {χ₁ χ₂ : ℝ → ℝ} (hχ₁ : ContDiff ℝ ∞ χ₁)
    (hsupp₁ : tsupport χ₁ ⊆ Ioo a₁ b₁) (hχ₂ : ContDiff ℝ ∞ χ₂) (hsupp₂ : tsupport χ₂ ⊆ Ioo a₁ b₁)
    (η : selectedInputCapW M i L γ) :
    ((selectedInputNeckX M hi L γ ha hb χ₁ hχ₁ hsupp₁
        (selectedInputNeckXInv M hi L γ ha hb χ₂ hχ₂ hsupp₂ η)).val : ℂ → Jet)
      =ᵐ[(inputCapSobolevData (Rh) i L (δ⋆)).measure]
      (capNeckRegion (Rh) i a₁ b₁).indicator (fun w ↦ stripFibreJetField
        (fun q ↦ (χ₁ (signedStripTailLength (decide (i = 0)) q) *
          χ₂ (signedStripTailLength (decide (i = 0)) q)) • ContinuousLinearMap.id ℝ Fibre)
        ((Rh).chartCoordinate i w) (η.val w)) :=
  (selectedInputCapNeck M hi L γ ha hb).toCapX_toPolyX_ae _ hχ₁ hsupp₁ hχ₂ hsupp₂ η

/-- **(5) Target composition polygon → input cap → polygon**: multiplication by `χ₁ χ₂`. -/
theorem selectedInputNeckYInv_Y_ae {χ₁ χ₂ : ℝ → ℝ} (hχ₁ : ContDiff ℝ ∞ χ₁)
    (hsupp₁ : tsupport χ₁ ⊆ Ioo a₁ b₁) (hχ₂ : ContDiff ℝ ∞ χ₂) (hsupp₂ : tsupport χ₂ ⊆ Ioo a₁ b₁)
    (y : PolygonLp (V := Fibre) (Sₕ) 4) :
    (selectedInputNeckYInv M hi L γ ha hb χ₁ hχ₁ hsupp₁
        (selectedInputNeckY M hi L γ ha hb χ₂ hχ₂ hsupp₂ y) : ℂ → Fibre) =ᵐ[(Sₕ).measure]
      (capNeckRegion (Rh) i a₁ b₁).indicator (fun w ↦
        (χ₁ (signedStripTailLength (decide (i = 0)) ((Rh).chartCoordinate i w)) *
          χ₂ (signedStripTailLength (decide (i = 0)) ((Rh).chartCoordinate i w))) • y w) := by
  refine ((selectedInputCapNeck M hi L γ ha hb).toPolyY_toCapY_ae 1 1 hχ₁ hsupp₁ hχ₂ hsupp₂
    y).trans (EventuallyEq.of_eq ?_)
  simp only [one_mul]

/-- **(5) Target composition input cap → polygon → input cap**: multiplication by `χ₁ χ₂`. -/
theorem selectedInputNeckY_YInv_ae {χ₁ χ₂ : ℝ → ℝ} (hχ₁ : ContDiff ℝ ∞ χ₁)
    (hsupp₁ : tsupport χ₁ ⊆ Ioo a₁ b₁) (hχ₂ : ContDiff ℝ ∞ χ₂) (hsupp₂ : tsupport χ₂ ⊆ Ioo a₁ b₁)
    (y : selectedInputCapY M i L) :
    (selectedInputNeckY M hi L γ ha hb χ₁ hχ₁ hsupp₁
        (selectedInputNeckYInv M hi L γ ha hb χ₂ hχ₂ hsupp₂ y) : ℂ → Fibre)
      =ᵐ[(inputCapSobolevData (Rh) i L (δ⋆)).measure]
      (capNeckRegion (Rh) i a₁ b₁).indicator (fun w ↦
        (χ₁ (signedStripTailLength (decide (i = 0)) ((Rh).chartCoordinate i w)) *
          χ₂ (signedStripTailLength (decide (i = 0)) ((Rh).chartCoordinate i w))) • y w) := by
  refine ((selectedInputCapNeck M hi L γ ha hb).toCapY_toPolyY_ae 1 1 hχ₁ hsupp₁ hχ₂ hsupp₂
    y).trans (EventuallyEq.of_eq ?_)
  simp only [one_mul]

/-- **(3) Neck norms, input end**: the two measures agree on the neck, the raw jets of every field are
equal there, and the transfer of target classes vanishing off the neck is isometric. -/
theorem selectedInputNeck_norms :
    (Sₕ).measure.restrict (capNeckRegion (Rh) i a₁ b₁) =
        (inputCapSobolevData (Rh) i L (δ⋆)).measure.restrict (capNeckRegion (Rh) i a₁ b₁) ∧
      (∀ w ∈ capNeckRegion (Rh) i a₁ b₁, ∀ ξ : ℂ → Fibre,
        weightedJet (inputCapSobolevData (Rh) i L (δ⋆)) (inputCapDomain d₀.val) ξ w =
          weightedJet (Sₕ) d₀.val ξ w) ∧
      ∀ f : Lp Jet 4 (Sₕ).measure, (∀ᵐ w ∂(Sₕ).measure, w ∉ capNeckRegion (Rh) i a₁ b₁ → f w = 0) →
        ‖neckTransferL (measurableSet_capNeckRegion (Rh) i a₁ b₁)
          (selectedInputCapNeck M hi L γ ha hb).measure_eq f‖ = ‖f‖ :=
  ⟨(selectedInputCapNeck M hi L γ ha hb).measure_eq,
    fun w hw ξ ↦ (selectedInputCapNeck M hi L γ ha hb).jet w hw ξ,
    fun f hf ↦ (selectedInputCapNeck M hi L γ ha hb).norm_neckTransfer_eq f hf⟩

variable {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ Ioo a₁ b₁)

/-- **(1) Formula of the polygon → input cap transplant.** -/
theorem selectedInputNeckX_ae (v : M.W) :
    ((selectedInputNeckX M hi L γ ha hb χ hχ hsupp v).val : ℂ → Jet)
      =ᵐ[(inputCapSobolevData (Rh) i L (δ⋆)).measure]
      (capNeckRegion (Rh) i a₁ b₁).indicator (fun w ↦ stripFibreJetField
        (windowFrame (decide (i = 0)) χ (selectedEndModel M i).C) ((Rh).chartCoordinate i w)
          (v.val w)) :=
  (selectedInputCapNeck M hi L γ ha hb).toCapX_ae _ hχ hsupp v

/-- **(1) Formula of the input cap → polygon transplant.** -/
theorem selectedInputNeckXInv_ae (η : selectedInputCapW M i L γ) :
    ((selectedInputNeckXInv M hi L γ ha hb χ hχ hsupp η).val : ℂ → Jet) =ᵐ[(Sₕ).measure]
      (capNeckRegion (Rh) i a₁ b₁).indicator (fun w ↦ stripFibreJetField
        (windowFrame (decide (i = 0)) χ (selectedEndModel M i).Ci) ((Rh).chartCoordinate i w)
          (η.val w)) :=
  (selectedInputCapNeck M hi L γ ha hb).toPolyX_ae _ hχ hsupp η

/-- **(1) Formula of the target transplant polygon → input cap** (literal `T`). -/
theorem selectedInputNeckY_ae (y : PolygonLp (V := Fibre) (Sₕ) 4) :
    (selectedInputNeckY M hi L γ ha hb χ hχ hsupp y : ℂ → Fibre)
      =ᵐ[(inputCapSobolevData (Rh) i L (δ⋆)).measure]
      (capNeckRegion (Rh) i a₁ b₁).indicator (fun w ↦ (1 : ℝ) •
        windowFrame (decide (i = 0)) χ (selectedEndModel M i).T ((Rh).chartCoordinate i w) (y w)) :=
  (selectedInputCapNeck M hi L γ ha hb).toCapY_ae hχ hsupp 1 y

/-- **(1) Formula of the target transplant input cap → polygon** (literal `Ti`). -/
theorem selectedInputNeckYInv_ae (y : selectedInputCapY M i L) :
    (selectedInputNeckYInv M hi L γ ha hb χ hχ hsupp y : ℂ → Fibre) =ᵐ[(Sₕ).measure]
      (capNeckRegion (Rh) i a₁ b₁).indicator (fun w ↦ (1 : ℝ) •
        windowFrame (decide (i = 0)) χ (selectedEndModel M i).Ti ((Rh).chartCoordinate i w) (y w)) :=
  (selectedInputCapNeck M hi L γ ha hb).toPolyY_ae hχ hsupp 1 y

/-- **(2) Cores, polygon → input cap**: smooth generating fields go to cap generating fields. -/
theorem selectedInputNeckX_coreField {ξ : ℂ → Fibre} (hξ : IsCoreField d₀.val (planes M.A) ξ)
    (v : M.W) (hv : (v.val : ℂ → Jet) =ᵐ[(Sₕ).measure] weightedJet (Sₕ) d₀.val ξ) :
    IsCoreField (inputCapDomain d₀.val) (inputCapPlanes (Rh) γ i L)
        (fun w ↦ windowFrame (decide (i = 0)) χ (selectedEndModel M i).C
          ((Rh).chartCoordinate i w) (ξ w)) ∧
      ((selectedInputNeckX M hi L γ ha hb χ hχ hsupp v).val : ℂ → Jet)
        =ᵐ[(inputCapSobolevData (Rh) i L (δ⋆)).measure]
        weightedJet (inputCapSobolevData (Rh) i L (δ⋆)) (inputCapDomain d₀.val)
          (fun w ↦ windowFrame (decide (i = 0)) χ (selectedEndModel M i).C
            ((Rh).chartCoordinate i w) (ξ w)) :=
  (selectedInputCapNeck M hi L γ ha hb).toCapX_coreField _ hχ hsupp hξ v hv

/-- **(2) Cores, input cap → polygon**: cap generating fields go to polygon generating fields. -/
theorem selectedInputNeckXInv_coreField {η : ℂ → Fibre}
    (hη : IsCoreField (inputCapDomain d₀.val) (inputCapPlanes (Rh) γ i L) η)
    (v : selectedInputCapW M i L γ)
    (hv : (v.val : ℂ → Jet) =ᵐ[(inputCapSobolevData (Rh) i L (δ⋆)).measure]
      weightedJet (inputCapSobolevData (Rh) i L (δ⋆)) (inputCapDomain d₀.val) η) :
    IsCoreField d₀.val (planes M.A) (d₀.val.surface.indicator fun w ↦
        windowFrame (decide (i = 0)) χ (selectedEndModel M i).Ci ((Rh).chartCoordinate i w) (η w)) ∧
      ((selectedInputNeckXInv M hi L γ ha hb χ hχ hsupp v).val : ℂ → Jet) =ᵐ[(Sₕ).measure]
        weightedJet (Sₕ) d₀.val (d₀.val.surface.indicator fun w ↦
          windowFrame (decide (i = 0)) χ (selectedEndModel M i).Ci ((Rh).chartCoordinate i w)
            (η w)) :=
  (selectedInputCapNeck M hi L γ ha hb).toPolyX_coreField _ hχ hsupp hη v hv

/-- **(4) First neck commutator, input end**: `Cap ∘ X − Y ∘ D'` is the value term of the cutoff. -/
theorem selectedInputNeck_commutator_ae (v : M.W) :
    (((selectedInputCapOperator M i L γ).comp (selectedInputNeckX M hi L γ ha hb χ hχ hsupp) -
        (selectedInputNeckY M hi L γ ha hb χ hχ hsupp).comp (selectedDeepOperator M)) v : ℂ → Fibre)
      =ᵐ[(inputCapSobolevData (Rh) i L (δ⋆)).measure]
      (capNeckRegion (Rh) i a₁ b₁).indicator (fun w ↦ (1 : ℝ) • neckValueCoeff (decide (i = 0)) χ
        ((selectedEndModel M i).c.principal 0) (selectedEndModel M i).C ((Rh).chartCoordinate i w)
          (v.val w).1) :=
  (selectedInputCapNeck M hi L γ ha hb).toCap_commutator_ae selectedHarmonicSobolev.2 hχ hsupp
    (selectedDeepOperator M) (selectedDeepRow M) (selectedDeep_spec M).2.2.1
    (selectedDeepSymbol M i) ((selectedDeep_spec M).2.2.2.2 i).2.1 _
    (selectedDeepSymbol_eq_capSymbol M i ha) 1
    (fun j ↦ by rw [ContinuousLinearMap.id_apply, one_smul]) v

/-- **(4) First neck commutator, input end, is compact.** -/
theorem selectedInputNeck_commutator_isCompact :
    IsCompactOperator (⇑((selectedInputCapOperator M i L γ).comp
        (selectedInputNeckX M hi L γ ha hb χ hχ hsupp) -
      (selectedInputNeckY M hi L γ ha hb χ hχ hsupp).comp (selectedDeepOperator M) :
        M.W →L[ℝ] selectedInputCapY M i L)) :=
  (selectedInputCapNeck M hi L γ ha hb).toCap_commutator_isCompact selectedHarmonicSobolev.2 hχ
    hsupp (selectedDeepOperator M) (selectedDeepRow M) (selectedDeep_spec M).2.2.1
    (selectedDeepSymbol M i) ((selectedDeep_spec M).2.2.2.2 i).2.1 _
    (selectedDeepSymbol_eq_capSymbol M i ha) 1
    (fun j ↦ by rw [ContinuousLinearMap.id_apply, one_smul])
    (selectedHarmonicSobolev (X := X)).1
    (selectedWeight_pos G φ).le (selectedDeep_one_lt M i ha)

/-- **(4) Second neck commutator, input end**: `D' ∘ XInv − YInv ∘ Cap` is the value term read in `Ti`. -/
theorem selectedInputNeck_commutatorInv_ae (η : selectedInputCapW M i L γ) :
    (((selectedDeepOperator M).comp (selectedInputNeckXInv M hi L γ ha hb χ hχ hsupp) -
        (selectedInputNeckYInv M hi L γ ha hb χ hχ hsupp).comp (selectedInputCapOperator M i L γ))
          η : ℂ → Fibre) =ᵐ[(Sₕ).measure]
      (capNeckRegion (Rh) i a₁ b₁).indicator (fun w ↦ (selectedEndModel M i).Ti
        ((Rh).chartCoordinate i w) (neckValueCoeff (decide (i = 0)) χ
          ((selectedEndModel M i).c.principal 0) (fun _ ↦ ContinuousLinearMap.id ℝ Fibre)
          ((Rh).chartCoordinate i w) (η.val w).1)) :=
  (selectedInputCapNeck M hi L γ ha hb).toPoly_commutator_ae selectedHarmonicSobolev.2 hχ hsupp
    (selectedDeepOperator M) (selectedDeepRow M) (selectedDeep_spec M).2.2.1
    (selectedDeepSymbol M i) ((selectedDeep_spec M).2.2.2.2 i).2.1 _
    (selectedDeepSymbol_eq_capSymbol M i ha) 1
    (fun j ↦ by rw [ContinuousLinearMap.id_apply, one_smul]) η

/-- **(4) Second neck commutator, input end, is compact.** -/
theorem selectedInputNeck_commutatorInv_isCompact :
    IsCompactOperator (⇑((selectedDeepOperator M).comp
        (selectedInputNeckXInv M hi L γ ha hb χ hχ hsupp) -
      (selectedInputNeckYInv M hi L γ ha hb χ hχ hsupp).comp (selectedInputCapOperator M i L γ) :
        selectedInputCapW M i L γ →L[ℝ] PolygonLp (V := Fibre) (Sₕ) 4)) :=
  (selectedInputCapNeck M hi L γ ha hb).toPoly_commutator_isCompact selectedHarmonicSobolev.2 hχ
    hsupp (selectedDeepOperator M) (selectedDeepRow M) (selectedDeep_spec M).2.2.1
    (selectedDeepSymbol M i) ((selectedDeep_spec M).2.2.2.2 i).2.1 _
    (selectedDeepSymbol_eq_capSymbol M i ha) 1
    (fun j ↦ by rw [ContinuousLinearMap.id_apply, one_smul])
    (selectedHarmonicSobolev (X := X)).1
    (selectedWeight_pos G φ).le (selectedDeep_one_lt M i ha)

end Input

/-! ### The output end -/

section Output

variable (M : SelectedLocalModel G φ a hn X d₀ x z u) (L : ℝ)
  (γ : CapPath (selectedEndModel M 0).c.form (selectedEndModel M 0).c.complexStructure
    (selectedEndModel M 0).c.upperPlane (selectedEndModel M 0).c.lowerPlane)
  {a₁ b₁ : ℝ} (ha : selectedDeepDepth M 0 + 1 ≤ a₁) (hb : b₁ ≤ L)

include ha hb in
/-- **The literal output cap is glued to the selected polygon along the neck** (jet reflection). -/
theorem selectedOutputCapNeck :
    CapNeck (selectedEndModel M 0) (Sₕ) (outputCapSobolevData (Rh) L (δ⋆))
      (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hn)) (outputCapPlanes (Rh) γ L)
      (jetSign : Jet →L[ℝ] Jet) a₁ b₁ :=
  outputCapNeck (selectedEndModel M 0) γ (harmonicPolygonSobolevData_eq d₀.val hn (δ⋆))
    (selectedDeep_start_lt M 0 ha) (selectedDeep_one_lt M 0 ha).le hb

include ha hb in
/-- **The selected transplant polygon → output cap** (`W^{1,4}`, original norms). -/
@[expose] def selectedOutputNeckX (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hsupp : tsupport χ ⊆ Ioo a₁ b₁) : M.W →L[ℝ] selectedOutputCapW M L γ :=
  (selectedOutputCapNeck M L γ ha hb).toCapX selectedHarmonicSobolev.2 χ hχ hsupp

include ha hb in
/-- **The selected transplant output cap → polygon** (`W^{1,4}`, original norms). -/
@[expose] def selectedOutputNeckXInv (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hsupp : tsupport χ ⊆ Ioo a₁ b₁) : selectedOutputCapW M L γ →L[ℝ] M.W :=
  (selectedOutputCapNeck M L γ ha hb).toPolyX selectedHarmonicSobolev.2 χ hχ hsupp

include ha hb in
/-- **The selected target transplant polygon → output cap** (`L⁴`, `-T`). -/
@[expose] def selectedOutputNeckY (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hsupp : tsupport χ ⊆ Ioo a₁ b₁) :
    PolygonLp (V := Fibre) (Sₕ) 4 →L[ℝ] selectedOutputCapY M L :=
  (selectedOutputCapNeck M L γ ha hb).toCapY (-1) χ hχ hsupp

include ha hb in
/-- **The selected target transplant output cap → polygon** (`L⁴`, `-Ti`). -/
@[expose] def selectedOutputNeckYInv (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hsupp : tsupport χ ⊆ Ioo a₁ b₁) :
    selectedOutputCapY M L →L[ℝ] PolygonLp (V := Fibre) (Sₕ) 4 :=
  (selectedOutputCapNeck M L γ ha hb).toPolyY (-1) χ hχ hsupp

/-- **(5) Composition polygon → output cap → polygon**: the jet lift of multiplication by `χ₁ χ₂`. -/
theorem selectedOutputNeckXInv_X_ae {χ₁ χ₂ : ℝ → ℝ} (hχ₁ : ContDiff ℝ ∞ χ₁)
    (hsupp₁ : tsupport χ₁ ⊆ Ioo a₁ b₁) (hχ₂ : ContDiff ℝ ∞ χ₂) (hsupp₂ : tsupport χ₂ ⊆ Ioo a₁ b₁)
    (v : M.W) :
    ((selectedOutputNeckXInv M L γ ha hb χ₁ hχ₁ hsupp₁
        (selectedOutputNeckX M L γ ha hb χ₂ hχ₂ hsupp₂ v)).val : ℂ → Jet) =ᵐ[(Sₕ).measure]
      (capNeckRegion (Rh) 0 a₁ b₁).indicator (fun w ↦ stripFibreJetField
        (fun q ↦ (χ₁ (signedStripTailLength (decide ((0 : Fin (n + 1)) = 0)) q) *
          χ₂ (signedStripTailLength (decide ((0 : Fin (n + 1)) = 0)) q)) •
            ContinuousLinearMap.id ℝ Fibre)
        ((Rh).chartCoordinate 0 w) (v.val w)) :=
  (selectedOutputCapNeck M L γ ha hb).toPolyX_toCapX_ae _ hχ₁ hsupp₁ hχ₂ hsupp₂ v

/-- **(5) Composition output cap → polygon → output cap**: the jet lift of multiplication by
`χ₁ χ₂`, conjugated by the reflection `jetSign`. -/
theorem selectedOutputNeckX_XInv_ae {χ₁ χ₂ : ℝ → ℝ} (hχ₁ : ContDiff ℝ ∞ χ₁)
    (hsupp₁ : tsupport χ₁ ⊆ Ioo a₁ b₁) (hχ₂ : ContDiff ℝ ∞ χ₂) (hsupp₂ : tsupport χ₂ ⊆ Ioo a₁ b₁)
    (η : selectedOutputCapW M L γ) :
    ((selectedOutputNeckX M L γ ha hb χ₁ hχ₁ hsupp₁
        (selectedOutputNeckXInv M L γ ha hb χ₂ hχ₂ hsupp₂ η)).val : ℂ → Jet)
      =ᵐ[(outputCapSobolevData (Rh) L (δ⋆)).measure]
      (capNeckRegion (Rh) 0 a₁ b₁).indicator (fun w ↦ jetSign (stripFibreJetField
        (fun q ↦ (χ₁ (signedStripTailLength (decide ((0 : Fin (n + 1)) = 0)) q) *
          χ₂ (signedStripTailLength (decide ((0 : Fin (n + 1)) = 0)) q)) •
            ContinuousLinearMap.id ℝ Fibre)
        ((Rh).chartCoordinate 0 w) (jetSign (η.val w)))) :=
  (selectedOutputCapNeck M L γ ha hb).toCapX_toPolyX_ae _ hχ₁ hsupp₁ hχ₂ hsupp₂ η

/-- **(5) Target composition polygon → output cap → polygon**: multiplication by `χ₁ χ₂`. -/
theorem selectedOutputNeckYInv_Y_ae {χ₁ χ₂ : ℝ → ℝ} (hχ₁ : ContDiff ℝ ∞ χ₁)
    (hsupp₁ : tsupport χ₁ ⊆ Ioo a₁ b₁) (hχ₂ : ContDiff ℝ ∞ χ₂) (hsupp₂ : tsupport χ₂ ⊆ Ioo a₁ b₁)
    (y : PolygonLp (V := Fibre) (Sₕ) 4) :
    (selectedOutputNeckYInv M L γ ha hb χ₁ hχ₁ hsupp₁
        (selectedOutputNeckY M L γ ha hb χ₂ hχ₂ hsupp₂ y) : ℂ → Fibre) =ᵐ[(Sₕ).measure]
      (capNeckRegion (Rh) 0 a₁ b₁).indicator (fun w ↦
        (χ₁ (signedStripTailLength (decide ((0 : Fin (n + 1)) = 0)) ((Rh).chartCoordinate 0 w)) *
          χ₂ (signedStripTailLength (decide ((0 : Fin (n + 1)) = 0))
            ((Rh).chartCoordinate 0 w))) • y w) := by
  refine ((selectedOutputCapNeck M L γ ha hb).toPolyY_toCapY_ae (-1) (-1) hχ₁ hsupp₁ hχ₂ hsupp₂
    y).trans (EventuallyEq.of_eq ?_)
  simp only [mul_neg, mul_one, neg_neg, one_mul]

/-- **(5) Target composition output cap → polygon → output cap**: multiplication by `χ₁ χ₂`. -/
theorem selectedOutputNeckY_YInv_ae {χ₁ χ₂ : ℝ → ℝ} (hχ₁ : ContDiff ℝ ∞ χ₁)
    (hsupp₁ : tsupport χ₁ ⊆ Ioo a₁ b₁) (hχ₂ : ContDiff ℝ ∞ χ₂) (hsupp₂ : tsupport χ₂ ⊆ Ioo a₁ b₁)
    (y : selectedOutputCapY M L) :
    (selectedOutputNeckY M L γ ha hb χ₁ hχ₁ hsupp₁
        (selectedOutputNeckYInv M L γ ha hb χ₂ hχ₂ hsupp₂ y) : ℂ → Fibre)
      =ᵐ[(outputCapSobolevData (Rh) L (δ⋆)).measure]
      (capNeckRegion (Rh) 0 a₁ b₁).indicator (fun w ↦
        (χ₁ (signedStripTailLength (decide ((0 : Fin (n + 1)) = 0)) ((Rh).chartCoordinate 0 w)) *
          χ₂ (signedStripTailLength (decide ((0 : Fin (n + 1)) = 0))
            ((Rh).chartCoordinate 0 w))) • y w) := by
  refine ((selectedOutputCapNeck M L γ ha hb).toCapY_toPolyY_ae (-1) (-1) hχ₁ hsupp₁ hχ₂ hsupp₂
    y).trans (EventuallyEq.of_eq ?_)
  simp only [mul_neg, mul_one, neg_neg, one_mul]

/-- **(3) Neck norms, output end**: the two measures agree on the neck, the raw cap jets are the
reflected polygon jets there, and the transfer of target classes vanishing off the neck is
isometric. -/
theorem selectedOutputNeck_norms :
    (Sₕ).measure.restrict (capNeckRegion (Rh) 0 a₁ b₁) =
        (outputCapSobolevData (Rh) L (δ⋆)).measure.restrict (capNeckRegion (Rh) 0 a₁ b₁) ∧
      (∀ w ∈ capNeckRegion (Rh) 0 a₁ b₁, ∀ ξ : ℂ → Fibre,
        weightedJet (outputCapSobolevData (Rh) L (δ⋆)) (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hn)) ξ w =
          jetSign (weightedJet (Sₕ) d₀.val ξ w)) ∧
      ∀ f : Lp Jet 4 (Sₕ).measure, (∀ᵐ w ∂(Sₕ).measure, w ∉ capNeckRegion (Rh) 0 a₁ b₁ → f w = 0) →
        ‖neckTransferL (measurableSet_capNeckRegion (Rh) 0 a₁ b₁)
          (selectedOutputCapNeck M L γ ha hb).measure_eq f‖ = ‖f‖ :=
  ⟨(selectedOutputCapNeck M L γ ha hb).measure_eq,
    fun w hw ξ ↦ (selectedOutputCapNeck M L γ ha hb).jet w hw ξ,
    fun f hf ↦ (selectedOutputCapNeck M L γ ha hb).norm_neckTransfer_eq f hf⟩

variable {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ Ioo a₁ b₁)

/-- **(1) Formula of the polygon → output cap transplant** (jet reflection). -/
theorem selectedOutputNeckX_ae (v : M.W) :
    ((selectedOutputNeckX M L γ ha hb χ hχ hsupp v).val : ℂ → Jet)
      =ᵐ[(outputCapSobolevData (Rh) L (δ⋆)).measure]
      (capNeckRegion (Rh) 0 a₁ b₁).indicator (fun w ↦ jetSign (stripFibreJetField
        (windowFrame (decide ((0 : Fin (n + 1)) = 0)) χ (selectedEndModel M 0).C)
          ((Rh).chartCoordinate 0 w) (v.val w))) :=
  (selectedOutputCapNeck M L γ ha hb).toCapX_ae _ hχ hsupp v

/-- **(1) Formula of the output cap → polygon transplant** (jet reflection). -/
theorem selectedOutputNeckXInv_ae (η : selectedOutputCapW M L γ) :
    ((selectedOutputNeckXInv M L γ ha hb χ hχ hsupp η).val : ℂ → Jet) =ᵐ[(Sₕ).measure]
      (capNeckRegion (Rh) 0 a₁ b₁).indicator (fun w ↦ stripFibreJetField
        (windowFrame (decide ((0 : Fin (n + 1)) = 0)) χ (selectedEndModel M 0).Ci)
          ((Rh).chartCoordinate 0 w) (jetSign (η.val w))) :=
  (selectedOutputCapNeck M L γ ha hb).toPolyX_ae _ hχ hsupp η

/-- **(1) Formula of the target transplant polygon → output cap** (literal `T`, factor `-1`). -/
theorem selectedOutputNeckY_ae (y : PolygonLp (V := Fibre) (Sₕ) 4) :
    (selectedOutputNeckY M L γ ha hb χ hχ hsupp y : ℂ → Fibre)
      =ᵐ[(outputCapSobolevData (Rh) L (δ⋆)).measure]
      (capNeckRegion (Rh) 0 a₁ b₁).indicator (fun w ↦ (-1 : ℝ) •
        windowFrame (decide ((0 : Fin (n + 1)) = 0)) χ (selectedEndModel M 0).T
          ((Rh).chartCoordinate 0 w) (y w)) :=
  (selectedOutputCapNeck M L γ ha hb).toCapY_ae hχ hsupp (-1) y

/-- **(1) Formula of the target transplant output cap → polygon** (literal `Ti`, factor `-1`). -/
theorem selectedOutputNeckYInv_ae (y : selectedOutputCapY M L) :
    (selectedOutputNeckYInv M L γ ha hb χ hχ hsupp y : ℂ → Fibre) =ᵐ[(Sₕ).measure]
      (capNeckRegion (Rh) 0 a₁ b₁).indicator (fun w ↦ (-1 : ℝ) •
        windowFrame (decide ((0 : Fin (n + 1)) = 0)) χ (selectedEndModel M 0).Ti
          ((Rh).chartCoordinate 0 w) (y w)) :=
  (selectedOutputCapNeck M L γ ha hb).toPolyY_ae hχ hsupp (-1) y

/-- **(2) Cores, polygon → output cap.** -/
theorem selectedOutputNeckX_coreField {ξ : ℂ → Fibre} (hξ : IsCoreField d₀.val (planes M.A) ξ)
    (v : M.W) (hv : (v.val : ℂ → Jet) =ᵐ[(Sₕ).measure] weightedJet (Sₕ) d₀.val ξ) :
    IsCoreField (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hn)) (outputCapPlanes (Rh) γ L)
        (fun w ↦ windowFrame (decide ((0 : Fin (n + 1)) = 0)) χ (selectedEndModel M 0).C
          ((Rh).chartCoordinate 0 w) (ξ w)) ∧
      ((selectedOutputNeckX M L γ ha hb χ hχ hsupp v).val : ℂ → Jet)
        =ᵐ[(outputCapSobolevData (Rh) L (δ⋆)).measure]
        weightedJet (outputCapSobolevData (Rh) L (δ⋆)) (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hn))
          (fun w ↦ windowFrame (decide ((0 : Fin (n + 1)) = 0)) χ (selectedEndModel M 0).C
            ((Rh).chartCoordinate 0 w) (ξ w)) :=
  (selectedOutputCapNeck M L γ ha hb).toCapX_coreField _ hχ hsupp hξ v hv

/-- **(2) Cores, output cap → polygon.** -/
theorem selectedOutputNeckXInv_coreField {η : ℂ → Fibre}
    (hη : IsCoreField (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hn)) (outputCapPlanes (Rh) γ L) η)
    (v : selectedOutputCapW M L γ)
    (hv : (v.val : ℂ → Jet) =ᵐ[(outputCapSobolevData (Rh) L (δ⋆)).measure]
      weightedJet (outputCapSobolevData (Rh) L (δ⋆)) (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hn)) η) :
    IsCoreField d₀.val (planes M.A) (d₀.val.surface.indicator fun w ↦
        windowFrame (decide ((0 : Fin (n + 1)) = 0)) χ (selectedEndModel M 0).Ci
          ((Rh).chartCoordinate 0 w) (η w)) ∧
      ((selectedOutputNeckXInv M L γ ha hb χ hχ hsupp v).val : ℂ → Jet) =ᵐ[(Sₕ).measure]
        weightedJet (Sₕ) d₀.val (d₀.val.surface.indicator fun w ↦
          windowFrame (decide ((0 : Fin (n + 1)) = 0)) χ (selectedEndModel M 0).Ci
            ((Rh).chartCoordinate 0 w) (η w)) :=
  (selectedOutputCapNeck M L γ ha hb).toPolyX_coreField _ hχ hsupp hη v hv

/-- **(4) First neck commutator, output end**: `Cap ∘ X − Y ∘ D'` is minus the value term. -/
theorem selectedOutputNeck_commutator_ae (v : M.W) :
    (((selectedOutputCapOperator M L γ).comp (selectedOutputNeckX M L γ ha hb χ hχ hsupp) -
        (selectedOutputNeckY M L γ ha hb χ hχ hsupp).comp (selectedDeepOperator M)) v : ℂ → Fibre)
      =ᵐ[(outputCapSobolevData (Rh) L (δ⋆)).measure]
      (capNeckRegion (Rh) 0 a₁ b₁).indicator (fun w ↦ (-1 : ℝ) •
        neckValueCoeff (decide ((0 : Fin (n + 1)) = 0)) χ ((selectedEndModel M 0).c.principal 0)
          (selectedEndModel M 0).C ((Rh).chartCoordinate 0 w) (v.val w).1) :=
  (selectedOutputCapNeck M L γ ha hb).toCap_commutator_ae selectedHarmonicSobolev.2 hχ hsupp
    (selectedDeepOperator M) (selectedDeepRow M) (selectedDeep_spec M).2.2.1
    (selectedDeepSymbol M 0) ((selectedDeep_spec M).2.2.2.2 0).2.1 _
    (selectedDeepSymbol_eq_capSymbol M 0 ha) (-1) (capSymbol_jetSign _) v

/-- **(4) First neck commutator, output end, is compact.** -/
theorem selectedOutputNeck_commutator_isCompact :
    IsCompactOperator (⇑((selectedOutputCapOperator M L γ).comp
        (selectedOutputNeckX M L γ ha hb χ hχ hsupp) -
      (selectedOutputNeckY M L γ ha hb χ hχ hsupp).comp (selectedDeepOperator M) :
        M.W →L[ℝ] selectedOutputCapY M L)) :=
  (selectedOutputCapNeck M L γ ha hb).toCap_commutator_isCompact selectedHarmonicSobolev.2 hχ
    hsupp (selectedDeepOperator M) (selectedDeepRow M) (selectedDeep_spec M).2.2.1
    (selectedDeepSymbol M 0) ((selectedDeep_spec M).2.2.2.2 0).2.1 _
    (selectedDeepSymbol_eq_capSymbol M 0 ha) (-1) (capSymbol_jetSign _)
    (selectedHarmonicSobolev (X := X)).1
    (selectedWeight_pos G φ).le (selectedDeep_one_lt M 0 ha)

/-- **(4) Second neck commutator, output end**: `D' ∘ XInv − YInv ∘ Cap` is the value term read in
`Ti`. -/
theorem selectedOutputNeck_commutatorInv_ae (η : selectedOutputCapW M L γ) :
    (((selectedDeepOperator M).comp (selectedOutputNeckXInv M L γ ha hb χ hχ hsupp) -
        (selectedOutputNeckYInv M L γ ha hb χ hχ hsupp).comp (selectedOutputCapOperator M L γ))
          η : ℂ → Fibre) =ᵐ[(Sₕ).measure]
      (capNeckRegion (Rh) 0 a₁ b₁).indicator (fun w ↦ (selectedEndModel M 0).Ti
        ((Rh).chartCoordinate 0 w) (neckValueCoeff (decide ((0 : Fin (n + 1)) = 0)) χ
          ((selectedEndModel M 0).c.principal 0) (fun _ ↦ ContinuousLinearMap.id ℝ Fibre)
          ((Rh).chartCoordinate 0 w) (η.val w).1)) :=
  (selectedOutputCapNeck M L γ ha hb).toPoly_commutator_ae selectedHarmonicSobolev.2 hχ hsupp
    (selectedDeepOperator M) (selectedDeepRow M) (selectedDeep_spec M).2.2.1
    (selectedDeepSymbol M 0) ((selectedDeep_spec M).2.2.2.2 0).2.1 _
    (selectedDeepSymbol_eq_capSymbol M 0 ha) (-1) (capSymbol_jetSign _) η

/-- **(4) Second neck commutator, output end, is compact.** -/
theorem selectedOutputNeck_commutatorInv_isCompact :
    IsCompactOperator (⇑((selectedDeepOperator M).comp
        (selectedOutputNeckXInv M L γ ha hb χ hχ hsupp) -
      (selectedOutputNeckYInv M L γ ha hb χ hχ hsupp).comp (selectedOutputCapOperator M L γ) :
        selectedOutputCapW M L γ →L[ℝ] PolygonLp (V := Fibre) (Sₕ) 4)) :=
  (selectedOutputCapNeck M L γ ha hb).toPoly_commutator_isCompact selectedHarmonicSobolev.2 hχ
    hsupp (selectedDeepOperator M) (selectedDeepRow M) (selectedDeep_spec M).2.2.1
    (selectedDeepSymbol M 0) ((selectedDeep_spec M).2.2.2.2 0).2.1 _
    (selectedDeepSymbol_eq_capSymbol M 0 ha) (-1) (capSymbol_jetSign _)
    (selectedHarmonicSobolev (X := X)).1
    (selectedWeight_pos G φ).le (selectedDeep_one_lt M 0 ha)

end Output

end JainFirst.Unconditional.Polygon.Caps
