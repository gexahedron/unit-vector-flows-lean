module

public import JainFirst.Unconditional.CylindricalEndBlocks.Characters
public import JainFirst.Unconditional.CylindricalEndBlocks.IndexSplit
public import JainFirst.Unconditional.CylindricalEndBlocks.FullIndex
public import JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
public import JainFirst.Pairwise.NativeCylindricalRigidAligned
public import JainFirst.Pairwise.StageCountsCore
public import JainFirst.Pairwise.EdgeReplacement
import all Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Diagonal block identification for the retained cylindrical complexes (`end-blocks`)

Combines:
* full-dart carrier homeomorphisms and triangular chord decomposition (`Carriers.lean`),
* exact lower/upper disc character restrictions and derived endpoint gauges (`Characters.lean`),
* full Fredholm index equality under the diagonal same-fibre split (`IndexSplit.lean`),
* chart-transport & model-change index invariance `(D) = (E)` and zero-weight frame independence
  `(A) = (B)` (`ChartIndex.lean`),
* self-loop parity `Even (levelIndex sel u)` ⇒ `indexOneQuotient ... x x = ∅` (`SelfParity.lean`),
* intrinsic compact-end round indices `(A) = (B) = (C)`, exact `indexOneQuotient` bijections,
  explicit non-vacuity (`CertifiedProductFrameWeight`), and unconditional `indexOneQuotient`
  finiteness for **all** chord pairs including `x = y` (`FullIndex.lean`),
* the single-witness selected regular tuple carrying `SelectedStageEnergyIndex` and
  `SelectedStageRigidFinite` (`select_originalPacket_regularCylindricalMembers_rigidFinite`),

to identify every diagonal block of the actual weighted cylindrical complex on
`retainedData hQ W p s b` with its corresponding isolated-end Floer complex
`Q.data p (endIndex edge s k)`:

* **Paper-restricted evaluation:** exact literal equality (`=`) after chord relabelling, with zero
  endpoint gauge needed.
* **Independent enlarged-end evaluation (`nativeTraceEndModuliEvaluation`, `k = 0, 1, 2`):**
  explicit diagonal-unit basis isomorphism `Φ ∘ d_end = d_diag ∘ Φ`.
* **Original unmoved pairwise graph exponent (`stageExponent G φ`, `k = 1, 2`):**
  explicit diagonal-unit basis isomorphism intertwining the complete incoming cylindrical
  differential with `TwoBlockAcyclicity.triangular d_anti cross' d_torus` in the exact
  `EdgeComparison.sphereUpper` convention (antidiagonal `insert edge s` upper block, torus `s`
  lower block, forbidden `antidiagonal → torus` block identically `0`).

These differential identifications are proved in **three layers**:
1. Generic equivalence-compatible rigid subsets of `StripModuli` (Part A).
2. Literal `IsolatedStrip` / `StageCounts` complexes (Part B), deriving ambient chord and diagonal
   `Fintype` instances from the isolated ends.
3. **Unconditional `indexOneQuotient` complexes** (Part B2), matching `indexOneQuotient` against
   the intrinsic, compact-frame-independent, `b`-independent, `selection`-independent isolated-end
   quotients `outgoingEndIndexOneQuotient` and `incomingEndIndexOneQuotient`, with **all**
   finiteness (`i ≠ o` and `i = o`) discharged unconditionally at the selected tuple
   `(pStar, S, bStar)` (zero `hP`, zero `hFinEnd`, zero `hFinCross`, zero `hEI` hypotheses!).

Honest scope note: the converse `IsolatedStrip → indexOneQuotient` belongs to its own open lane
(`cross-block-equation--rigid-finiteness` uses `indexOneQuotient`), comparing intrinsic compact
round-frame sections against arbitrary realized charts whose frame derivatives need not be bounded
(`(C) = (D)`) stays outside `StripSectionChart.SectionRealized`, and `pair-square` (`d² = 0`) and
continuation to independently selected ordinary-stage data remain in their own open blueprint actions.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CylindricalEndBlocks

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct
  JainFirst.NativeInterface.V2
  JainFirst.Pairwise JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.GraphCoefficients
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalAdmissible
  JainFirst.Pairwise.NativeCylindricalBroken.Characters
  JainFirst.Pairwise.NativeCylindricalRetainedDiagonal
  JainFirst.Pairwise.NativeCylindricalJointCapAssembly
  JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
  JainFirst.Pairwise.NativeCylindricalSelectedDiagonalRegularity
  JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
  JainFirst.Pairwise.NativeCylindricalRigid
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.NativeBaseStage
  JainFirst.Pairwise.TwoBlockAcyclicity
  JainFirst.Unconditional
  JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalEndData.Escape
  JainFirst.Unconditional.CylindricalEndData.Selection
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.CylindricalRegularity
  JainFirst.Unconditional.CylindricalRegularity.Aligned
  JainFirst.Unconditional.CylindricalRegularity.Diagonal
  JainFirst.Unconditional.CrossBlock
  JainFirst.Unconditional.CrossBlock.RetainedMember

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
set_option quotPrecheck false

local instance endBlocksMainFactFourInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance endBlocksMainVec3FactInst : Fact (Module.finrank ℝ Vec3 = 2 + 1) :=
  ⟨by simp [Vec3]⟩
local instance endBlocksMainSphereManifoldInst : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance endBlocksMainProductManifoldInst {D : Type} [Fintype D] :
    IsManifold (sphereProductModel D) ∞ (D → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

/-! ## General weighted-matrix and triangular-block algebra -/

section MatrixAlgebra

variable {K : Type*} [CommRing K]

/-- Weighted count matrix matching `StageCounts.matrix`: row `y` = output, column `x` = input. -/
def weightedMatrix {α : Type*} (Rigid : α → α → Type*) [∀ x y, Fintype (Rigid x y)]
    (w : ∀ {x y}, Rigid x y → K) : Matrix α α K :=
  fun y x ↦ ∑ q : Rigid x y, w q

/-- Weighted count differential matching `StageCounts.differential`. -/
def weightedDifferential {α : Type*} [Fintype α] [DecidableEq α]
    (Rigid : α → α → Type*) [∀ x y, Fintype (Rigid x y)]
    (w : ∀ {x y}, Rigid x y → K) : (α → K) →ₗ[K] (α → K) :=
  (weightedMatrix Rigid w).mulVecLin

theorem weightedDifferential_apply {α : Type*} [Fintype α] [DecidableEq α]
    (Rigid : α → α → Type*) [∀ x y, Fintype (Rigid x y)]
    (w : ∀ {x y}, Rigid x y → K) (v : α → K) (y : α) :
    weightedDifferential Rigid w v y = ∑ x : α, (∑ q : Rigid x y, w q) * v x := by
  simp only [weightedDifferential, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, weightedMatrix]

/-- Literal agreement with `StageCounts.differential`. -/
theorem stageCounts_differential_eq {V E : Type} [Fintype V] [Fintype E]
    {G : Graph V E} {s : Finset E} (C : StageCounts G s) (f : E → JainFirst.Pairwise.Kˣ)
    [DecidableEq C.Gen] :
    C.differential f =
      weightedDifferential (fun x y : C.Gen ↦ IsolatedStrip x y)
        (fun q ↦ (stripWeight f (C.exponent q) : JainFirst.Pairwise.K)) := by
  apply LinearMap.ext
  intro v
  funext y
  change (C.matrix f).mulVec v y = _
  simp only [Matrix.mulVec, dotProduct, StageCounts.matrix, weightedDifferential_apply]

/-- Diagonal-unit scaling isomorphism on generator functions `(α → K) ≃ₗ[K] (α → K)`. -/
def unitScaleEquiv {α : Type*} (u : α → Kˣ) : (α → K) ≃ₗ[K] (α → K) where
  toFun v x := (u x : K) * v x
  invFun v x := ((u x)⁻¹ : Kˣ) * v x
  map_add' v w := by funext x; simp only [Pi.add_apply]; ring
  map_smul' c v := by funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  left_inv v := by
    funext x
    change ((u x)⁻¹ : Kˣ) * ((u x : K) * v x) = v x
    rw [← mul_assoc]
    have h : (((u x)⁻¹ : Kˣ) : K) * (u x : K) = 1 := by
      exact_mod_cast Units.inv_mul (u x)
    rw [h, one_mul]
  right_inv v := by
    funext x
    change (u x : K) * (((u x)⁻¹ : Kˣ) * v x) = v x
    rw [← mul_assoc]
    have h : (u x : K) * (((u x)⁻¹ : Kˣ) : K) = 1 := by
      exact_mod_cast Units.mul_inv (u x)
    rw [h, one_mul]

@[simp] theorem unitScaleEquiv_apply {α : Type*} (u : α → Kˣ) (v : α → K) (x : α) :
    unitScaleEquiv u v x = (u x : K) * v x := rfl

@[simp] theorem unitScaleEquiv_symm_apply {α : Type*} (u : α → Kˣ) (v : α → K) (x : α) :
    (unitScaleEquiv u).symm v x = (((u x)⁻¹ : Kˣ) : K) * v x := rfl

/-- Pure chord-relabelling isomorphism `(α → K) ≃ₗ[K] (β → K)` sending `δ_x ↦ δ_{e x}`. -/
def chordRelabelEquiv {α β : Type*} (e : α ≃ β) : (α → K) ≃ₗ[K] (β → K) where
  toFun v y := v (e.symm y)
  invFun v x := v (e x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by funext x; simp
  right_inv v := by funext y; simp

@[simp] theorem chordRelabelEquiv_apply {α β : Type*} (e : α ≃ β) (v : α → K) (y : β) :
    chordRelabelEquiv e v y = v (e.symm y) := rfl

@[simp] theorem chordRelabelEquiv_apply_eq {α β : Type*} (e : α ≃ β) (v : α → K) (x : α) :
    chordRelabelEquiv e v (e x) = v x := by simp

/-- Combined diagonal-unit and chord-relabelling basis isomorphism `(α → K) ≃ₗ[K] (β → K)`. -/
def gaugedChordEquiv {α β : Type*} (e : α ≃ β) (u : α → Kˣ) : (α → K) ≃ₗ[K] (β → K) :=
  (unitScaleEquiv u).trans (chordRelabelEquiv e)

/-- Exact matrix-entry equality under a bijection of rigid strips with matching weights. -/
theorem weightedMatrix_congr_eq {α β : Type*} (e : α ≃ β)
    (R₁ : α → α → Type*) [∀ x y, Fintype (R₁ x y)] (w₁ : ∀ {x y}, R₁ x y → K)
    (R₂ : β → β → Type*) [∀ x y, Fintype (R₂ x y)] (w₂ : ∀ {x y}, R₂ x y → K)
    (eqv : ∀ x y, R₁ x y ≃ R₂ (e x) (e y))
    (hw : ∀ x y (q : R₁ x y), w₂ (eqv x y q) = w₁ q)
    (x y : α) :
    weightedMatrix R₂ w₂ (e y) (e x) = weightedMatrix R₁ w₁ y x := by
  simp only [weightedMatrix]
  exact (Fintype.sum_equiv (eqv x y) _ _ (fun q ↦ (hw x y q).symm)).symm

/-- Exact differential equality under chord relabelling when weights match on the nose. -/
theorem weightedDifferential_congr_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (R₁ : α → α → Type*) [∀ x y, Fintype (R₁ x y)] (w₁ : ∀ {x y}, R₁ x y → K)
    (R₂ : β → β → Type*) [∀ x y, Fintype (R₂ x y)] (w₂ : ∀ {x y}, R₂ x y → K)
    (eqv : ∀ x y, R₁ x y ≃ R₂ (e x) (e y))
    (hw : ∀ x y (q : R₁ x y), w₂ (eqv x y q) = w₁ q)
    (v : α → K) :
    chordRelabelEquiv e (weightedDifferential R₁ w₁ v) =
      weightedDifferential R₂ w₂ (chordRelabelEquiv e v) := by
  funext z
  obtain ⟨y, rfl⟩ := e.surjective z
  rw [chordRelabelEquiv_apply_eq, weightedDifferential_apply, weightedDifferential_apply]
  refine (Fintype.sum_equiv e _ _ (fun x ↦ ?_))
  rw [chordRelabelEquiv_apply_eq]
  congr 1
  exact (weightedMatrix_congr_eq e R₁ w₁ R₂ w₂ eqv hw x y).symm

/-- Exact differential intertwining `Φ ∘ d₁ = d₂ ∘ Φ` under diagonal-unit gauge conjugation
`w₂ (eqv x y q) = u y * w₁ q * (u x)⁻¹`. -/
theorem weightedDifferential_congr_unit {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (u : α → Kˣ)
    (R₁ : α → α → Type*) [∀ x y, Fintype (R₁ x y)] (w₁ : ∀ {x y}, R₁ x y → K)
    (R₂ : β → β → Type*) [∀ x y, Fintype (R₂ x y)] (w₂ : ∀ {x y}, R₂ x y → K)
    (eqv : ∀ x y, R₁ x y ≃ R₂ (e x) (e y))
    (hw : ∀ x y (q : R₁ x y), w₂ (eqv x y q) = (u y : K) * w₁ q * (((u x)⁻¹ : Kˣ) : K))
    (v : α → K) :
    gaugedChordEquiv e u (weightedDifferential R₁ w₁ v) =
      weightedDifferential R₂ w₂ (gaugedChordEquiv e u v) := by
  funext z
  obtain ⟨y, rfl⟩ := e.surjective z
  simp only [gaugedChordEquiv, LinearEquiv.trans_apply, chordRelabelEquiv_apply_eq,
    unitScaleEquiv_apply]
  rw [weightedDifferential_apply, weightedDifferential_apply, Finset.mul_sum]
  refine Fintype.sum_equiv e _ _ (fun x ↦ ?_)
  simp only [chordRelabelEquiv_apply_eq, unitScaleEquiv_apply]
  have hsum : ∑ q : R₂ (e x) (e y), w₂ q =
      (u y : K) * (∑ q : R₁ x y, w₁ q) * (((u x)⁻¹ : Kˣ) : K) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact (Fintype.sum_equiv (eqv x y) _ _ (fun q ↦ (hw x y q).symm)).symm
  rw [hsum]
  have hinv : (((u x)⁻¹ : Kˣ) : K) * (u x : K) = 1 := by exact_mod_cast Units.inv_mul (u x)
  calc
    (u y : K) * ((∑ q : R₁ x y, w₁ q) * v x)
      = (u y : K) * (∑ q : R₁ x y, w₁ q) * (1 * v x) := by ring
    _ = (u y : K) * (∑ q : R₁ x y, w₁ q) * ((((u x)⁻¹ : Kˣ) : K) * (u x : K) * v x) := by rw [hinv]
    _ = (u y : K) * (∑ q : R₁ x y, w₁ q) * (((u x)⁻¹ : Kˣ) : K) * ((u x : K) * v x) := by ring

/-- Any intertwining `LinearEquiv` transports both `d² = 0` and `TwoBlockAcyclicity.Acyclic`. -/
theorem square_zero_and_acyclic_iff_of_equiv {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (Φ : M₁ ≃ₗ[K] M₂) {d₁ : M₁ →ₗ[K] M₁} {d₂ : M₂ →ₗ[K] M₂}
    (h : ∀ v, Φ (d₁ v) = d₂ (Φ v)) :
    (d₁.comp d₁ = 0 ↔ d₂.comp d₂ = 0) ∧ (Acyclic d₁ ↔ Acyclic d₂) := by
  have hinv : ∀ w, Φ.symm (d₂ w) = d₁ (Φ.symm w) := fun w ↦ by
    apply Φ.injective
    rw [Φ.apply_symm_apply, h, Φ.apply_symm_apply]
  constructor
  · constructor
    · intro h1; apply LinearMap.ext; intro w
      change d₂ (d₂ w) = 0
      rw [← Φ.apply_symm_apply w, ← h, ← h]
      have hw : d₁ (d₁ (Φ.symm w)) = 0 := congrArg (fun f : M₁ →ₗ[K] M₁ ↦ f (Φ.symm w)) h1
      rw [hw, map_zero]
    · intro h2; apply LinearMap.ext; intro v
      change d₁ (d₁ v) = 0
      apply Φ.injective
      rw [h, h, map_zero]
      exact congrArg (fun f : M₂ →ₗ[K] M₂ ↦ f (Φ v)) h2
  · constructor
    · intro h1 w hw
      have hw' : d₁ (Φ.symm w) = 0 := by rw [← hinv, hw, map_zero]
      obtain ⟨v, hv⟩ := h1 (Φ.symm w) hw'
      exact ⟨Φ v, by rw [← h, hv, Φ.apply_symm_apply]⟩
    · intro h2 v hv
      have hv' : d₂ (Φ v) = 0 := by rw [← h, hv, map_zero]
      obtain ⟨w, hw⟩ := h2 (Φ v) hv'
      exact ⟨Φ.symm w, by rw [← hinv, hw, Φ.symm_apply_apply]⟩

/-- Product-basis isomorphism `(U → K) × (W → K) ≃ₗ[K] (α → K)` induced by `e : U ⊕ W ≃ α`. -/
def sumProdEquiv {U W α : Type*} (e : U ⊕ W ≃ α) :
    ((U → K) × (W → K)) ≃ₗ[K] (α → K) where
  toFun p z := Sum.elim p.1 p.2 (e.symm z)
  invFun v := (fun u ↦ v (e (Sum.inl u)), fun w ↦ v (e (Sum.inr w)))
  map_add' p q := by funext z; simp only [Pi.add_apply]; cases e.symm z <;> rfl
  map_smul' c p := by funext z; simp only [Pi.smul_apply, RingHom.id_apply]; cases e.symm z <;> rfl
  left_inv p := by ext x <;> simp
  right_inv v := by
    funext z
    cases hz : e.symm z with
    | inl u =>
      have : z = e (Sum.inl u) := (e.symm_apply_eq).mp hz
      subst this; simp
    | inr w =>
      have : z = e (Sum.inr w) := (e.symm_apply_eq).mp hz
      subst this; simp

/-- Off-diagonal cross-block linear map `W →ₗ[K] U` read directly from `Rigid (e (inr w)) (e (inl u))`. -/
def crossBlockMap {U W α : Type*} [Fintype W]
    (e : U ⊕ W ≃ α)
    (Rigid : α → α → Type*) [∀ x y, Fintype (Rigid x y)]
    (w : ∀ {x y}, Rigid x y → K) : (W → K) →ₗ[K] (U → K) :=
  Matrix.mulVecLin (fun (y : U) (x : W) ↦ ∑ q : Rigid (e (Sum.inr x)) (e (Sum.inl y)), w q)

/-- **Upper-triangular block decomposition (`TwoBlockAcyclicity.triangular`):**
whenever the forbidden block `U → W` has empty rigid carrier (`IsEmpty (Rigid (inl x) (inr y))`),
the total weighted differential on `α ≃ U ⊕ W` equals `triangular dU cross dW` with diagonal blocks
restricted directly to `U` and `W`. -/
theorem triangular_of_sumEquiv {U W α : Type*} [Fintype U] [Fintype W] [Fintype α]
    [DecidableEq U] [DecidableEq W] [DecidableEq α]
    (e : U ⊕ W ≃ α)
    (Rigid : α → α → Type*) [∀ x y, Fintype (Rigid x y)]
    (w : ∀ {x y}, Rigid x y → K)
    (hZero : ∀ (x : U) (y : W), IsEmpty (Rigid (e (Sum.inl x)) (e (Sum.inr y))))
    (p : (U → K) × (W → K)) :
    sumProdEquiv e
        (triangular
          (weightedDifferential (fun x y : U ↦ Rigid (e (Sum.inl x)) (e (Sum.inl y)))
            (fun q ↦ w q))
          (crossBlockMap e Rigid w)
          (weightedDifferential (fun x y : W ↦ Rigid (e (Sum.inr x)) (e (Sum.inr y)))
            (fun q ↦ w q))
          p) =
      weightedDifferential Rigid w (sumProdEquiv e p) := by
  funext z
  obtain ⟨s, rfl⟩ := e.surjective z
  rw [weightedDifferential_apply]
  have hsplit := Fintype.sum_equiv e (fun t : U ⊕ W ↦
      (∑ q : Rigid (e t) (e s), w q) * sumProdEquiv e p (e t))
    (fun x : α ↦ (∑ q : Rigid x (e s), w q) * sumProdEquiv e p x) (fun _ ↦ rfl)
  rw [← hsplit, Fintype.sum_sum_type]
  cases s with
  | inl y =>
    simp only [sumProdEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, triangular_apply, Pi.add_apply,
      weightedDifferential_apply, crossBlockMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  | inr y =>
    simp only [sumProdEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, triangular_apply,
      weightedDifferential_apply]
    have h0 : ∑ x : U, (∑ q : Rigid (e (Sum.inl x)) (e (Sum.inr y)), w q) * p.1 x = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      have := hZero x y
      simp
    rw [h0, zero_add]

/-- **Gauged upper-triangular block decomposition:** conjugates the two diagonal blocks of
`triangular dU cross dW` independently along `ΦU : U₁ ≃ₗ U₂` and `ΦW : W₁ ≃ₗ W₂`. -/
theorem triangular_prodMap_intertwine {U₁ U₂ W₁ W₂ : Type*}
    [AddCommGroup U₁] [Module K U₁] [AddCommGroup U₂] [Module K U₂]
    [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]
    (ΦU : U₁ ≃ₗ[K] U₂) (ΦW : W₁ ≃ₗ[K] W₂)
    {dU₁ : U₁ →ₗ[K] U₁} {dU₂ : U₂ →ₗ[K] U₂}
    {dW₁ : W₁ →ₗ[K] W₁} {dW₂ : W₂ →ₗ[K] W₂}
    (cross₂ : W₂ →ₗ[K] U₂)
    (hU : ∀ u, ΦU (dU₁ u) = dU₂ (ΦU u))
    (hW : ∀ w, ΦW (dW₁ w) = dW₂ (ΦW w))
    (p : U₁ × W₁) :
    (ΦU.prodCongr ΦW)
        (triangular dU₁ (ΦU.symm.toLinearMap.comp (cross₂.comp ΦW.toLinearMap)) dW₁ p) =
      triangular dU₂ cross₂ dW₂ ((ΦU.prodCongr ΦW) p) := by
  apply Prod.ext
  · change ΦU (dU₁ p.1 + ΦU.symm (cross₂ (ΦW p.2))) = dU₂ (ΦU p.1) + cross₂ (ΦW p.2)
    rw [map_add, hU, ΦU.apply_symm_apply]
  · change ΦW (dW₁ p.2) = dW₂ (ΦW p.2)
    exact hW p.2

end MatrixAlgebra

/-! ## Retained-member block identifications (arbitrary rigid predicates & `IsolatedStrip`) -/

section RetainedBlocks

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "P₀" => originalHeightData hRef upper hUpper a (∅, false)
local notation "Moved" => originalMovedLower G hRef upper hUpper a
local notation "C₀" => compactSupport edge Moved
local notation "Rest" s:max => remainingStage edge s
local notation "L₀" profile:max => cobordismFixedBoundaryLower profile C₀
local notation "L₁" s:max => cobordismFixedBoundaryUpper hR (Rest s)
local notation "EndSup" i:max => nativeTraceEndUpperSupport hR (Fact.out (p := R < 1 / 8)) edge i
local notation "hSmall" => Fact.out (p := R < 1 / 8)
local notation "OutChord" p:max s:max b:max =>
  HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).outgoingProfile) (L₁ s)
local notation "InChord" p:max s:max b:max =>
  HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).incomingProfile) (L₁ s)
local notation "EndC" p:max i:max =>
  HamiltonianChord (Q.data p i) G.vertexConstraint (EndSup i)
local notation "StageC" p:max s':max =>
  HamiltonianChord (Q.data p (s', false)) G.vertexConstraint (edgeStage s')

/-! ### Part A: Arbitrary equivalence-compatible rigid subset of `StripModuli` -/

section GenericPredicate

variable {K : Type} [Field K] (p : HilbertParameters) (s : Finset E) (b : HilbertParameters)
  (f : E → Kˣ)

/-- **Outgoing diagonal block equality (arbitrary rigid subset, paper-restricted evaluation):**
applies to both `IsolatedStrip` and `indexOneQuotient` whenever the predicate is preserved by
`outgoingFullModuliHomeomorph`. -/
theorem outgoing_pred_paper_eq
    [Fintype (EndC p (endIndex edge s 0))] [Fintype (OutChord p s b)]
    [DecidableEq (EndC p (endIndex edge s 0))] [DecidableEq (OutChord p s b)]
    (Pend : ∀ {x y : EndC p (endIndex edge s 0)}, StripModuli x y → Prop)
    (Pcyl : ∀ {x y : OutChord p s b}, StripModuli x y → Prop)
    (hP : ∀ {x y} (q : StripModuli x y),
      Pend q ↔ Pcyl (outgoingFullModuliHomeomorph hQ W p s b q))
    [∀ x y, Fintype {q : StripModuli x y // Pend q}]
    [∀ x y, Fintype {q : StripModuli x y // Pcyl q}]
    (v : EndC p (endIndex edge s 0) → K) :
    chordRelabelEquiv (outgoingFullChordEquiv hQ W p s b)
        (weightedDifferential (fun x y ↦ {q : StripModuli x y // Pend q})
          (fun q ↦ (stripWeight f (-outgoingPaperModuliEvaluation hQ W p s q.val) : K)) v) =
      weightedDifferential (fun x y ↦ {q : StripModuli x y // Pcyl q})
        (fun q ↦ (retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRef)
          (upper := upper) (hUpper := hUpper) (hR := hR) (a := a)
          s (WB).outgoingProfile f q.val.polygonClass : K))
        (chordRelabelEquiv (outgoingFullChordEquiv hQ W p s b) v) := by
  apply weightedDifferential_congr_eq (outgoingFullChordEquiv hQ W p s b)
    (eqv := fun x y ↦ (outgoingFullModuliHomeomorph hQ W p s b).toEquiv.subtypeEquiv
      (fun q ↦ hP q))
  intro x y q
  change (stripWeight f (-(retainedMovingEvaluation (G := G) (φ := φ) (edge := edge)
      (hRef := hRef) (upper := upper) (hUpper := hUpper) (hR := hR) (a := a)
      s (WB).outgoingProfile
      (outgoingFullModuliHomeomorph hQ W p s b q.val).polygonClass)) : K) = _
  rw [outgoingFullModuli_paperEvaluation hQ W p s b q.val]

/-- **Outgoing diagonal block isomorphism (arbitrary rigid subset, independent
`nativeTraceEndModuliEvaluation`):** explicit diagonal-unit basis scaling. -/
theorem outgoing_pred_nativeTraceEnd_iso
    [Fintype (EndC p (endIndex edge s 0))] [Fintype (OutChord p s b)]
    [DecidableEq (EndC p (endIndex edge s 0))] [DecidableEq (OutChord p s b)]
    (Pend : ∀ {x y : EndC p (endIndex edge s 0)}, StripModuli x y → Prop)
    (Pcyl : ∀ {x y : OutChord p s b}, StripModuli x y → Prop)
    (hP : ∀ {x y} (q : StripModuli x y),
      Pend q ↔ Pcyl (outgoingFullModuliHomeomorph hQ W p s b q))
    [∀ x y, Fintype {q : StripModuli x y // Pend q}]
    [∀ x y, Fintype {q : StripModuli x y // Pcyl q}]
    (v : EndC p (endIndex edge s 0) → K) :
    let u := fun x ↦ stripWeight f (outgoingNativeTraceEndGauge hQ W p s x)
    gaugedChordEquiv (outgoingFullChordEquiv hQ W p s b) u
        (weightedDifferential (fun x y ↦ {q : StripModuli x y // Pend q})
          (fun q ↦ (stripWeight f (-nativeTraceEndModuliEvaluation G φ hR hSmall edge
            (Q.data p (endIndex edge s 0)) (endIndex edge s 0) q.val) : K)) v) =
      weightedDifferential (fun x y ↦ {q : StripModuli x y // Pcyl q})
        (fun q ↦ (retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRef)
          (upper := upper) (hUpper := hUpper) (hR := hR) (a := a)
          s (WB).outgoingProfile f q.val.polygonClass : K))
        (gaugedChordEquiv (outgoingFullChordEquiv hQ W p s b) u v) := by
  apply weightedDifferential_congr_unit (outgoingFullChordEquiv hQ W p s b)
    (fun x ↦ stripWeight f (outgoingNativeTraceEndGauge hQ W p s x))
    (eqv := fun x y ↦ (outgoingFullModuliHomeomorph hQ W p s b).toEquiv.subtypeEquiv
      (fun q ↦ hP q))
  intro x y q
  have h := outgoingFullModuli_weight_eq_nativeTraceEnd hQ W p s b f q.val
  exact_mod_cast h

/-- **Incoming diagonal block & triangular decomposition (arbitrary rigid subset,
paper-restricted evaluation):** identifies the full incoming differential on
`retainedData hQ W p s b` with `TwoBlockAcyclicity.triangular d_anti cross d_torus`. -/
theorem incoming_pred_triangular_paper_eq (he : edge ∉ s)
    [Fintype (StageC p (insert edge s))] [Fintype (StageC p s)]
    [Fintype (InChord p s b)]
    [DecidableEq (StageC p (insert edge s))] [DecidableEq (StageC p s)]
    [DecidableEq (InChord p s b)]
    (Panti : ∀ {x y : StageC p (insert edge s)}, StripModuli x y → Prop)
    (Ptorus : ∀ {x y : StageC p s}, StripModuli x y → Prop)
    (Pcyl : ∀ {x y : InChord p s b}, StripModuli x y → Prop)
    (hAnti : ∀ {x y} (q : StripModuli x y),
      Panti q ↔ Pcyl (incomingFullModuliHomeomorph hQ W p s he b 1 q))
    (hTorus : ∀ {x y} (q : StripModuli x y),
      Ptorus q ↔ Pcyl (incomingFullModuliHomeomorph hQ W p s he b 0 q))
    [∀ x y, Fintype {q : StripModuli x y // Panti q}]
    [∀ x y, Fintype {q : StripModuli x y // Ptorus q}]
    [∀ x y, Fintype {q : StripModuli x y // Pcyl q}]
    (pair : (StageC p (insert edge s) → K) × (StageC p s → K)) :
    let e := incomingChordSumEquiv hQ W p s he b
    let wCyl := fun {x y : InChord p s b} (q : {q : StripModuli x y // Pcyl q}) ↦
      (retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRef)
        (upper := upper) (hUpper := hUpper) (hR := hR) (a := a)
        s (WB).incomingProfile f q.val.polygonClass : K)
    let dAnti := weightedDifferential (fun x y ↦ {q : StripModuli x y // Panti q})
      (fun q ↦ (stripWeight f (-incomingPaperModuliEvaluation hQ W p s he 1 q.val) : K))
    let dTorus := weightedDifferential (fun x y ↦ {q : StripModuli x y // Ptorus q})
      (fun q ↦ (stripWeight f (-incomingPaperModuliEvaluation hQ W p s he 0 q.val) : K))
    sumProdEquiv e (triangular dAnti (crossBlockMap e (fun x y ↦ {q : StripModuli x y // Pcyl q}) wCyl) dTorus pair) =
      weightedDifferential (fun x y ↦ {q : StripModuli x y // Pcyl q}) wCyl (sumProdEquiv e pair) := by
  intro e wCyl dAnti dTorus
  have hEmpty : ∀ (x : StageC p (insert edge s)) (y : StageC p s),
      IsEmpty {q : StripModuli (e (Sum.inl x)) (e (Sum.inr y)) // Pcyl q} := fun x y ↦ by
    refine ⟨fun q ↦ ?_⟩
    exact Quotient.inductionOn q.val fun u ↦
      (incoming_anti_to_torus_isEmpty hQ W p s he b x y).false u.val
  have hTri := triangular_of_sumEquiv e (fun x y ↦ {q : StripModuli x y // Pcyl q}) wCyl hEmpty pair
  have hAntiEq : dAnti =
      weightedDifferential (fun x y ↦ {q : StripModuli (e (Sum.inl x)) (e (Sum.inl y)) // Pcyl q})
        (fun q ↦ wCyl q) := by
    apply LinearMap.ext; intro v
    have h := weightedDifferential_congr_eq (Equiv.refl _)
      (fun x y ↦ {q : StripModuli x y // Panti q})
      (fun q ↦ (stripWeight f (-incomingPaperModuliEvaluation hQ W p s he 1 q.val) : K))
      (fun x y ↦ {q : StripModuli (e (Sum.inl x)) (e (Sum.inl y)) // Pcyl q})
      (fun q ↦ wCyl q)
      (fun x y ↦ (incomingFullModuliHomeomorph hQ W p s he b 1).toEquiv.subtypeEquiv
        (fun q ↦ hAnti q))
      (fun x y q ↦ by
        change (stripWeight f (-(retainedMovingEvaluation (G := G) (φ := φ) (edge := edge)
          (hRef := hRef) (upper := upper) (hUpper := hUpper) (hR := hR) (a := a)
          s (WB).incomingProfile
          (incomingFullModuliHomeomorph hQ W p s he b 1 q.val).polygonClass)) : K) = _
        rw [incomingFullModuli_paperEvaluation hQ W p s he b 1 q.val]) v
    exact h
  have hTorusEq : dTorus =
      weightedDifferential (fun x y ↦ {q : StripModuli (e (Sum.inr x)) (e (Sum.inr y)) // Pcyl q})
        (fun q ↦ wCyl q) := by
    apply LinearMap.ext; intro v
    have h := weightedDifferential_congr_eq (Equiv.refl _)
      (fun x y ↦ {q : StripModuli x y // Ptorus q})
      (fun q ↦ (stripWeight f (-incomingPaperModuliEvaluation hQ W p s he 0 q.val) : K))
      (fun x y ↦ {q : StripModuli (e (Sum.inr x)) (e (Sum.inr y)) // Pcyl q})
      (fun q ↦ wCyl q)
      (fun x y ↦ (incomingFullModuliHomeomorph hQ W p s he b 0).toEquiv.subtypeEquiv
        (fun q ↦ hTorus q))
      (fun x y q ↦ by
        change (stripWeight f (-(retainedMovingEvaluation (G := G) (φ := φ) (edge := edge)
          (hRef := hRef) (upper := upper) (hUpper := hUpper) (hR := hR) (a := a)
          s (WB).incomingProfile
          (incomingFullModuliHomeomorph hQ W p s he b 0 q.val).polygonClass)) : K) = _
        rw [incomingFullModuli_paperEvaluation hQ W p s he b 0 q.val]) v
    exact h
  rw [hAntiEq, hTorusEq]
  exact hTri

/-- **Incoming triangular block isomorphism against independent `nativeTraceEndModuliEvaluation`
(arbitrary rigid subset):** intertwines `triangular d_anti_nat cross' d_torus_nat` with the full
incoming cylindrical differential via explicit diagonal-unit basis scaling. -/
theorem incoming_pred_triangular_nativeTraceEnd_iso (he : edge ∉ s)
    [Fintype (StageC p (insert edge s))] [Fintype (StageC p s)]
    [Fintype (InChord p s b)]
    [DecidableEq (StageC p (insert edge s))] [DecidableEq (StageC p s)]
    [DecidableEq (InChord p s b)]
    (Panti : ∀ {x y : StageC p (insert edge s)}, StripModuli x y → Prop)
    (Ptorus : ∀ {x y : StageC p s}, StripModuli x y → Prop)
    (Pcyl : ∀ {x y : InChord p s b}, StripModuli x y → Prop)
    (hAnti : ∀ {x y} (q : StripModuli x y),
      Panti q ↔ Pcyl (incomingFullModuliHomeomorph hQ W p s he b 1 q))
    (hTorus : ∀ {x y} (q : StripModuli x y),
      Ptorus q ↔ Pcyl (incomingFullModuliHomeomorph hQ W p s he b 0 q))
    [∀ x y, Fintype {q : StripModuli x y // Panti q}]
    [∀ x y, Fintype {q : StripModuli x y // Ptorus q}]
    [∀ x y, Fintype {q : StripModuli x y // Pcyl q}]
    (pair : (StageC p (insert edge s) → K) × (StageC p s → K)) :
    let e := incomingChordSumEquiv hQ W p s he b
    let ΦA := unitScaleEquiv (fun x : StageC p (insert edge s) ↦
      stripWeight f (incomingNativeTraceEndGauge hQ W p s he 1 x))
    let ΦT := unitScaleEquiv (fun x : StageC p s ↦
      stripWeight f (incomingNativeTraceEndGauge hQ W p s he 0 x))
    let Ψ := (ΦA.prodCongr ΦT).trans (sumProdEquiv e)
    let wCyl := fun {x y : InChord p s b} (q : {q : StripModuli x y // Pcyl q}) ↦
      (retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRef)
        (upper := upper) (hUpper := hUpper) (hR := hR) (a := a)
        s (WB).incomingProfile f q.val.polygonClass : K)
    let dAnti := weightedDifferential (fun x y ↦ {q : StripModuli x y // Panti q})
      (fun q ↦ (stripWeight f (-nativeTraceEndModuliEvaluation G φ hR hSmall edge
        (Q.data p (insert edge s, false)) (insert edge s, false) q.val) : K))
    let dTorus := weightedDifferential (fun x y ↦ {q : StripModuli x y // Ptorus q})
      (fun q ↦ (stripWeight f (-nativeTraceEndModuliEvaluation G φ hR hSmall edge
        (Q.data p (s, false)) (s, false) q.val) : K))
    let cross' := ΦA.symm.toLinearMap.comp
      ((crossBlockMap e (fun x y ↦ {q : StripModuli x y // Pcyl q}) wCyl).comp ΦT.toLinearMap)
    Ψ (triangular dAnti cross' dTorus pair) =
      weightedDifferential (fun x y ↦ {q : StripModuli x y // Pcyl q}) wCyl (Ψ pair) := by
  intro e ΦA ΦT Ψ wCyl dAnti dTorus cross'
  have hU (u : StageC p (insert edge s) → K) :
      ΦA (dAnti u) =
        weightedDifferential (fun x y ↦ {q : StripModuli x y // Panti q})
          (fun q ↦ (stripWeight f (-incomingPaperModuliEvaluation hQ W p s he 1 q.val) : K))
          (ΦA u) := by
    have h := weightedDifferential_congr_unit (Equiv.refl (StageC p (insert edge s)))
      (fun x : StageC p (insert edge s) ↦
        stripWeight f (incomingNativeTraceEndGauge hQ W p s he 1 x))
      (fun x y ↦ {q : StripModuli x y // Panti q})
      (fun q ↦ (stripWeight f (-nativeTraceEndModuliEvaluation G φ hR hSmall edge
        (Q.data p (insert edge s, false)) (insert edge s, false) q.val) : K))
      (fun x y ↦ {q : StripModuli x y // Panti q})
      (fun q ↦ (stripWeight f (-incomingPaperModuliEvaluation hQ W p s he 1 q.val) : K))
      (fun _ _ ↦ Equiv.refl _)
      (fun x y q ↦ by
        have hpaper : stripWeight f (-incomingPaperModuliEvaluation hQ W p s he 1 q.val) =
            retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRef)
              (upper := upper) (hUpper := hUpper) (hR := hR) (a := a)
              s (WB).incomingProfile f
              (incomingFullModuliHomeomorph hQ W p s he b 1 q.val).polygonClass :=
          congrArg (fun z ↦ stripWeight f (-z))
            (incomingFullModuli_paperEvaluation hQ W p s he b 1 q.val).symm
        exact_mod_cast hpaper.trans
          (incomingFullModuli_weight_eq_nativeTraceEnd hQ W p s he b 1 f q.val)) u
    exact h
  have hW (w : StageC p s → K) :
      ΦT (dTorus w) =
        weightedDifferential (fun x y ↦ {q : StripModuli x y // Ptorus q})
          (fun q ↦ (stripWeight f (-incomingPaperModuliEvaluation hQ W p s he 0 q.val) : K))
          (ΦT w) := by
    have h := weightedDifferential_congr_unit (Equiv.refl (StageC p s))
      (fun x : StageC p s ↦ stripWeight f (incomingNativeTraceEndGauge hQ W p s he 0 x))
      (fun x y ↦ {q : StripModuli x y // Ptorus q})
      (fun q ↦ (stripWeight f (-nativeTraceEndModuliEvaluation G φ hR hSmall edge
        (Q.data p (s, false)) (s, false) q.val) : K))
      (fun x y ↦ {q : StripModuli x y // Ptorus q})
      (fun q ↦ (stripWeight f (-incomingPaperModuliEvaluation hQ W p s he 0 q.val) : K))
      (fun _ _ ↦ Equiv.refl _)
      (fun x y q ↦ by
        have hpaper : stripWeight f (-incomingPaperModuliEvaluation hQ W p s he 0 q.val) =
            retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRef)
              (upper := upper) (hUpper := hUpper) (hR := hR) (a := a)
              s (WB).incomingProfile f
              (incomingFullModuliHomeomorph hQ W p s he b 0 q.val).polygonClass :=
          congrArg (fun z ↦ stripWeight f (-z))
            (incomingFullModuli_paperEvaluation hQ W p s he b 0 q.val).symm
        exact_mod_cast hpaper.trans
          (incomingFullModuli_weight_eq_nativeTraceEnd hQ W p s he b 0 f q.val)) w
    exact h
  dsimp only [Ψ, LinearEquiv.trans_apply]
  rw [triangular_prodMap_intertwine ΦA ΦT _ hU hW pair]
  exact incoming_pred_triangular_paper_eq hQ W p s b f he Panti Ptorus Pcyl hAnti hTorus _

/-- **Incoming triangular block isomorphism directly against original unmoved
`GraphCoefficients.stageExponent G φ` (arbitrary rigid subset).** -/
theorem incoming_pred_triangular_stageExponent_iso (he : edge ∉ s)
    [Fintype (StageC p (insert edge s))] [Fintype (StageC p s)]
    [Fintype (InChord p s b)]
    [DecidableEq (StageC p (insert edge s))] [DecidableEq (StageC p s)]
    [DecidableEq (InChord p s b)]
    (Panti : ∀ {x y : StageC p (insert edge s)}, StripModuli x y → Prop)
    (Ptorus : ∀ {x y : StageC p s}, StripModuli x y → Prop)
    (Pcyl : ∀ {x y : InChord p s b}, StripModuli x y → Prop)
    (hAnti : ∀ {x y} (q : StripModuli x y),
      Panti q ↔ Pcyl (incomingFullModuliHomeomorph hQ W p s he b 1 q))
    (hTorus : ∀ {x y} (q : StripModuli x y),
      Ptorus q ↔ Pcyl (incomingFullModuliHomeomorph hQ W p s he b 0 q))
    [∀ x y, Fintype {q : StripModuli x y // Panti q}]
    [∀ x y, Fintype {q : StripModuli x y // Ptorus q}]
    [∀ x y, Fintype {q : StripModuli x y // Pcyl q}]
    (pair : (StageC p (insert edge s) → K) × (StageC p s → K)) :
    let e := incomingChordSumEquiv hQ W p s he b
    let ΦA := unitScaleEquiv (fun x ↦ stripWeight f (incomingAntiGraphGauge hQ W p s he x))
    let ΦT := unitScaleEquiv (fun x ↦ stripWeight f (incomingTorusGraphGauge hQ W p s he x))
    let Ψ := (ΦA.prodCongr ΦT).trans (sumProdEquiv e)
    let wCyl := fun {x y : InChord p s b} (q : {q : StripModuli x y // Pcyl q}) ↦
      (retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRef)
        (upper := upper) (hUpper := hUpper) (hR := hR) (a := a)
        s (WB).incomingProfile f q.val.polygonClass : K)
    let dAnti := weightedDifferential (fun x y ↦ {q : StripModuli x y // Panti q})
      (fun q ↦ (stripWeight f (stageExponent G φ (insert edge s) q.val.polygonClass) : K))
    let dTorus := weightedDifferential (fun x y ↦ {q : StripModuli x y // Ptorus q})
      (fun q ↦ (stripWeight f (stageExponent G φ s q.val.polygonClass) : K))
    let cross' := ΦA.symm.toLinearMap.comp
      ((crossBlockMap e (fun x y ↦ {q : StripModuli x y // Pcyl q}) wCyl).comp ΦT.toLinearMap)
    Ψ (triangular dAnti cross' dTorus pair) =
      weightedDifferential (fun x y ↦ {q : StripModuli x y // Pcyl q}) wCyl (Ψ pair) := by
  intro e ΦA ΦT Ψ wCyl dAnti dTorus cross'
  have hU (u : StageC p (insert edge s) → K) :
      ΦA (dAnti u) =
        weightedDifferential (fun x y ↦ {q : StripModuli x y // Panti q})
          (fun q ↦ (stripWeight f (-incomingPaperModuliEvaluation hQ W p s he 1 q.val) : K))
          (ΦA u) := by
    have h := weightedDifferential_congr_unit (Equiv.refl (StageC p (insert edge s)))
      (fun x : StageC p (insert edge s) ↦ stripWeight f (incomingAntiGraphGauge hQ W p s he x))
      (fun x y ↦ {q : StripModuli x y // Panti q})
      (fun q ↦ (stripWeight f (stageExponent G φ (insert edge s) q.val.polygonClass) : K))
      (fun x y ↦ {q : StripModuli x y // Panti q})
      (fun q ↦ (stripWeight f (-incomingPaperModuliEvaluation hQ W p s he 1 q.val) : K))
      (fun _ _ ↦ Equiv.refl _)
      (fun x y q ↦ by
        have hpaper : stripWeight f (-incomingPaperModuliEvaluation hQ W p s he 1 q.val) =
            retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRef)
              (upper := upper) (hUpper := hUpper) (hR := hR) (a := a)
              s (WB).incomingProfile f
              (incomingFullModuliHomeomorph hQ W p s he b 1 q.val).polygonClass :=
          congrArg (fun z ↦ stripWeight f (-z))
            (incomingFullModuli_paperEvaluation hQ W p s he b 1 q.val).symm
        exact_mod_cast hpaper.trans
          (incomingAnti_weight_eq_stageExponent hQ W p s he b f q.val)) u
    exact h
  have hW (w : StageC p s → K) :
      ΦT (dTorus w) =
        weightedDifferential (fun x y ↦ {q : StripModuli x y // Ptorus q})
          (fun q ↦ (stripWeight f (-incomingPaperModuliEvaluation hQ W p s he 0 q.val) : K))
          (ΦT w) := by
    have h := weightedDifferential_congr_unit (Equiv.refl (StageC p s))
      (fun x : StageC p s ↦ stripWeight f (incomingTorusGraphGauge hQ W p s he x))
      (fun x y ↦ {q : StripModuli x y // Ptorus q})
      (fun q ↦ (stripWeight f (stageExponent G φ s q.val.polygonClass) : K))
      (fun x y ↦ {q : StripModuli x y // Ptorus q})
      (fun q ↦ (stripWeight f (-incomingPaperModuliEvaluation hQ W p s he 0 q.val) : K))
      (fun _ _ ↦ Equiv.refl _)
      (fun x y q ↦ by
        have hpaper : stripWeight f (-incomingPaperModuliEvaluation hQ W p s he 0 q.val) =
            retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRef)
              (upper := upper) (hUpper := hUpper) (hR := hR) (a := a)
              s (WB).incomingProfile f
              (incomingFullModuliHomeomorph hQ W p s he b 0 q.val).polygonClass :=
          congrArg (fun z ↦ stripWeight f (-z))
            (incomingFullModuli_paperEvaluation hQ W p s he b 0 q.val).symm
        exact_mod_cast hpaper.trans
          (incomingTorus_weight_eq_stageExponent hQ W p s he b f q.val)) w
    exact h
  dsimp only [Ψ, LinearEquiv.trans_apply]
  rw [triangular_prodMap_intertwine ΦA ΦT _ hU hW pair]
  exact incoming_pred_triangular_paper_eq hQ W p s b f he Panti Ptorus Pcyl hAnti hTorus _

end GenericPredicate

/-! ### Part B: `IsolatedStrip` / `StageCounts` literal specializations -/

section IsolatedBlocks

variable (p : HilbertParameters) (s : Finset E) (b : HilbertParameters)

/-- Ambient outgoing `IsolatedStrip` finiteness derived from full-dart outgoing end finiteness. -/
theorem outgoing_ambient_isolated_finite
    (hEnd : ∀ x y : EndC p (endIndex edge s 0), Finite (IsolatedStrip x y))
    (z w : OutChord p s b) :
    Finite (IsolatedStrip z w) := by
  let e := outgoingFullChordEquiv hQ W p s b
  obtain ⟨x, rfl⟩ := e.surjective z
  obtain ⟨y, rfl⟩ := e.surjective w
  exact (outgoingFull_isolated_finite_iff hQ W p s b).mp (hEnd x y)

/-- Ambient incoming diagonal `IsolatedStrip` finiteness derived from full-dart end finiteness. -/
theorem incoming_ambient_diag_isolated_finite (he : edge ∉ s) (i : Fin 2)
    (hEnd : ∀ x y : EndC p (endIndex edge s i.succ), Finite (IsolatedStrip x y))
    (x y : EndC p (endIndex edge s i.succ)) :
    Finite (IsolatedStrip (incomingFullChord hQ W p s he b i x)
      (incomingFullChord hQ W p s he b i y)) :=
  (incomingFull_isolated_finite_iff hQ W p s he b i).mp (hEnd x y)

/-- Homeomorphism preservation of openness of singletons (`IsolatedStrip`). -/
private theorem isOpen_singleton_iff_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    IsOpen ({x} : Set X) ↔ IsOpen ({e x} : Set Y) := by
  constructor
  · intro hx; simpa only [Set.image_singleton] using e.isOpen_image.mpr hx
  · intro hy
    have hpre : e ⁻¹' {e x} = {x} := Set.ext fun z ↦ by simp [e.injective.eq_iff]
    rw [← hpre]
    exact e.continuous.isOpen_preimage _ hy

/-- **Outgoing `IsolatedStrip` differential identification (both paper-restricted literal equality
and independent `nativeTraceEndModuliEvaluation` diagonal-unit isomorphism):**
derives ambient chord and ambient isolated-strip finiteness automatically from the isolated end! -/
theorem outgoing_isolated_block_identification {K : Type} [Field K] (f : E → Kˣ)
    (hFinEnd : ∀ x y : EndC p (endIndex edge s 0), Finite (IsolatedStrip x y)) :
    let _ : Fintype (EndC p (endIndex edge s 0)) :=
      @Fintype.ofFinite _ (member_endChords_finite hQ p (endIndex edge s 0))
    let _ : Fintype (OutChord p s b) :=
      Fintype.ofEquiv _ (outgoingFullChordEquiv hQ W p s b)
    let _ : ∀ x y : EndC p (endIndex edge s 0), Fintype (IsolatedStrip x y) :=
      fun x y ↦ @Fintype.ofFinite _ (hFinEnd x y)
    let _ : ∀ x y : OutChord p s b, Fintype (IsolatedStrip x y) :=
      fun x y ↦ @Fintype.ofFinite _ (outgoing_ambient_isolated_finite hQ W p s b hFinEnd x y)
    let _ := Classical.decEq (EndC p (endIndex edge s 0))
    let _ := Classical.decEq (OutChord p s b)
    let dOut := weightedDifferential (fun x y : OutChord p s b ↦ IsolatedStrip x y)
      (fun q ↦ (retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRef)
        (upper := upper) (hUpper := hUpper) (hR := hR) (a := a)
        s (WB).outgoingProfile f q.val.polygonClass : K))
    let dEndPaper := weightedDifferential
      (fun x y : EndC p (endIndex edge s 0) ↦ IsolatedStrip x y)
      (fun q ↦ (stripWeight f (-outgoingPaperModuliEvaluation hQ W p s q.val) : K))
    let dEndNat := weightedDifferential
      (fun x y : EndC p (endIndex edge s 0) ↦ IsolatedStrip x y)
      (fun q ↦ (stripWeight f (-nativeTraceEndModuliEvaluation G φ hR hSmall edge
        (Q.data p (endIndex edge s 0)) (endIndex edge s 0) q.val) : K))
    (∀ v, chordRelabelEquiv (outgoingFullChordEquiv hQ W p s b) (dEndPaper v) =
        dOut (chordRelabelEquiv (outgoingFullChordEquiv hQ W p s b) v)) ∧
      (∀ v, gaugedChordEquiv (outgoingFullChordEquiv hQ W p s b)
          (fun x ↦ stripWeight f (outgoingNativeTraceEndGauge hQ W p s x)) (dEndNat v) =
        dOut (gaugedChordEquiv (outgoingFullChordEquiv hQ W p s b)
          (fun x ↦ stripWeight f (outgoingNativeTraceEndGauge hQ W p s x)) v)) := by
  classical
  have _ : Finite (EndC p (endIndex edge s 0)) := member_endChords_finite hQ p (endIndex edge s 0)
  have _ : ∀ x y : EndC p (endIndex edge s 0), Finite (IsolatedStrip x y) := hFinEnd
  have _ : ∀ x y : OutChord p s b, Finite (IsolatedStrip x y) :=
    outgoing_ambient_isolated_finite hQ W p s b hFinEnd
  let : Fintype (EndC p (endIndex edge s 0)) := Fintype.ofFinite _
  let : Fintype (OutChord p s b) := Fintype.ofEquiv _ (outgoingFullChordEquiv hQ W p s b)
  let : ∀ x y : EndC p (endIndex edge s 0), Fintype (IsolatedStrip x y) :=
    fun _ _ ↦ Fintype.ofFinite _
  let : ∀ x y : OutChord p s b, Fintype (IsolatedStrip x y) :=
    fun _ _ ↦ Fintype.ofFinite _
  constructor
  · intro v
    exact weightedDifferential_congr_eq (outgoingFullChordEquiv hQ W p s b)
      (fun x y ↦ IsolatedStrip x y)
      (fun q ↦ (stripWeight f (-outgoingPaperModuliEvaluation hQ W p s q.val) : K))
      (fun x y ↦ IsolatedStrip x y)
      (fun q ↦ (retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRef)
        (upper := upper) (hUpper := hUpper) (hR := hR) (a := a)
        s (WB).outgoingProfile f q.val.polygonClass : K))
      (fun x y ↦ (outgoingFullIsolatedHomeomorph hQ W p s b).toEquiv)
      (fun x y q ↦ by
        change (stripWeight f (-(retainedMovingEvaluation (G := G) (φ := φ) (edge := edge)
          (hRef := hRef) (upper := upper) (hUpper := hUpper) (hR := hR) (a := a)
          s (WB).outgoingProfile
          ((outgoingFullIsolatedHomeomorph hQ W p s b q).val).polygonClass)) : K) = _
        rw [outgoingFullIsolatedHomeomorph_val, outgoingFullModuli_paperEvaluation hQ W p s b q.val]) v
  · intro v
    exact weightedDifferential_congr_unit (outgoingFullChordEquiv hQ W p s b)
      (fun x ↦ stripWeight f (outgoingNativeTraceEndGauge hQ W p s x))
      (fun x y ↦ IsolatedStrip x y)
      (fun q ↦ (stripWeight f (-nativeTraceEndModuliEvaluation G φ hR hSmall edge
        (Q.data p (endIndex edge s 0)) (endIndex edge s 0) q.val) : K))
      (fun x y ↦ IsolatedStrip x y)
      (fun q ↦ (retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRef)
        (upper := upper) (hUpper := hUpper) (hR := hR) (a := a)
        s (WB).outgoingProfile f q.val.polygonClass : K))
      (fun x y ↦ (outgoingFullIsolatedHomeomorph hQ W p s b).toEquiv)
      (fun x y q ↦ by
        change (retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRef)
          (upper := upper) (hUpper := hUpper) (hR := hR) (a := a)
          s (WB).outgoingProfile f
          ((outgoingFullIsolatedHomeomorph hQ W p s b q).val).polygonClass : K) = _
        rw [outgoingFullIsolatedHomeomorph_val]
        exact_mod_cast outgoingFullModuli_weight_eq_nativeTraceEnd hQ W p s b f q.val) v

/-- Build the literal `StageCounts G s'` for either false end `(s', false)` of `Q.data p`, weighted
by the exact original pairwise graph exponent `stageExponent G φ s'`. -/
def falseEndStageCounts (s' : Finset E)
    (hFin : ∀ x y : HamiltonianChord (Q.data p (s', false)) G.vertexConstraint (edgeStage s'),
      Finite (IsolatedStrip x y)) : StageCounts G s' where
  datum := Q.data p (s', false)
  chords := @Fintype.ofFinite _ (member_endChords_finite hQ p (s', false))
  rigid x y := @Fintype.ofFinite _ (hFin x y)
  exponent q := stageExponent G φ s' q.val.polygonClass

/-- **Incoming `IsolatedStrip` diagonal-block & `StageCounts.differential` triangular
identification (`EdgeComparison.sphereUpper` convention):**
derives ambient incoming chord finiteness, ambient diagonal isolated-strip finiteness, and
forbidden `anti → torus` zero block (`IsEmpty`) from the two isolated ends `Q.data p (insert edge s, false)`
and `Q.data p (s, false)` (requiring finiteness of only the cross block `torus → anti` for the
total differential sum). Proves **all three** forms at once:
1. Literal paper-restriction equality with `TwoBlockAcyclicity.triangular d_anti_paper cross d_torus_paper`.
2. Explicit diagonal-unit basis isomorphism with `nativeTraceEndModuliEvaluation` diagonal blocks.
3. Explicit diagonal-unit basis isomorphism with literal original `StageCounts.differential`
   (`falseEndStageCounts` for `insert edge s` and `s`, weighted by `stageExponent G φ`). -/
theorem incoming_isolated_triangular_stageCounts (he : edge ∉ s) (f : E → JainFirst.Pairwise.Kˣ)
    (hFinAnti : ∀ x y : StageC p (insert edge s), Finite (IsolatedStrip x y))
    (hFinTorus : ∀ x y : StageC p s, Finite (IsolatedStrip x y))
    (hFinCross : ∀ (x : StageC p s) (y : StageC p (insert edge s)),
      Finite (IsolatedStrip (incomingFullChord hQ W p s he b 0 x)
        (incomingFullChord hQ W p s he b 1 y))) :
    let e := incomingChordSumEquiv hQ W p s he b
    let cAnti := falseEndStageCounts hQ p (insert edge s) hFinAnti
    let cTorus := falseEndStageCounts hQ p s hFinTorus
    have hFinIn : ∀ x y : InChord p s b, Finite (IsolatedStrip x y) := fun z w ↦ by
      obtain ⟨sx, rfl⟩ := e.surjective z
      obtain ⟨sy, rfl⟩ := e.surjective w
      cases sx with
      | inl x =>
        cases sy with
        | inl y => exact incoming_ambient_diag_isolated_finite hQ W p s b he 1 hFinAnti x y
        | inr y =>
          have : IsEmpty (IsolatedStrip (e (Sum.inl x)) (e (Sum.inr y))) :=
            incoming_anti_to_torus_isolated_isEmpty hQ W p s he b x y
          exact Finite.of_subsingleton
      | inr x =>
        cases sy with
        | inl y => exact hFinCross x y
        | inr y => exact incoming_ambient_diag_isolated_finite hQ W p s b he 0 hFinTorus x y
    let _ : Fintype (StageC p (insert edge s)) := cAnti.chords
    let _ : Fintype (StageC p s) := cTorus.chords
    let _ : Fintype (InChord p s b) := Fintype.ofEquiv _ e
    let _ : ∀ x y : StageC p (insert edge s), Fintype (IsolatedStrip x y) := cAnti.rigid
    let _ : ∀ x y : StageC p s, Fintype (IsolatedStrip x y) := cTorus.rigid
    let _ : ∀ x y : InChord p s b, Fintype (IsolatedStrip x y) :=
      fun x y ↦ @Fintype.ofFinite _ (hFinIn x y)
    let _ := Classical.decEq (StageC p (insert edge s))
    let _ := Classical.decEq (StageC p s)
    let _ := Classical.decEq (InChord p s b)
    let dIn := weightedDifferential (fun x y : InChord p s b ↦ IsolatedStrip x y)
      (fun q ↦ (retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRef)
        (upper := upper) (hUpper := hUpper) (hR := hR) (a := a)
        s (WB).incomingProfile f q.val.polygonClass : JainFirst.Pairwise.K))
    let cross := crossBlockMap e (fun x y : InChord p s b ↦ IsolatedStrip x y)
      (fun q ↦ (retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRef)
        (upper := upper) (hUpper := hUpper) (hR := hR) (a := a)
        s (WB).incomingProfile f q.val.polygonClass : JainFirst.Pairwise.K))
    let dAntiPaper := weightedDifferential (fun x y : StageC p (insert edge s) ↦ IsolatedStrip x y)
      (fun q ↦ (stripWeight f (-incomingPaperModuliEvaluation hQ W p s he 1 q.val) :
        JainFirst.Pairwise.K))
    let dTorusPaper := weightedDifferential (fun x y : StageC p s ↦ IsolatedStrip x y)
      (fun q ↦ (stripWeight f (-incomingPaperModuliEvaluation hQ W p s he 0 q.val) :
        JainFirst.Pairwise.K))
    let dAntiNat := weightedDifferential (fun x y : StageC p (insert edge s) ↦ IsolatedStrip x y)
      (fun q ↦ (stripWeight f (-nativeTraceEndModuliEvaluation G φ hR hSmall edge
        (Q.data p (insert edge s, false)) (insert edge s, false) q.val) : JainFirst.Pairwise.K))
    let dTorusNat := weightedDifferential (fun x y : StageC p s ↦ IsolatedStrip x y)
      (fun q ↦ (stripWeight f (-nativeTraceEndModuliEvaluation G φ hR hSmall edge
        (Q.data p (s, false)) (s, false) q.val) : JainFirst.Pairwise.K))
    let ΦANat := unitScaleEquiv (fun x : StageC p (insert edge s) ↦
      stripWeight f (incomingNativeTraceEndGauge hQ W p s he 1 x))
    let ΦTNat := unitScaleEquiv (fun x : StageC p s ↦
      stripWeight f (incomingNativeTraceEndGauge hQ W p s he 0 x))
    let ΨNat := (ΦANat.prodCongr ΦTNat).trans (sumProdEquiv e)
    let crossNat := ΦANat.symm.toLinearMap.comp (cross.comp ΦTNat.toLinearMap)
    let ΦA := unitScaleEquiv (fun x ↦ stripWeight f (incomingAntiGraphGauge hQ W p s he x))
    let ΦT := unitScaleEquiv (fun x ↦ stripWeight f (incomingTorusGraphGauge hQ W p s he x))
    let Ψ := (ΦA.prodCongr ΦT).trans (sumProdEquiv e)
    let cross' := ΦA.symm.toLinearMap.comp (cross.comp ΦT.toLinearMap)
    (∀ pair, sumProdEquiv e (triangular dAntiPaper cross dTorusPaper pair) =
        dIn (sumProdEquiv e pair)) ∧
      (∀ pair, ΨNat (triangular dAntiNat crossNat dTorusNat pair) = dIn (ΨNat pair)) ∧
      (∀ pair, Ψ (triangular (cAnti.differential f) cross' (cTorus.differential f) pair) =
        dIn (Ψ pair)) ∧
      (∀ (x : StageC p (insert edge s)) (y : StageC p s),
        weightedMatrix (fun u v : InChord p s b ↦ IsolatedStrip u v)
          (fun q ↦ (retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRef)
            (upper := upper) (hUpper := hUpper) (hR := hR) (a := a)
            s (WB).incomingProfile f q.val.polygonClass : JainFirst.Pairwise.K))
          (e (Sum.inr y)) (e (Sum.inl x)) = 0) := by
  classical
  intro e cAnti cTorus hFinIn
  let : Fintype (StageC p (insert edge s)) := cAnti.chords
  let : Fintype (StageC p s) := cTorus.chords
  let : Fintype (InChord p s b) := Fintype.ofEquiv _ e
  let : ∀ x y : StageC p (insert edge s), Fintype (IsolatedStrip x y) := cAnti.rigid
  let : ∀ x y : StageC p s, Fintype (IsolatedStrip x y) := cTorus.rigid
  let : ∀ x y : InChord p s b, Fintype (IsolatedStrip x y) :=
    fun x y ↦ @Fintype.ofFinite _ (hFinIn x y)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro pair
    exact incoming_pred_triangular_paper_eq hQ W p s b f he
      (fun q ↦ IsOpen ({q} : Set _)) (fun q ↦ IsOpen ({q} : Set _)) (fun q ↦ IsOpen ({q} : Set _))
      (fun q ↦ isOpen_singleton_iff_homeomorph (incomingFullModuliHomeomorph hQ W p s he b 1) q)
      (fun q ↦ isOpen_singleton_iff_homeomorph (incomingFullModuliHomeomorph hQ W p s he b 0) q)
      pair
  · intro pair
    exact incoming_pred_triangular_nativeTraceEnd_iso hQ W p s b f he
      (fun q ↦ IsOpen ({q} : Set _)) (fun q ↦ IsOpen ({q} : Set _)) (fun q ↦ IsOpen ({q} : Set _))
      (fun q ↦ isOpen_singleton_iff_homeomorph (incomingFullModuliHomeomorph hQ W p s he b 1) q)
      (fun q ↦ isOpen_singleton_iff_homeomorph (incomingFullModuliHomeomorph hQ W p s he b 0) q)
      pair
  · intro pair
    rw [stageCounts_differential_eq cAnti f, stageCounts_differential_eq cTorus f]
    exact incoming_pred_triangular_stageExponent_iso hQ W p s b f he
      (fun q ↦ IsOpen ({q} : Set _)) (fun q ↦ IsOpen ({q} : Set _)) (fun q ↦ IsOpen ({q} : Set _))
      (fun q ↦ isOpen_singleton_iff_homeomorph (incomingFullModuliHomeomorph hQ W p s he b 1) q)
      (fun q ↦ isOpen_singleton_iff_homeomorph (incomingFullModuliHomeomorph hQ W p s he b 0) q)
      pair
  · intro x y
    exact Finset.sum_eq_zero fun q _ ↦
      (incoming_anti_to_torus_isolated_isEmpty hQ W p s he b x y).elim q

/-- Diagonal-only `IsolatedStrip` identification for both incoming ends `(s, false)` and
`(insert edge s, false)` — requires NO cross-block finiteness hypothesis! -/
theorem incoming_isolated_diag_blocks {K : Type} [Field K] (he : edge ∉ s) (i : Fin 2)
    (f : E → Kˣ)
    (hFinEnd : ∀ x y : EndC p (endIndex edge s i.succ), Finite (IsolatedStrip x y)) :
    let _ : Fintype (EndC p (endIndex edge s i.succ)) :=
      @Fintype.ofFinite _ (member_endChords_finite hQ p (endIndex edge s i.succ))
    let _ : ∀ x y : EndC p (endIndex edge s i.succ), Fintype (IsolatedStrip x y) :=
      fun x y ↦ @Fintype.ofFinite _ (hFinEnd x y)
    let _ : ∀ x y : EndC p (endIndex edge s i.succ),
        Fintype (IsolatedStrip (incomingFullChord hQ W p s he b i x)
          (incomingFullChord hQ W p s he b i y)) :=
      fun x y ↦ @Fintype.ofFinite _
        (incoming_ambient_diag_isolated_finite hQ W p s b he i hFinEnd x y)
    let _ := Classical.decEq (EndC p (endIndex edge s i.succ))
    let dDiag := weightedDifferential
      (fun x y : EndC p (endIndex edge s i.succ) ↦
        IsolatedStrip (incomingFullChord hQ W p s he b i x)
          (incomingFullChord hQ W p s he b i y))
      (fun q ↦ (retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRef)
        (upper := upper) (hUpper := hUpper) (hR := hR) (a := a)
        s (WB).incomingProfile f q.val.polygonClass : K))
    let dEndPaper := weightedDifferential
      (fun x y : EndC p (endIndex edge s i.succ) ↦ IsolatedStrip x y)
      (fun q ↦ (stripWeight f (-incomingPaperModuliEvaluation hQ W p s he i q.val) : K))
    let dEndNat := weightedDifferential
      (fun x y : EndC p (endIndex edge s i.succ) ↦ IsolatedStrip x y)
      (fun q ↦ (stripWeight f (-nativeTraceEndModuliEvaluation G φ hR hSmall edge
        (Q.data p (endIndex edge s i.succ)) (endIndex edge s i.succ) q.val) : K))
    dEndPaper = dDiag ∧
      (∀ v, unitScaleEquiv (fun x ↦ stripWeight f (incomingNativeTraceEndGauge hQ W p s he i x))
          (dEndNat v) =
        dDiag (unitScaleEquiv (fun x ↦ stripWeight f (incomingNativeTraceEndGauge hQ W p s he i x))
          v)) := by
  classical
  let : Fintype (EndC p (endIndex edge s i.succ)) :=
    @Fintype.ofFinite _ (member_endChords_finite hQ p (endIndex edge s i.succ))
  let : ∀ x y : EndC p (endIndex edge s i.succ), Fintype (IsolatedStrip x y) :=
    fun x y ↦ @Fintype.ofFinite _ (hFinEnd x y)
  let : ∀ x y : EndC p (endIndex edge s i.succ),
      Fintype (IsolatedStrip (incomingFullChord hQ W p s he b i x)
        (incomingFullChord hQ W p s he b i y)) :=
    fun x y ↦ @Fintype.ofFinite _
      (incoming_ambient_diag_isolated_finite hQ W p s b he i hFinEnd x y)
  constructor
  · apply LinearMap.ext; intro v
    exact weightedDifferential_congr_eq (Equiv.refl _)
      (fun x y ↦ IsolatedStrip x y)
      (fun q ↦ (stripWeight f (-incomingPaperModuliEvaluation hQ W p s he i q.val) : K))
      (fun x y ↦ IsolatedStrip (incomingFullChord hQ W p s he b i x)
        (incomingFullChord hQ W p s he b i y))
      (fun q ↦ (retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRef)
        (upper := upper) (hUpper := hUpper) (hR := hR) (a := a)
        s (WB).incomingProfile f q.val.polygonClass : K))
      (fun x y ↦ (incomingFullIsolatedHomeomorph hQ W p s he b i).toEquiv)
      (fun x y q ↦ by
        change (stripWeight f (-(retainedMovingEvaluation (G := G) (φ := φ) (edge := edge)
          (hRef := hRef) (upper := upper) (hUpper := hUpper) (hR := hR) (a := a)
          s (WB).incomingProfile
          ((incomingFullIsolatedHomeomorph hQ W p s he b i q).val).polygonClass)) : K) = _
        rw [incomingFullIsolatedHomeomorph_val, incomingFullModuli_paperEvaluation hQ W p s he b i q.val]) v
  · intro v
    exact weightedDifferential_congr_unit (Equiv.refl _)
      (fun x ↦ stripWeight f (incomingNativeTraceEndGauge hQ W p s he i x))
      (fun x y ↦ IsolatedStrip x y)
      (fun q ↦ (stripWeight f (-nativeTraceEndModuliEvaluation G φ hR hSmall edge
        (Q.data p (endIndex edge s i.succ)) (endIndex edge s i.succ) q.val) : K))
      (fun x y ↦ IsolatedStrip (incomingFullChord hQ W p s he b i x)
        (incomingFullChord hQ W p s he b i y))
      (fun q ↦ (retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRef)
        (upper := upper) (hUpper := hUpper) (hR := hR) (a := a)
        s (WB).incomingProfile f q.val.polygonClass : K))
      (fun x y ↦ (incomingFullIsolatedHomeomorph hQ W p s he b i).toEquiv)
      (fun x y q ↦ by
        change (retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRef)
          (upper := upper) (hUpper := hUpper) (hR := hR) (a := a)
          s (WB).incomingProfile f
          ((incomingFullIsolatedHomeomorph hQ W p s he b i q).val).polygonClass : K) = _
        rw [incomingFullIsolatedHomeomorph_val]
        exact_mod_cast incomingFullModuli_weight_eq_nativeTraceEnd hQ W p s he b i f q.val) v

end IsolatedBlocks

/-! ### Part B2: `indexOneQuotient` differential identifications (discharging `hP` unconditionally) -/

section IndexOneBlocks

local instance endBlocksIdxOneTraceChartInst :
    ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance endBlocksIdxOneTraceManifoldInst :
    IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- **Outgoing `indexOneQuotient` block identification (both paper-restricted literal equality and
independent `nativeTraceEndModuliEvaluation` diagonal-unit isomorphism):**
discharges the predicate match `hP` unconditionally via `outgoingFullModuli_indexOneQuotient_iff`
against the intrinsic, frame/parameter/selection-independent `outgoingEndIndexOneQuotient`, and
derives isolated-end finiteness from ambient `indexOneQuotient` finiteness (which holds
unconditionally for ALL pairs including `x = y` at the selected regular members!). -/
theorem outgoing_indexOne_block_identification {K : Type} [Field K]
    (p : HilbertParameters) (s : Finset E) (b : HilbertParameters) (f : E → Kˣ)
    {r η : ℝ}
    (sel : MixedStageCobordismRelativeUniformFamilySelection (RemainingDart edge)
      (lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) (retainedData hQ W p s b) r η)
    (hFin : ∀ x y : OutChord p s b,
      (indexOneQuotient (RemainingDart edge)
        (lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
        (upperEmbedding edge hR s)
        (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
        (upperEmbedding_range edge hR s) sel x y).Finite) :
    let Pcyl : ∀ {x y : OutChord p s b}, StripModuli x y → Prop :=
      fun {x y} q ↦ q ∈ indexOneQuotient (RemainingDart edge)
        (lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
        (upperEmbedding edge hR s)
        (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
        (upperEmbedding_range edge hR s) sel x y
    let Pend : ∀ {x y : EndC p (endIndex edge s 0)}, StripModuli x y → Prop :=
      fun {x y} q ↦ q ∈ outgoingEndIndexOneQuotient hQ W p s x y
    let _ : Fintype (EndC p (endIndex edge s 0)) :=
      @Fintype.ofFinite _ (member_endChords_finite hQ p (endIndex edge s 0))
    let _ : Fintype (OutChord p s b) :=
      Fintype.ofEquiv _ (outgoingFullChordEquiv hQ W p s b)
    let _ : ∀ x y : OutChord p s b, Fintype {q : StripModuli x y // Pcyl q} :=
      fun x y ↦ @Fintype.ofFinite _ (hFin x y).to_subtype
    let _ : ∀ x y : EndC p (endIndex edge s 0), Fintype {q : StripModuli x y // Pend q} :=
      fun _ _ ↦ @Fintype.ofFinite _
        (outgoingEndIndexOneQuotient_finite_of_ambient hQ W p s b sel (hFin _ _)).to_subtype
    let _ := Classical.decEq (EndC p (endIndex edge s 0))
    let _ := Classical.decEq (OutChord p s b)
    let dOut := weightedDifferential (fun x y : OutChord p s b ↦ {q : StripModuli x y // Pcyl q})
      (fun q ↦ (retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRef)
        (upper := upper) (hUpper := hUpper) (hR := hR) (a := a)
        s (WB).outgoingProfile f q.val.polygonClass : K))
    let dEndPaper := weightedDifferential
      (fun x y : EndC p (endIndex edge s 0) ↦ {q : StripModuli x y // Pend q})
      (fun q ↦ (stripWeight f (-outgoingPaperModuliEvaluation hQ W p s q.val) : K))
    let dEndNat := weightedDifferential
      (fun x y : EndC p (endIndex edge s 0) ↦ {q : StripModuli x y // Pend q})
      (fun q ↦ (stripWeight f (-nativeTraceEndModuliEvaluation G φ hR hSmall edge
        (Q.data p (endIndex edge s 0)) (endIndex edge s 0) q.val) : K))
    (∀ v, chordRelabelEquiv (outgoingFullChordEquiv hQ W p s b) (dEndPaper v) =
        dOut (chordRelabelEquiv (outgoingFullChordEquiv hQ W p s b) v)) ∧
      (∀ v, gaugedChordEquiv (outgoingFullChordEquiv hQ W p s b)
          (fun x ↦ stripWeight f (outgoingNativeTraceEndGauge hQ W p s x)) (dEndNat v) =
        dOut (gaugedChordEquiv (outgoingFullChordEquiv hQ W p s b)
          (fun x ↦ stripWeight f (outgoingNativeTraceEndGauge hQ W p s x)) v)) := by
  classical
  intro Pcyl Pend
  let : Fintype (EndC p (endIndex edge s 0)) :=
    @Fintype.ofFinite _ (member_endChords_finite hQ p (endIndex edge s 0))
  let : Fintype (OutChord p s b) :=
    Fintype.ofEquiv _ (outgoingFullChordEquiv hQ W p s b)
  let : ∀ x y : OutChord p s b, Fintype {q : StripModuli x y // Pcyl q} :=
    fun x y ↦ @Fintype.ofFinite _ (hFin x y).to_subtype
  let : ∀ x y : EndC p (endIndex edge s 0), Fintype {q : StripModuli x y // Pend q} :=
    fun _ _ ↦ @Fintype.ofFinite _
      (outgoingEndIndexOneQuotient_finite_of_ambient hQ W p s b sel (hFin _ _)).to_subtype
  exact ⟨fun v ↦ outgoing_pred_paper_eq hQ W p s b f Pend Pcyl
      (fun q ↦ outgoingFullModuli_indexOneQuotient_iff hQ W p s b sel q) v,
    fun v ↦ outgoing_pred_nativeTraceEnd_iso hQ W p s b f Pend Pcyl
      (fun q ↦ outgoingFullModuli_indexOneQuotient_iff hQ W p s b sel q) v⟩

/-- **Incoming `indexOneQuotient` upper-triangular block identification (`EdgeComparison.sphereUpper`
convention, all 3 evaluation forms + zero forbidden block):**
discharges `hAnti` and `hTorus` unconditionally via `incomingFullModuli_indexOneQuotient_iff`
against the intrinsic, frame/parameter/selection-independent `incomingEndIndexOneQuotient`, derives
both isolated-end `Fintype` instances from ambient `indexOneQuotient` finiteness (which holds
unconditionally for ALL pairs including `x = y` at the selected regular members!), and proves:
1. Literal paper-restriction equality with `triangular dAntiPaper cross dTorusPaper`.
2. Diagonal-unit isomorphism with `nativeTraceEndModuliEvaluation` diagonal blocks.
3. Diagonal-unit isomorphism with literal pairwise graph `stageExponent G φ` diagonal blocks.
4. Exact vanishing of the forbidden `antidiagonal → torus` matrix entry `(inr y, inl x)`. -/
theorem incoming_indexOne_triangular_identification {K : Type} [Field K]
    (p : HilbertParameters) (s : Finset E) (he : edge ∉ s) (b : HilbertParameters) (f : E → Kˣ)
    {r η : ℝ}
    (sel : MixedStageCobordismRelativeUniformFamilySelection (RemainingDart edge)
      (lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) (retainedData hQ W p s b) r η)
    (hFin : ∀ x y : InChord p s b,
      (indexOneQuotient (RemainingDart edge)
        (lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
        (upperEmbedding edge hR s)
        (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
        (upperEmbedding_range edge hR s) sel x y).Finite) :
    let e := incomingChordSumEquiv hQ W p s he b
    let Pcyl : ∀ {x y : InChord p s b}, StripModuli x y → Prop :=
      fun {x y} q ↦ q ∈ indexOneQuotient (RemainingDart edge)
        (lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
        (upperEmbedding edge hR s)
        (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
        (upperEmbedding_range edge hR s) sel x y
    let Panti : ∀ {x y : StageC p (insert edge s)}, StripModuli x y → Prop :=
      fun {x y} q ↦ q ∈ incomingEndIndexOneQuotient hQ W p s he 1 x y
    let Ptorus : ∀ {x y : StageC p s}, StripModuli x y → Prop :=
      fun {x y} q ↦ q ∈ incomingEndIndexOneQuotient hQ W p s he 0 x y
    let _ : Fintype (StageC p (insert edge s)) :=
      @Fintype.ofFinite _ (member_endChords_finite hQ p (insert edge s, false))
    let _ : Fintype (StageC p s) :=
      @Fintype.ofFinite _ (member_endChords_finite hQ p (s, false))
    let _ : Fintype (InChord p s b) := Fintype.ofEquiv _ e
    let _ : ∀ x y : InChord p s b, Fintype {q : StripModuli x y // Pcyl q} :=
      fun x y ↦ @Fintype.ofFinite _ (hFin x y).to_subtype
    let _ : ∀ x y : StageC p (insert edge s), Fintype {q : StripModuli x y // Panti q} :=
      fun _ _ ↦ @Fintype.ofFinite _
        (incomingEndIndexOneQuotient_finite_of_ambient hQ W p s he b 1 sel (hFin _ _)).to_subtype
    let _ : ∀ x y : StageC p s, Fintype {q : StripModuli x y // Ptorus q} :=
      fun _ _ ↦ @Fintype.ofFinite _
        (incomingEndIndexOneQuotient_finite_of_ambient hQ W p s he b 0 sel (hFin _ _)).to_subtype
    let _ := Classical.decEq (StageC p (insert edge s))
    let _ := Classical.decEq (StageC p s)
    let _ := Classical.decEq (InChord p s b)
    let wCyl := fun {x y : InChord p s b} (q : {q : StripModuli x y // Pcyl q}) ↦
      (retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRef)
        (upper := upper) (hUpper := hUpper) (hR := hR) (a := a)
        s (WB).incomingProfile f q.val.polygonClass : K)
    let dIn := weightedDifferential (fun x y : InChord p s b ↦ {q : StripModuli x y // Pcyl q}) wCyl
    let cross := crossBlockMap e (fun x y : InChord p s b ↦ {q : StripModuli x y // Pcyl q}) wCyl
    let dAntiPaper := weightedDifferential (fun x y ↦ {q : StripModuli x y // Panti q})
      (fun q ↦ (stripWeight f (-incomingPaperModuliEvaluation hQ W p s he 1 q.val) : K))
    let dTorusPaper := weightedDifferential (fun x y ↦ {q : StripModuli x y // Ptorus q})
      (fun q ↦ (stripWeight f (-incomingPaperModuliEvaluation hQ W p s he 0 q.val) : K))
    let dAntiNat := weightedDifferential (fun x y ↦ {q : StripModuli x y // Panti q})
      (fun q ↦ (stripWeight f (-nativeTraceEndModuliEvaluation G φ hR hSmall edge
        (Q.data p (insert edge s, false)) (insert edge s, false) q.val) : K))
    let dTorusNat := weightedDifferential (fun x y ↦ {q : StripModuli x y // Ptorus q})
      (fun q ↦ (stripWeight f (-nativeTraceEndModuliEvaluation G φ hR hSmall edge
        (Q.data p (s, false)) (s, false) q.val) : K))
    let ΦANat := unitScaleEquiv (fun x : StageC p (insert edge s) ↦
      stripWeight f (incomingNativeTraceEndGauge hQ W p s he 1 x))
    let ΦTNat := unitScaleEquiv (fun x : StageC p s ↦
      stripWeight f (incomingNativeTraceEndGauge hQ W p s he 0 x))
    let ΨNat := (ΦANat.prodCongr ΦTNat).trans (sumProdEquiv e)
    let crossNat := ΦANat.symm.toLinearMap.comp (cross.comp ΦTNat.toLinearMap)
    let dAntiGraph := weightedDifferential (fun x y ↦ {q : StripModuli x y // Panti q})
      (fun q ↦ (stripWeight f (stageExponent G φ (insert edge s) q.val.polygonClass) : K))
    let dTorusGraph := weightedDifferential (fun x y ↦ {q : StripModuli x y // Ptorus q})
      (fun q ↦ (stripWeight f (stageExponent G φ s q.val.polygonClass) : K))
    let ΦAGraph := unitScaleEquiv (fun x : StageC p (insert edge s) ↦
      stripWeight f (incomingAntiGraphGauge hQ W p s he x))
    let ΦTGraph := unitScaleEquiv (fun x : StageC p s ↦
      stripWeight f (incomingTorusGraphGauge hQ W p s he x))
    let ΨGraph := (ΦAGraph.prodCongr ΦTGraph).trans (sumProdEquiv e)
    let crossGraph := ΦAGraph.symm.toLinearMap.comp (cross.comp ΦTGraph.toLinearMap)
    (∀ pair, sumProdEquiv e (triangular dAntiPaper cross dTorusPaper pair) =
        dIn (sumProdEquiv e pair)) ∧
      (∀ pair, ΨNat (triangular dAntiNat crossNat dTorusNat pair) = dIn (ΨNat pair)) ∧
      (∀ pair, ΨGraph (triangular dAntiGraph crossGraph dTorusGraph pair) = dIn (ΨGraph pair)) ∧
      (∀ (x : StageC p (insert edge s)) (y : StageC p s),
        weightedMatrix (fun u v : InChord p s b ↦ {q : StripModuli u v // Pcyl q}) wCyl
          (e (Sum.inr y)) (e (Sum.inl x)) = 0) := by
  classical
  intro e Pcyl Panti Ptorus
  let : Fintype (StageC p (insert edge s)) :=
    @Fintype.ofFinite _ (member_endChords_finite hQ p (insert edge s, false))
  let : Fintype (StageC p s) :=
    @Fintype.ofFinite _ (member_endChords_finite hQ p (s, false))
  let : Fintype (InChord p s b) := Fintype.ofEquiv _ e
  let : ∀ x y : InChord p s b, Fintype {q : StripModuli x y // Pcyl q} :=
    fun x y ↦ @Fintype.ofFinite _ (hFin x y).to_subtype
  let : ∀ x y : StageC p (insert edge s), Fintype {q : StripModuli x y // Panti q} :=
    fun _ _ ↦ @Fintype.ofFinite _
      (incomingEndIndexOneQuotient_finite_of_ambient hQ W p s he b 1 sel (hFin _ _)).to_subtype
  let : ∀ x y : StageC p s, Fintype {q : StripModuli x y // Ptorus q} :=
    fun _ _ ↦ @Fintype.ofFinite _
      (incomingEndIndexOneQuotient_finite_of_ambient hQ W p s he b 0 sel (hFin _ _)).to_subtype
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro pair
    exact incoming_pred_triangular_paper_eq hQ W p s b f he Panti Ptorus Pcyl
      (fun q ↦ incomingFullModuli_indexOneQuotient_iff hQ W p s he b 1 sel q)
      (fun q ↦ incomingFullModuli_indexOneQuotient_iff hQ W p s he b 0 sel q) pair
  · intro pair
    exact incoming_pred_triangular_nativeTraceEnd_iso hQ W p s b f he Panti Ptorus Pcyl
      (fun q ↦ incomingFullModuli_indexOneQuotient_iff hQ W p s he b 1 sel q)
      (fun q ↦ incomingFullModuli_indexOneQuotient_iff hQ W p s he b 0 sel q) pair
  · intro pair
    exact incoming_pred_triangular_stageExponent_iso hQ W p s b f he Panti Ptorus Pcyl
      (fun q ↦ incomingFullModuli_indexOneQuotient_iff hQ W p s he b 1 sel q)
      (fun q ↦ incomingFullModuli_indexOneQuotient_iff hQ W p s he b 0 sel q) pair
  · intro x y
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    obtain ⟨u, -, -, -⟩ := q.property
    exact (incoming_anti_to_torus_isEmpty hQ W p s he b x y).elim u

end IndexOneBlocks

/-! ### Part C: Literal retained-member diagonal Fredholm index equality -/

section RetainedIndexSplit

local instance endBlocksMainTraceChartInst : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance endBlocksMainTraceManifoldInst :
    IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- **Literal retained-member diagonal Fredholm index equality:**
for EVERY diagonal strip `u` of `retainedData hQ W p s b` (outgoing at any `s`, or incoming at
any proper stage `edge ∉ s`), at EVERY weight `0 ≤ δ` satisfying `BufferedPlanarWeight W δ`,
`u` decomposes over its actual crossing `k : Fin 3` as the fibre insertion of a compact final-frame
strip `v` (flow image of a full-dart nonstationary end strip `w` of `Q.data p (endIndex edge s k)`),
and in EVERY certified product frame `F = id ⊕ K` with compact tubes `T, Tc`, the weighted section
`C` of `retainedData hQ W p s b` and compact companion section `Dc` are simultaneously Fredholm,
simultaneously surjective, and have the **exact same integer Fredholm index**
(`C.linearization.index = Dc.linearization.index`, in particular `= 1 ↔ = 1`). -/
theorem retainedData_diagonal_index_eq
    {δ : ℝ} (hδ : 0 ≤ δ) (hPlanar : BufferedPlanarWeight W δ)
    (p : HilbertParameters) (s : Finset E) (b : HilbertParameters)
    {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (hprof : profile = (WB).outgoingProfile ∨ (profile = (WB).incomingProfile ∧ edge ∉ s))
    {input output : HamiltonianChord (retainedData hQ W p s b) (L₀ profile) (L₁ s)}
    (u : Strip (retainedData hQ W p s b) input output)
    (hdiag : StripClass.diagonal.mem u) :
    ∃ (k : Fin 3) (y₀ : ℝ)
      (x y : HamiltonianChord (endsCompactData edge (Q.data p) s k)
        (range (movedLowerEmbedding G φ edge P₀))
        (range (compactEndEmbedding edge hR hSmall (endIndex edge s k))))
      (v : Strip (endsCompactData edge (Q.data p) s k) x y)
      (x₁ y₁ : EndChord G edge hR (Q.data p (endIndex edge s k)) (endIndex edge s k))
      (w : Strip (Q.data p (endIndex edge s k)) x₁ y₁),
      w.Nonstationary ∧
        u.map = NativeCylindricalDiagonal.Fibre.insertMap
          (cobordismFixedPlanarParam profile y₀) v.map ∧
        (∀ q, v.map q = coordinates edge
          (chordFlow (Q.data p (endIndex edge s k)) q.2.val 1 (w.map q))) ∧
        ∀ (F : CobordismFixedBoundaryAmbientFrame
              (cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge)) u.map)
          (K : CobordismFixedBoundaryAmbientFrame
              (cobordismFixedBoundary_compactProductInclusion (RemainingDart edge))
              (cobordismFixedBoundary_compactCentre (RemainingDart edge) u.map)),
          (∀ q w, F.frame q w = ((w.1.1, (K.frame q (w.1.2, w.2)).1),
              (K.frame q (w.1.2, w.2)).2)) →
          (∀ q w, F.matrix q w = ((w.1.1, (K.matrix q (w.1.2, w.2)).1),
              (K.matrix q (w.1.2, w.2)).2)) →
          ∀ (T : CobordismFixedBoundaryCompactTube
              (cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge))
              (lowerEmbedding G φ edge P₀ hprofile) (upperEmbedding edge hR s) u.map F.matrix)
          (Tc : CobordismFixedBoundaryCompactTube
              (cobordismFixedBoundary_compactProductInclusion (RemainingDart edge))
              (movedLowerEmbedding G φ edge P₀)
              (compactEndEmbedding edge hR hSmall (endIndex edge s k))
              (cobordismFixedBoundary_compactCentre (RemainingDart edge) u.map) K.matrix)
          (h₀ : ∀ r, u.map (r, chordStart) ∈ range (lowerEmbedding G φ edge P₀ hprofile))
          (h₁ : ∀ r, u.map (r, chordFinish) ∈ range (upperEmbedding edge hR s))
          (hc₀ : ∀ r, cobordismFixedBoundary_compactCentre (RemainingDart edge) u.map
              (r, chordStart) ∈ range (movedLowerEmbedding G φ edge P₀))
          (hc₁ : ∀ r, cobordismFixedBoundary_compactCentre (RemainingDart edge) u.map
              (r, chordFinish) ∈ range (compactEndEmbedding edge hR hSmall (endIndex edge s k)))
          (C : CobordismFixedBoundarySpatialSectionData (retainedData hQ W p s b) T δ
              (cobordismFixedBoundaryTracePlanes (lowerEmbedding G φ edge P₀ hprofile)
                (upperEmbedding edge hR s) u.map F.frame h₀ h₁))
          (Dc : CobordismFixedBoundarySpatialSectionData (endsCompactData edge (Q.data p) s k) Tc δ
              (cobordismFixedBoundaryTracePlanes (movedLowerEmbedding G φ edge P₀)
                (compactEndEmbedding edge hR hSmall (endIndex edge s k))
                (cobordismFixedBoundary_compactCentre (RemainingDart edge) u.map) K.frame hc₀ hc₁)),
          (C.linearization.IsFredholm ↔ Dc.linearization.IsFredholm) ∧
            (Surjective C.linearization ↔ Surjective Dc.linearization) ∧
            (C.linearization.IsFredholm → C.linearization.index = Dc.linearization.index) := by
  have hCorr := Correspondence.endsCorrespondence_of_hamiltonian G φ edge hRef upper hUpper hR W a
    Q.data (retainedEndFamily (hQ := hQ) (W := W)) Q.sameHamiltonian
  obtain ⟨k, y₀, m, hm, hneg, hmslope, Z, hZ, hcZ, hSplit, hUpper, x, y, v, huv, x₁, y₁, w,
    hwNonstat, _, hvw⟩ := hCorr p s b hprofile hprof u hdiag
  have hδm : δ < -Real.arctan m := by
    rcases hmslope with rfl | rfl | rfl
    · exact hPlanar.1
    · exact hPlanar.2.1
    · exact hPlanar.2.2.1
  have hQzero : ∀ t z, (endsCompactData edge (Q.data p) s k).hamiltonian (t, z) = 0 :=
    fun _ _ ↦ rfl
  refine ⟨k, y₀, x, y, v, x₁, y₁, w, hwNonstat, huv, hvw,
    fun F K hFK hMK T Tc h₀ h₁ hc₀ hc₁ C Dc ↦ ?_⟩
  exact sameFibre_section_index_eq (RemainingDart edge)
    (retainedData_hamiltonian_zero hQ W s p b) hQzero
    hprofile y₀ m hm hneg hZ hcZ hSplit
    (movedLowerEmbedding G φ edge P₀) (upperEmbedding edge hR s)
    (compactEndEmbedding edge hR hSmall (endIndex edge s k))
    (upperEmbedding_isLagrangian edge hR s)
    (by simpa only [compactEndEmbedding, SmoothEmbedding.coe_ofIsSmoothEmbedding] using
      compactEndParam_isLagrangian edge hR hSmall (endIndex edge s k))
    hUpper (lowerEmbedding_range G φ edge P₀ hprofile) (upperEmbedding_range edge hR s)
    u v huv F K hFK hMK T Tc hδ hδm h₀ h₁ hc₀ hc₁ C Dc

/-- **Pinned outgoing (`k = 0`, `y₀ = WB.outgoingCrossing`) weighted diagonal index equality with
explicit non-vacuity (`CertifiedProductFrameWeight`):** for every outgoing full-dart end strip `w`
of `Q.data p (insert edge s, true)` and its literal inserted cylindrical strip
`u = outgoingFullStripHomeomorph w`, BOTH:
1. every certified product-frame section pair `(C, Dc)` at weight `0 ≤ δ` below
   `BufferedPlanarWeight` shares `IsFredholm`, `Surjective`, and integer `index`, AND
2. such a Fredholm pair `(F, K, T, Tc, C, Dc)` **actually exists** at `δ`. -/
theorem retainedData_outgoing_diagonal_index_eq
    {δ : ℝ} (hδ : 0 ≤ δ) (hPlanar : BufferedPlanarWeight W δ)
    (p : HilbertParameters) (s : Finset E) (b : HilbertParameters)
    {x y : EndC p (endIndex edge s 0)}
    (w : Strip (Q.data p (endIndex edge s 0)) x y)
    (hProd : ProductFrameFredholmAt (RemainingDart edge) (retainedData hQ W p s b)
      (lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) (outgoingFullStripHomeomorph hQ W p s b w) δ) :
    let hprof := contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)
    let u := outgoingFullStripHomeomorph hQ W p s b w
    let v := endCompactStrip hQ p s 0 w
    u.map = NativeCylindricalDiagonal.Fibre.insertMap
        (cobordismFixedPlanarParam (WB).outgoingProfile (WB).outgoingCrossing) v.map ∧
      (∀ (F : CobordismFixedBoundaryAmbientFrame
            (cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge)) u.map)
        (K : CobordismFixedBoundaryAmbientFrame
            (cobordismFixedBoundary_compactProductInclusion (RemainingDart edge))
            (cobordismFixedBoundary_compactCentre (RemainingDart edge) u.map)),
        (∀ q z, F.frame q z = ((z.1.1, (K.frame q (z.1.2, z.2)).1),
            (K.frame q (z.1.2, z.2)).2)) →
        (∀ q z, F.matrix q z = ((z.1.1, (K.matrix q (z.1.2, z.2)).1),
            (K.matrix q (z.1.2, z.2)).2)) →
        ∀ (T : CobordismFixedBoundaryCompactTube
            (cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge))
            (lowerEmbedding G φ edge P₀ hprof) (upperEmbedding edge hR s) u.map F.matrix)
          (Tc : CobordismFixedBoundaryCompactTube
            (cobordismFixedBoundary_compactProductInclusion (RemainingDart edge))
            (movedLowerEmbedding G φ edge P₀)
            (compactEndEmbedding edge hR hSmall (endIndex edge s 0))
            (cobordismFixedBoundary_compactCentre (RemainingDart edge) u.map) K.matrix)
          (h₀ : ∀ r, u.map (r, chordStart) ∈ range (lowerEmbedding G φ edge P₀ hprof))
          (h₁ : ∀ r, u.map (r, chordFinish) ∈ range (upperEmbedding edge hR s))
          (hc₀ : ∀ r, cobordismFixedBoundary_compactCentre (RemainingDart edge) u.map
            (r, chordStart) ∈ range (movedLowerEmbedding G φ edge P₀))
          (hc₁ : ∀ r, cobordismFixedBoundary_compactCentre (RemainingDart edge) u.map
            (r, chordFinish) ∈ range (compactEndEmbedding edge hR hSmall (endIndex edge s 0)))
          (C : CobordismFixedBoundarySpatialSectionData (retainedData hQ W p s b) T δ
            (cobordismFixedBoundaryTracePlanes (lowerEmbedding G φ edge P₀ hprof)
              (upperEmbedding edge hR s) u.map F.frame h₀ h₁))
          (Dc : CobordismFixedBoundarySpatialSectionData (endsCompactData edge (Q.data p) s 0) Tc δ
            (cobordismFixedBoundaryTracePlanes (movedLowerEmbedding G φ edge P₀)
              (compactEndEmbedding edge hR hSmall (endIndex edge s 0))
              (cobordismFixedBoundary_compactCentre (RemainingDart edge) u.map) K.frame hc₀ hc₁)),
          (C.linearization.IsFredholm ↔ Dc.linearization.IsFredholm) ∧
            (Surjective C.linearization ↔ Surjective Dc.linearization) ∧
            (C.linearization.IsFredholm → C.linearization.index = Dc.linearization.index)) ∧
      (∃ (F : CobordismFixedBoundaryAmbientFrame
            (cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge)) u.map)
        (K : CobordismFixedBoundaryAmbientFrame
            (cobordismFixedBoundary_compactProductInclusion (RemainingDart edge))
            (cobordismFixedBoundary_compactCentre (RemainingDart edge) u.map))
        (_ : ∀ q z, F.frame q z = ((z.1.1, (K.frame q (z.1.2, z.2)).1),
            (K.frame q (z.1.2, z.2)).2))
        (_ : ∀ q z, F.matrix q z = ((z.1.1, (K.matrix q (z.1.2, z.2)).1),
            (K.matrix q (z.1.2, z.2)).2))
        (T : CobordismFixedBoundaryCompactTube
            (cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge))
            (lowerEmbedding G φ edge P₀ hprof) (upperEmbedding edge hR s) u.map F.matrix)
        (Tc : CobordismFixedBoundaryCompactTube
            (cobordismFixedBoundary_compactProductInclusion (RemainingDart edge))
            (movedLowerEmbedding G φ edge P₀)
            (compactEndEmbedding edge hR hSmall (endIndex edge s 0))
            (cobordismFixedBoundary_compactCentre (RemainingDart edge) u.map) K.matrix)
        (h₀ : ∀ r, u.map (r, chordStart) ∈ range (lowerEmbedding G φ edge P₀ hprof))
        (h₁ : ∀ r, u.map (r, chordFinish) ∈ range (upperEmbedding edge hR s))
        (hc₀ : ∀ r, cobordismFixedBoundary_compactCentre (RemainingDart edge) u.map
            (r, chordStart) ∈ range (movedLowerEmbedding G φ edge P₀))
        (hc₁ : ∀ r, cobordismFixedBoundary_compactCentre (RemainingDart edge) u.map
            (r, chordFinish) ∈ range (compactEndEmbedding edge hR hSmall (endIndex edge s 0)))
        (C : CobordismFixedBoundarySpatialSectionData (retainedData hQ W p s b) T δ
            (cobordismFixedBoundaryTracePlanes (lowerEmbedding G φ edge P₀ hprof)
              (upperEmbedding edge hR s) u.map F.frame h₀ h₁))
        (Dc : CobordismFixedBoundarySpatialSectionData (endsCompactData edge (Q.data p) s 0) Tc δ
            (cobordismFixedBoundaryTracePlanes (movedLowerEmbedding G φ edge P₀)
              (compactEndEmbedding edge hR hSmall (endIndex edge s 0))
              (cobordismFixedBoundary_compactCentre (RemainingDart edge) u.map) K.frame hc₀ hc₁)),
        C.linearization.IsFredholm ∧ Dc.linearization.IsFredholm ∧
          C.linearization.index = Dc.linearization.index) := by
  have huv := outgoingFullStripHomeomorph_map_eq_insertMap hQ W p s b w
  have hbase := sameFibre_section_index_eq (RemainingDart edge)
    (retainedData_hamiltonian_zero hQ W s p b) (fun _ _ ↦ rfl)
    (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1))
    (WB).outgoingCrossing (deriv (WB).outgoingProfile (WB).outgoingCrossing)
    ((NativeCylindricalDiagonal.outgoingProfile_differentiable WB) _).hasDerivAt
    (WB).crossing_derivatives_neg.1
    (selectedEndNeighborhood_isOpen WB 0) (selectedEndPoint_mem_neighborhood WB 0)
    (Correspondence.family_productNearFibre edge hR WB _ (endsCompactData edge (Q.data p) s)
      (retainedEndFamily (hQ := hQ) (W := W) p s) b 0)
    (movedLowerEmbedding G φ edge P₀) (upperEmbedding edge hR s)
    (compactEndEmbedding edge hR hSmall (endIndex edge s 0))
    (upperEmbedding_isLagrangian edge hR s)
    (by simpa only [compactEndEmbedding, SmoothEmbedding.coe_ofIsSmoothEmbedding] using
      compactEndParam_isLagrangian edge hR hSmall (endIndex edge s 0))
    (Correspondence.upperOverCrossing edge hR WB s 0 (fun h ↦ absurd h (by decide)))
    (lowerEmbedding_range G φ edge P₀ _) (upperEmbedding_range edge hR s)
    (outgoingFullStripHomeomorph hQ W p s b w) (endCompactStrip hQ p s 0 w) huv
  obtain ⟨F, K, hFK, hMK, T, Tc, h₀, h₁, hc₀, hc₁, C, Dc, hCF⟩ :=
    exists_fredholm_product_companion_at hQ W p s 0 b
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) hδ
      (cobordismFixedPlanarParam (WB).outgoingProfile (WB).outgoingCrossing)
      (outgoingFullStripHomeomorph hQ W p s b w) (endCompactStrip hQ p s 0 w) huv hProd
  have hEx := hbase F K hFK hMK T Tc hδ hPlanar.1 h₀ h₁ hc₀ hc₁ C Dc
  exact ⟨huv, fun F K hFK hMK T Tc h₀ h₁ hc₀ hc₁ C Dc ↦
    hbase F K hFK hMK T Tc hδ hPlanar.1 h₀ h₁ hc₀ hc₁ C Dc,
    F, K, hFK, hMK, T, Tc, h₀, h₁, hc₀, hc₁, C, Dc,
    hCF, hEx.1.mp hCF, hEx.2.2 hCF⟩

/-- **Pinned incoming (`i : Fin 2`, `k = i.succ`, `y₀ = incomingParameter WB i`) weighted diagonal
index equality with explicit non-vacuity (`CertifiedProductFrameWeight`):** for every proper stage
`edge ∉ s` (including `s = ∅`) and every incoming full-dart end strip `w` of
`Q.data p (endIndex edge s i.succ)`, proves BOTH universal index equality AND explicit existence
of a Fredholm product-frame pair `(F, K, T, Tc, C, Dc)` at weight `δ`. -/
theorem retainedData_incoming_diagonal_index_eq
    {δ : ℝ} (hδ : 0 ≤ δ) (hPlanar : BufferedPlanarWeight W δ)
    (p : HilbertParameters) (s : Finset E) (he : edge ∉ s) (b : HilbertParameters) (i : Fin 2)
    {x y : EndC p (endIndex edge s i.succ)}
    (w : Strip (Q.data p (endIndex edge s i.succ)) x y)
    (hProd : ProductFrameFredholmAt (RemainingDart edge) (retainedData hQ W p s b)
      (lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) (incomingFullStripHomeomorph hQ W p s he b i w) δ) :
    let hprof := contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)
    let u := incomingFullStripHomeomorph hQ W p s he b i w
    let v := endCompactStrip hQ p s i.succ w
    u.map = NativeCylindricalDiagonal.Fibre.insertMap
        (cobordismFixedPlanarParam (WB).incomingProfile
          (NativeCylindricalActualEnds.incomingParameter WB i)) v.map ∧
      (∀ (F : CobordismFixedBoundaryAmbientFrame
            (cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge)) u.map)
        (K : CobordismFixedBoundaryAmbientFrame
            (cobordismFixedBoundary_compactProductInclusion (RemainingDart edge))
            (cobordismFixedBoundary_compactCentre (RemainingDart edge) u.map)),
        (∀ q z, F.frame q z = ((z.1.1, (K.frame q (z.1.2, z.2)).1),
            (K.frame q (z.1.2, z.2)).2)) →
        (∀ q z, F.matrix q z = ((z.1.1, (K.matrix q (z.1.2, z.2)).1),
            (K.matrix q (z.1.2, z.2)).2)) →
        ∀ (T : CobordismFixedBoundaryCompactTube
            (cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge))
            (lowerEmbedding G φ edge P₀ hprof) (upperEmbedding edge hR s) u.map F.matrix)
          (Tc : CobordismFixedBoundaryCompactTube
            (cobordismFixedBoundary_compactProductInclusion (RemainingDart edge))
            (movedLowerEmbedding G φ edge P₀)
            (compactEndEmbedding edge hR hSmall (endIndex edge s i.succ))
            (cobordismFixedBoundary_compactCentre (RemainingDart edge) u.map) K.matrix)
          (h₀ : ∀ r, u.map (r, chordStart) ∈ range (lowerEmbedding G φ edge P₀ hprof))
          (h₁ : ∀ r, u.map (r, chordFinish) ∈ range (upperEmbedding edge hR s))
          (hc₀ : ∀ r, cobordismFixedBoundary_compactCentre (RemainingDart edge) u.map
            (r, chordStart) ∈ range (movedLowerEmbedding G φ edge P₀))
          (hc₁ : ∀ r, cobordismFixedBoundary_compactCentre (RemainingDart edge) u.map
            (r, chordFinish) ∈ range (compactEndEmbedding edge hR hSmall (endIndex edge s i.succ)))
          (C : CobordismFixedBoundarySpatialSectionData (retainedData hQ W p s b) T δ
            (cobordismFixedBoundaryTracePlanes (lowerEmbedding G φ edge P₀ hprof)
              (upperEmbedding edge hR s) u.map F.frame h₀ h₁))
          (Dc : CobordismFixedBoundarySpatialSectionData
            (endsCompactData edge (Q.data p) s i.succ) Tc δ
            (cobordismFixedBoundaryTracePlanes (movedLowerEmbedding G φ edge P₀)
              (compactEndEmbedding edge hR hSmall (endIndex edge s i.succ))
              (cobordismFixedBoundary_compactCentre (RemainingDart edge) u.map) K.frame hc₀ hc₁)),
          (C.linearization.IsFredholm ↔ Dc.linearization.IsFredholm) ∧
            (Surjective C.linearization ↔ Surjective Dc.linearization) ∧
            (C.linearization.IsFredholm → C.linearization.index = Dc.linearization.index)) ∧
      (∃ (F : CobordismFixedBoundaryAmbientFrame
            (cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge)) u.map)
        (K : CobordismFixedBoundaryAmbientFrame
            (cobordismFixedBoundary_compactProductInclusion (RemainingDart edge))
            (cobordismFixedBoundary_compactCentre (RemainingDart edge) u.map))
        (_ : ∀ q z, F.frame q z = ((z.1.1, (K.frame q (z.1.2, z.2)).1),
            (K.frame q (z.1.2, z.2)).2))
        (_ : ∀ q z, F.matrix q z = ((z.1.1, (K.matrix q (z.1.2, z.2)).1),
            (K.matrix q (z.1.2, z.2)).2))
        (T : CobordismFixedBoundaryCompactTube
            (cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge))
            (lowerEmbedding G φ edge P₀ hprof) (upperEmbedding edge hR s) u.map F.matrix)
        (Tc : CobordismFixedBoundaryCompactTube
            (cobordismFixedBoundary_compactProductInclusion (RemainingDart edge))
            (movedLowerEmbedding G φ edge P₀)
            (compactEndEmbedding edge hR hSmall (endIndex edge s i.succ))
            (cobordismFixedBoundary_compactCentre (RemainingDart edge) u.map) K.matrix)
        (h₀ : ∀ r, u.map (r, chordStart) ∈ range (lowerEmbedding G φ edge P₀ hprof))
        (h₁ : ∀ r, u.map (r, chordFinish) ∈ range (upperEmbedding edge hR s))
        (hc₀ : ∀ r, cobordismFixedBoundary_compactCentre (RemainingDart edge) u.map
            (r, chordStart) ∈ range (movedLowerEmbedding G φ edge P₀))
        (hc₁ : ∀ r, cobordismFixedBoundary_compactCentre (RemainingDart edge) u.map
            (r, chordFinish) ∈ range (compactEndEmbedding edge hR hSmall (endIndex edge s i.succ)))
        (C : CobordismFixedBoundarySpatialSectionData (retainedData hQ W p s b) T δ
            (cobordismFixedBoundaryTracePlanes (lowerEmbedding G φ edge P₀ hprof)
              (upperEmbedding edge hR s) u.map F.frame h₀ h₁))
        (Dc : CobordismFixedBoundarySpatialSectionData
            (endsCompactData edge (Q.data p) s i.succ) Tc δ
            (cobordismFixedBoundaryTracePlanes (movedLowerEmbedding G φ edge P₀)
              (compactEndEmbedding edge hR hSmall (endIndex edge s i.succ))
              (cobordismFixedBoundary_compactCentre (RemainingDart edge) u.map) K.frame hc₀ hc₁)),
        C.linearization.IsFredholm ∧ Dc.linearization.IsFredholm ∧
          C.linearization.index = Dc.linearization.index) := by
  have huv := incomingFullStripHomeomorph_map_eq_insertMap hQ W p s he b i w
  have hneg : deriv (WB).incomingProfile
      (NativeCylindricalActualEnds.incomingParameter WB i) < 0 := by
    fin_cases i
    · exact (WB).crossing_derivatives_neg.2.1
    · exact (WB).crossing_derivatives_neg.2.2
  have hδm : δ < -Real.arctan (deriv (WB).incomingProfile
      (NativeCylindricalActualEnds.incomingParameter WB i)) := by
    fin_cases i
    · exact hPlanar.2.1
    · exact hPlanar.2.2.1
  have hpt : cobordismFixedPlanarParam (cylindricalTestProfile (WB).H (-(WB).C - 2))
      (NativeCylindricalActualEnds.incomingParameter WB i) =
      nativeCylindricalSelectedEndPoint WB i.succ := by
    fin_cases i <;> rfl
  have hbase := sameFibre_section_index_eq (RemainingDart edge)
    (retainedData_hamiltonian_zero hQ W s p b) (fun _ _ ↦ rfl)
    (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2))
    (NativeCylindricalActualEnds.incomingParameter WB i)
    (deriv (WB).incomingProfile (NativeCylindricalActualEnds.incomingParameter WB i))
    ((NativeCylindricalDiagonal.incomingProfile_differentiable WB) _).hasDerivAt
    hneg
    (selectedEndNeighborhood_isOpen WB i.succ)
    (by rw [hpt]; exact selectedEndPoint_mem_neighborhood WB i.succ)
    (Correspondence.family_productNearFibre edge hR WB _ (endsCompactData edge (Q.data p) s)
      (retainedEndFamily (hQ := hQ) (W := W) p s) b i.succ)
    (movedLowerEmbedding G φ edge P₀) (upperEmbedding edge hR s)
    (compactEndEmbedding edge hR hSmall (endIndex edge s i.succ))
    (upperEmbedding_isLagrangian edge hR s)
    (by simpa only [compactEndEmbedding, SmoothEmbedding.coe_ofIsSmoothEmbedding] using
      compactEndParam_isLagrangian edge hR hSmall (endIndex edge s i.succ))
    (by rw [hpt]; exact Correspondence.upperOverCrossing edge hR WB s i.succ (fun _ ↦ he))
    (lowerEmbedding_range G φ edge P₀ _) (upperEmbedding_range edge hR s)
    (incomingFullStripHomeomorph hQ W p s he b i w) (endCompactStrip hQ p s i.succ w) huv
  obtain ⟨F, K, hFK, hMK, T, Tc, h₀, h₁, hc₀, hc₁, C, Dc, hCF⟩ :=
    exists_fredholm_product_companion_at hQ W p s i.succ b
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) hδ
      (cobordismFixedPlanarParam (WB).incomingProfile
        (NativeCylindricalActualEnds.incomingParameter WB i))
      (incomingFullStripHomeomorph hQ W p s he b i w) (endCompactStrip hQ p s i.succ w) huv hProd
  have hEx := hbase F K hFK hMK T Tc hδ hδm h₀ h₁ hc₀ hc₁ C Dc
  exact ⟨huv, fun F K hFK hMK T Tc h₀ h₁ hc₀ hc₁ C Dc ↦
    hbase F K hFK hMK T Tc hδ hδm h₀ h₁ hc₀ hc₁ C Dc,
    F, K, hFK, hMK, T, Tc, h₀, h₁, hc₀, hc₁, C, Dc,
    hCF, hEx.1.mp hCF, hEx.2.2 hCF⟩

end RetainedIndexSplit

end RetainedBlocks

/-! ## Same-witness closing theorem on the selected regular tuple (`end-blocks`) -/

section SelectedEndBlocks

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (T : NativeCylindricalTestWindow hR)

local notation "hRefM" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow T
local notation "P₀" => originalHeightData hRefM Up hUp a (∅, false)
local notation "Moved" => originalMovedLower G hRefM Up hUp a
local notation "C₀" => compactSupport edge Moved
local notation "L₀" profile:max => cobordismFixedBoundaryLower profile C₀
local notation "L₁" s:max => cobordismFixedBoundaryUpper hR (remainingStage edge s)
local notation "EndSup" i:max => nativeTraceEndUpperSupport hR (Fact.out (p := R < 1 / 8)) edge i
local notation "hSmall" => Fact.out (p := R < 1 / 8)

local instance endBlocksSelectedTraceChartInst :
    ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance endBlocksSelectedTraceManifoldInst :
    IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

set_option maxHeartbeats 3000000

/-- **Same-witness closing theorem of `end-blocks` on the exact selected regular tuple**
returned by `select_originalPacket_regularCylindricalMembers_rigidFinite` (ONE call; nothing is
re-selected): one single `(β, rate, δ, F, aL, pStar, S, bStar)` carries all upstream regularity,
energy–index (`SelectedStageEnergyIndex`), and rigid-finiteness (`SelectedStageRigidFinite`)
witnesses together with:
1. **Unconditional `indexOneQuotient` finiteness** for **all** ordered chord pairs `(i, o)`
   (both `i ≠ o` and self-loops `i = o`, via `selectedStageRigidFinite_all`), on the outgoing
   profile (`∀ s`), incoming profile (`∀ s, edge ∉ s`, including `s = ∅`), and the intrinsic
   isolated-end quotients `outgoingEndIndexOneQuotient` and `incomingEndIndexOneQuotient`.
2. **Unconditional outgoing `indexOneQuotient` differential identifications** (`∀ s`, `∀ f : E → Kˣ`):
   both literal paper-restriction equality and `nativeTraceEndModuliEvaluation` diagonal-unit
   isomorphism (zero `hP`, zero `hFin`, zero `hEI` hypotheses).
3. **Unconditional incoming `indexOneQuotient` upper-triangular differential identifications**
   (`∀ s, edge ∉ s`, `∀ f : E → Kˣ`): all 3 forms (literal paper-restriction,
   `nativeTraceEndModuliEvaluation`, and literal pairwise graph `stageExponent G φ`) via
   `incomingChordSumEquiv`, plus exact vanishing of the forbidden `antidiagonal → torus` entry.
4. Strip-level `movingEvaluation` equalities and `b`-independent endpoint gauges (including
   `outgoingNativeTraceEndGauge`, `incomingNativeTraceEndGauge` for both `i = 0, 1`,
   `incomingTorusGraphGauge`, and `incomingAntiGraphGauge`), plus empty forbidden `anti → torus`
   strip carrier.
5. Exact `(A) = (B) = (C)` full index equality `levelIndex = {outgoing,incoming}EndRoundIndex` and
   exact pinned weighted diagonal Fredholm index split (`k = 0` outgoing, `k = i.succ` incoming)
   at the retained weight `δ` **with explicit non-vacuity** (existence of a Fredholm product-frame
   section pair `(F, K, T, Tc, C, Dc)` via `CertifiedProductFrameWeight`). -/
theorem selected_regular_endBlocks
    (hU : EndCollar G edge hRefM Up hUp hR a U)
    (hEsc : CollarEscapes G edge hRefM Up hUp hR a U)
    (axes : Dart E → Vec3) (ha : GenericHeightAxes G φ axes)
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
    (endAllowed : Set HilbertParameters)
    (hEndOpen : IsOpen endAllowed) (hEndNe : endAllowed.Nonempty)
    (allowed : Finset E → Set HilbertParameters)
    (hOpen : ∀ s, IsOpen (allowed s)) (hNe : ∀ s, (allowed s).Nonempty) :
    ∃ β > (0 : ℝ), ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < β ∧
      ∃ (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters),
        OriginalLocalPacket ε hε hπ rate δ F aL ∧
        OriginalPacketCylindricalWeight hQ T axes F aL δ ∧
        RetainedStationaryRegularAt hQ T δ ∧
        (∀ p : HilbertParameters, RetainedCrossRegularAt hQ T δ p) ∧
        ∃ pStar ∈ endAllowed,
          EndTupleRegular G φ edge hRefM Up hUp hR a U Q pStar δ ∧
          SelectedDiagonalLevelRegularAt hQ T pStar δ ∧
          ∃ (S : RetainedSelectionWindows hQ T pStar δ) (bStar : Finset E → HilbertParameters),
            (∀ s, bStar s ∈ allowed s) ∧
            (∀ s, SelectedStageParameterRegular hQ T S s (bStar s)) ∧
            (∀ s, SelectedStageEnergyIndex hQ T S s (bStar s)) ∧
            (∀ s, SelectedStageRigidFinite hQ T S s (bStar s)) ∧
            -- (1) Unconditional `indexOneQuotient` finiteness for ALL chord pairs (incl. `i = o`)
            (∀ (s : Finset E),
              (∀ i o : HamiltonianChord (retainedData hQ T pStar s (bStar s))
                  (L₀ (WB).outgoingProfile) (L₁ s),
                (indexOneQuotient (RemainingDart edge)
                  (lowerEmbedding G φ edge P₀
                    (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
                  (upperEmbedding edge hR s)
                  (lowerEmbedding_range G φ edge P₀ _) (upperEmbedding_range edge hR s)
                  (S.outSelect s (bStar s)) i o).Finite) ∧
              (∀ x y : HamiltonianChord (Q.data pStar (endIndex edge s 0)) G.vertexConstraint
                  (EndSup (endIndex edge s 0)),
                (outgoingEndIndexOneQuotient hQ T pStar s x y).Finite) ∧
              ∀ he : edge ∉ s,
                (∀ i o : HamiltonianChord (retainedData hQ T pStar s (bStar s))
                    (L₀ (WB).incomingProfile) (L₁ s),
                  (indexOneQuotient (RemainingDart edge)
                    (lowerEmbedding G φ edge P₀
                      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
                    (upperEmbedding edge hR s)
                    (lowerEmbedding_range G φ edge P₀ _) (upperEmbedding_range edge hR s)
                    (S.inSelect s he (bStar s)) i o).Finite) ∧
                ∀ (i : Fin 2) (x y : HamiltonianChord (Q.data pStar (endIndex edge s i.succ))
                    G.vertexConstraint (EndSup (endIndex edge s i.succ))),
                  (incomingEndIndexOneQuotient hQ T pStar s he i x y).Finite) ∧
            -- (2) Unconditional outgoing `indexOneQuotient` differential identifications
            (∀ (s : Finset E) (f : E → JainFirst.Pairwise.Kˣ)
              (hFO : ∀ i o : HamiltonianChord (retainedData hQ T pStar s (bStar s))
                  (L₀ (WB).outgoingProfile) (L₁ s),
                (indexOneQuotient (RemainingDart edge)
                  (lowerEmbedding G φ edge P₀
                    (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
                  (upperEmbedding edge hR s)
                  (lowerEmbedding_range G φ edge P₀ _) (upperEmbedding_range edge hR s)
                  (S.outSelect s (bStar s)) i o).Finite),
                let Pcyl : ∀ {x y : HamiltonianChord (retainedData hQ T pStar s (bStar s))
                    (L₀ (WB).outgoingProfile) (L₁ s)}, StripModuli x y → Prop :=
                  fun {x y} q ↦ q ∈ indexOneQuotient (RemainingDart edge)
                    (lowerEmbedding G φ edge P₀
                      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
                    (upperEmbedding edge hR s)
                    (lowerEmbedding_range G φ edge P₀ _) (upperEmbedding_range edge hR s)
                    (S.outSelect s (bStar s)) x y
                let Pend : ∀ {x y : HamiltonianChord (Q.data pStar (endIndex edge s 0))
                    G.vertexConstraint (EndSup (endIndex edge s 0))}, StripModuli x y → Prop :=
                  fun {x y} q ↦ q ∈ outgoingEndIndexOneQuotient hQ T pStar s x y
                let _ : Fintype (HamiltonianChord (Q.data pStar (endIndex edge s 0))
                    G.vertexConstraint (EndSup (endIndex edge s 0))) :=
                  @Fintype.ofFinite _ (member_endChords_finite hQ pStar (endIndex edge s 0))
                let _ : Fintype (HamiltonianChord (retainedData hQ T pStar s (bStar s))
                    (L₀ (WB).outgoingProfile) (L₁ s)) :=
                  Fintype.ofEquiv _ (outgoingFullChordEquiv hQ T pStar s (bStar s))
                let _ : ∀ x y, Fintype {q : StripModuli x y // Pcyl q} :=
                  fun x y ↦ @Fintype.ofFinite _ (hFO x y).to_subtype
                let _ : ∀ x y, Fintype {q : StripModuli x y // Pend q} :=
                  fun _ _ ↦ @Fintype.ofFinite _
                    (outgoingEndIndexOneQuotient_finite_of_ambient hQ T pStar s (bStar s)
                      (S.outSelect s (bStar s)) (hFO _ _)).to_subtype
                let _ := Classical.decEq (HamiltonianChord (Q.data pStar (endIndex edge s 0))
                  G.vertexConstraint (EndSup (endIndex edge s 0)))
                let _ := Classical.decEq (HamiltonianChord (retainedData hQ T pStar s (bStar s))
                  (L₀ (WB).outgoingProfile) (L₁ s))
                let dOut := weightedDifferential (fun x y ↦ {q : StripModuli x y // Pcyl q})
                  (fun q ↦ (retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRefM)
                    (upper := Up) (hUpper := hUp) (hR := hR) (a := a)
                    s (WB).outgoingProfile f q.val.polygonClass : JainFirst.Pairwise.K))
                let dEndPaper := weightedDifferential (fun x y ↦ {q : StripModuli x y // Pend q})
                  (fun q ↦ (stripWeight f (-outgoingPaperModuliEvaluation hQ T pStar s q.val) :
                    JainFirst.Pairwise.K))
                let dEndNat := weightedDifferential (fun x y ↦ {q : StripModuli x y // Pend q})
                  (fun q ↦ (stripWeight f (-nativeTraceEndModuliEvaluation G φ hR hSmall edge
                    (Q.data pStar (endIndex edge s 0)) (endIndex edge s 0) q.val) :
                    JainFirst.Pairwise.K))
                (∀ v, chordRelabelEquiv (outgoingFullChordEquiv hQ T pStar s (bStar s))
                    (dEndPaper v) =
                  dOut (chordRelabelEquiv (outgoingFullChordEquiv hQ T pStar s (bStar s)) v)) ∧
                (∀ v, gaugedChordEquiv (outgoingFullChordEquiv hQ T pStar s (bStar s))
                    (fun x ↦ stripWeight f (outgoingNativeTraceEndGauge hQ T pStar s x))
                    (dEndNat v) =
                  dOut (gaugedChordEquiv (outgoingFullChordEquiv hQ T pStar s (bStar s))
                    (fun x ↦ stripWeight f (outgoingNativeTraceEndGauge hQ T pStar s x)) v))) ∧
            -- (3) Outgoing strip-level paper/gauge identities & `(A) = (B) = (C)` round index
            (∀ (s : Finset E) {x y : HamiltonianChord (Q.data pStar (endIndex edge s 0))
                G.vertexConstraint (EndSup (endIndex edge s 0))} (q : StripModuli x y),
              retainedMovingEvaluation (G := G) (φ := φ) (edge := edge) (hRef := hRefM)
                  (upper := Up) (hUpper := hUp) (hR := hR) (a := a) s (WB).outgoingProfile
                  (outgoingFullModuliHomeomorph hQ T pStar s (bStar s) q).polygonClass =
                outgoingPaperModuliEvaluation hQ T pStar s q ∧
              retainedMovingEvaluation (G := G) (φ := φ) (edge := edge) (hRef := hRefM)
                  (upper := Up) (hUpper := hUp) (hR := hR) (a := a) s (WB).outgoingProfile
                  (outgoingFullModuliHomeomorph hQ T pStar s (bStar s) q).polygonClass -
                nativeTraceEndModuliEvaluation G φ hR hSmall edge
                  (Q.data pStar (endIndex edge s 0)) (endIndex edge s 0) q =
                outgoingNativeTraceEndGauge hQ T pStar s x -
                  outgoingNativeTraceEndGauge hQ T pStar s y) ∧
            -- (4) Incoming forbidden block empty & ALL strip-level paper/nativeTraceEnd/graph gauges
            (∀ (s : Finset E) (he : edge ∉ s),
              (∀ (x : HamiltonianChord (Q.data pStar (insert edge s, false)) G.vertexConstraint
                    (edgeStage (insert edge s)))
                  (y : HamiltonianChord (Q.data pStar (s, false)) G.vertexConstraint (edgeStage s)),
                IsEmpty (Strip (retainedData hQ T pStar s (bStar s))
                  (incomingFullChord hQ T pStar s he (bStar s) 1 x)
                  (incomingFullChord hQ T pStar s he (bStar s) 0 y))) ∧
              (∀ (i : Fin 2) {x y : HamiltonianChord (Q.data pStar (endIndex edge s i.succ))
                    G.vertexConstraint (EndSup (endIndex edge s i.succ))} (q : StripModuli x y),
                retainedMovingEvaluation (G := G) (φ := φ) (edge := edge) (hRef := hRefM)
                    (upper := Up) (hUpper := hUp) (hR := hR) (a := a) s (WB).incomingProfile
                    (incomingFullModuliHomeomorph hQ T pStar s he (bStar s) i q).polygonClass =
                  incomingPaperModuliEvaluation hQ T pStar s he i q ∧
                retainedMovingEvaluation (G := G) (φ := φ) (edge := edge) (hRef := hRefM)
                    (upper := Up) (hUpper := hUp) (hR := hR) (a := a) s (WB).incomingProfile
                    (incomingFullModuliHomeomorph hQ T pStar s he (bStar s) i q).polygonClass -
                  nativeTraceEndModuliEvaluation G φ hR hSmall edge
                    (Q.data pStar (endIndex edge s i.succ)) (endIndex edge s i.succ) q =
                  incomingNativeTraceEndGauge hQ T pStar s he i x -
                    incomingNativeTraceEndGauge hQ T pStar s he i y) ∧
              (∀ {x y : HamiltonianChord (Q.data pStar (s, false)) G.vertexConstraint
                    (edgeStage s)} (q : StripModuli x y),
                retainedMovingEvaluation (G := G) (φ := φ) (edge := edge) (hRef := hRefM)
                    (upper := Up) (hUpper := hUp) (hR := hR) (a := a) s (WB).incomingProfile
                    (incomingFullModuliHomeomorph hQ T pStar s he (bStar s) 0 q).polygonClass -
                  polygonDegrees G φ (stageClassMap G s q.polygonClass) =
                  incomingTorusGraphGauge hQ T pStar s he x -
                    incomingTorusGraphGauge hQ T pStar s he y) ∧
              (∀ {x y : HamiltonianChord (Q.data pStar (insert edge s, false)) G.vertexConstraint
                    (edgeStage (insert edge s))} (q : StripModuli x y),
                retainedMovingEvaluation (G := G) (φ := φ) (edge := edge) (hRef := hRefM)
                    (upper := Up) (hUpper := hUp) (hR := hR) (a := a) s (WB).incomingProfile
                    (incomingFullModuliHomeomorph hQ T pStar s he (bStar s) 1 q).polygonClass -
                  polygonDegrees G φ (stageClassMap G (insert edge s) q.polygonClass) =
                  incomingAntiGraphGauge hQ T pStar s he x -
                    incomingAntiGraphGauge hQ T pStar s he y)) ∧
            -- (5) Exact `(A) = (B) = (C)` full index equality (`levelIndex = EndRoundIndex`)
            (∀ (s : Finset E),
              (∀ {x y : HamiltonianChord (Q.data pStar (endIndex edge s 0)) G.vertexConstraint
                  (EndSup (endIndex edge s 0))}
                  (w : Strip (Q.data pStar (endIndex edge s 0)) x y),
                levelIndex (RemainingDart edge)
                  (lowerEmbedding G φ edge P₀
                    (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
                  (upperEmbedding edge hR s)
                  (lowerEmbedding_range G φ edge P₀ _) (upperEmbedding_range edge hR s)
                  (S.outSelect s (bStar s))
                  (outgoingFullStripHomeomorph hQ T pStar s (bStar s) w) =
                  outgoingEndRoundIndex hQ T pStar s w) ∧
              ∀ (he : edge ∉ s) (i : Fin 2)
                  {x y : HamiltonianChord (Q.data pStar (endIndex edge s i.succ)) G.vertexConstraint
                    (EndSup (endIndex edge s i.succ))}
                  (w : Strip (Q.data pStar (endIndex edge s i.succ)) x y),
                levelIndex (RemainingDart edge)
                  (lowerEmbedding G φ edge P₀
                    (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
                  (upperEmbedding edge hR s)
                  (lowerEmbedding_range G φ edge P₀ _) (upperEmbedding_range edge hR s)
                  (S.inSelect s he (bStar s))
                  (incomingFullStripHomeomorph hQ T pStar s he (bStar s) i w) =
                  incomingEndRoundIndex hQ T pStar s he i w) ∧
            -- (6) Unconditional incoming `indexOneQuotient` triangular differential (all 3 forms)
            (∀ (s : Finset E) (he : edge ∉ s) (f : E → JainFirst.Pairwise.Kˣ),
              ∀ (hFI : ∀ i o : HamiltonianChord (retainedData hQ T pStar s (bStar s))
                  (L₀ (WB).incomingProfile) (L₁ s),
                (indexOneQuotient (RemainingDart edge)
                  (lowerEmbedding G φ edge P₀
                    (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
                  (upperEmbedding edge hR s)
                  (lowerEmbedding_range G φ edge P₀ _) (upperEmbedding_range edge hR s)
                  (S.inSelect s he (bStar s)) i o).Finite),
                let e := incomingChordSumEquiv hQ T pStar s he (bStar s)
                let Pcyl : ∀ {x y : HamiltonianChord (retainedData hQ T pStar s (bStar s))
                    (L₀ (WB).incomingProfile) (L₁ s)}, StripModuli x y → Prop :=
                  fun {x y} q ↦ q ∈ indexOneQuotient (RemainingDart edge)
                    (lowerEmbedding G φ edge P₀
                      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
                    (upperEmbedding edge hR s)
                    (lowerEmbedding_range G φ edge P₀ _) (upperEmbedding_range edge hR s)
                    (S.inSelect s he (bStar s)) x y
                let Panti : ∀ {x y : HamiltonianChord (Q.data pStar (insert edge s, false))
                    G.vertexConstraint (edgeStage (insert edge s))}, StripModuli x y → Prop :=
                  fun {x y} q ↦ q ∈ incomingEndIndexOneQuotient hQ T pStar s he 1 x y
                let Ptorus : ∀ {x y : HamiltonianChord (Q.data pStar (s, false))
                    G.vertexConstraint (edgeStage s)}, StripModuli x y → Prop :=
                  fun {x y} q ↦ q ∈ incomingEndIndexOneQuotient hQ T pStar s he 0 x y
                let _ : Fintype (HamiltonianChord (Q.data pStar (insert edge s, false))
                    G.vertexConstraint (edgeStage (insert edge s))) :=
                  @Fintype.ofFinite _ (member_endChords_finite hQ pStar (insert edge s, false))
                let _ : Fintype (HamiltonianChord (Q.data pStar (s, false))
                    G.vertexConstraint (edgeStage s)) :=
                  @Fintype.ofFinite _ (member_endChords_finite hQ pStar (s, false))
                let _ : Fintype (HamiltonianChord (retainedData hQ T pStar s (bStar s))
                    (L₀ (WB).incomingProfile) (L₁ s)) := Fintype.ofEquiv _ e
                let _ : ∀ x y, Fintype {q : StripModuli x y // Pcyl q} :=
                  fun x y ↦ @Fintype.ofFinite _ (hFI x y).to_subtype
                let _ : ∀ x y, Fintype {q : StripModuli x y // Panti q} :=
                  fun _ _ ↦ @Fintype.ofFinite _
                    (incomingEndIndexOneQuotient_finite_of_ambient hQ T pStar s he (bStar s) 1
                      (S.inSelect s he (bStar s)) (hFI _ _)).to_subtype
                let _ : ∀ x y, Fintype {q : StripModuli x y // Ptorus q} :=
                  fun _ _ ↦ @Fintype.ofFinite _
                    (incomingEndIndexOneQuotient_finite_of_ambient hQ T pStar s he (bStar s) 0
                      (S.inSelect s he (bStar s)) (hFI _ _)).to_subtype
                let _ := Classical.decEq (HamiltonianChord (Q.data pStar (insert edge s, false))
                  G.vertexConstraint (edgeStage (insert edge s)))
                let _ := Classical.decEq (HamiltonianChord (Q.data pStar (s, false))
                  G.vertexConstraint (edgeStage s))
                let _ := Classical.decEq (HamiltonianChord (retainedData hQ T pStar s (bStar s))
                  (L₀ (WB).incomingProfile) (L₁ s))
                let wCyl := fun {x y} (q : {q : StripModuli x y // Pcyl q}) ↦
                  (retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRefM)
                    (upper := Up) (hUpper := hUp) (hR := hR) (a := a)
                    s (WB).incomingProfile f q.val.polygonClass : JainFirst.Pairwise.K)
                let dIn := weightedDifferential (fun x y ↦ {q : StripModuli x y // Pcyl q}) wCyl
                let cross := crossBlockMap e (fun x y ↦ {q : StripModuli x y // Pcyl q}) wCyl
                let dAntiPaper := weightedDifferential (fun x y ↦ {q : StripModuli x y // Panti q})
                  (fun q ↦ (stripWeight f (-incomingPaperModuliEvaluation hQ T pStar s he 1 q.val) :
                    JainFirst.Pairwise.K))
                let dTorusPaper := weightedDifferential (fun x y ↦ {q : StripModuli x y // Ptorus q})
                  (fun q ↦ (stripWeight f (-incomingPaperModuliEvaluation hQ T pStar s he 0 q.val) :
                    JainFirst.Pairwise.K))
                let dAntiNat := weightedDifferential (fun x y ↦ {q : StripModuli x y // Panti q})
                  (fun q ↦ (stripWeight f (-nativeTraceEndModuliEvaluation G φ hR hSmall edge
                    (Q.data pStar (insert edge s, false)) (insert edge s, false) q.val) :
                    JainFirst.Pairwise.K))
                let dTorusNat := weightedDifferential (fun x y ↦ {q : StripModuli x y // Ptorus q})
                  (fun q ↦ (stripWeight f (-nativeTraceEndModuliEvaluation G φ hR hSmall edge
                    (Q.data pStar (s, false)) (s, false) q.val) : JainFirst.Pairwise.K))
                let ΦANat := unitScaleEquiv (fun x ↦
                  stripWeight f (incomingNativeTraceEndGauge hQ T pStar s he 1 x))
                let ΦTNat := unitScaleEquiv (fun x ↦
                  stripWeight f (incomingNativeTraceEndGauge hQ T pStar s he 0 x))
                let ΨNat := (ΦANat.prodCongr ΦTNat).trans (sumProdEquiv e)
                let crossNat := ΦANat.symm.toLinearMap.comp (cross.comp ΦTNat.toLinearMap)
                let dAntiGraph := weightedDifferential (fun x y ↦ {q : StripModuli x y // Panti q})
                  (fun q ↦ (stripWeight f (stageExponent G φ (insert edge s) q.val.polygonClass) :
                    JainFirst.Pairwise.K))
                let dTorusGraph := weightedDifferential (fun x y ↦ {q : StripModuli x y // Ptorus q})
                  (fun q ↦ (stripWeight f (stageExponent G φ s q.val.polygonClass) :
                    JainFirst.Pairwise.K))
                let ΦAGraph := unitScaleEquiv (fun x ↦
                  stripWeight f (incomingAntiGraphGauge hQ T pStar s he x))
                let ΦTGraph := unitScaleEquiv (fun x ↦
                  stripWeight f (incomingTorusGraphGauge hQ T pStar s he x))
                let ΨGraph := (ΦAGraph.prodCongr ΦTGraph).trans (sumProdEquiv e)
                let crossGraph := ΦAGraph.symm.toLinearMap.comp (cross.comp ΦTGraph.toLinearMap)
                (∀ pair, sumProdEquiv e (triangular dAntiPaper cross dTorusPaper pair) =
                    dIn (sumProdEquiv e pair)) ∧
                  (∀ pair, ΨNat (triangular dAntiNat crossNat dTorusNat pair) = dIn (ΨNat pair)) ∧
                  (∀ pair, ΨGraph (triangular dAntiGraph crossGraph dTorusGraph pair) =
                    dIn (ΨGraph pair)) ∧
                  (∀ x y, weightedMatrix (fun u v ↦ {q : StripModuli u v // Pcyl q}) wCyl
                    (e (Sum.inr y)) (e (Sum.inl x)) = 0)) ∧
            -- (7) Pinned diagonal weighted Fredholm index splits at `δ` with explicit non-vacuity
            (∀ (s : Finset E),
              (∀ {x y : HamiltonianChord (Q.data pStar (endIndex edge s 0)) G.vertexConstraint
                  (EndSup (endIndex edge s 0))}
                  (w : Strip (Q.data pStar (endIndex edge s 0)) x y),
                ∃ (Fr : CobordismFixedBoundaryAmbientFrame
                      (cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge))
                      (outgoingFullStripHomeomorph hQ T pStar s (bStar s) w).map)
                  (Kr : CobordismFixedBoundaryAmbientFrame
                      (cobordismFixedBoundary_compactProductInclusion (RemainingDart edge))
                      (cobordismFixedBoundary_compactCentre (RemainingDart edge)
                        (outgoingFullStripHomeomorph hQ T pStar s (bStar s) w).map))
                  (_ : ∀ q z, Fr.frame q z = ((z.1.1, (Kr.frame q (z.1.2, z.2)).1),
                      (Kr.frame q (z.1.2, z.2)).2))
                  (_ : ∀ q z, Fr.matrix q z = ((z.1.1, (Kr.matrix q (z.1.2, z.2)).1),
                      (Kr.matrix q (z.1.2, z.2)).2))
                  (Tb : CobordismFixedBoundaryCompactTube
                      (cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge))
                      (lowerEmbedding G φ edge P₀
                        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
                      (upperEmbedding edge hR s)
                      (outgoingFullStripHomeomorph hQ T pStar s (bStar s) w).map Fr.matrix)
                  (Tbc : CobordismFixedBoundaryCompactTube
                      (cobordismFixedBoundary_compactProductInclusion (RemainingDart edge))
                      (movedLowerEmbedding G φ edge P₀)
                      (compactEndEmbedding edge hR hSmall (endIndex edge s 0))
                      (cobordismFixedBoundary_compactCentre (RemainingDart edge)
                        (outgoingFullStripHomeomorph hQ T pStar s (bStar s) w).map) Kr.matrix)
                  (h₀ : ∀ r, (outgoingFullStripHomeomorph hQ T pStar s (bStar s) w).map
                      (r, chordStart) ∈ range (lowerEmbedding G φ edge P₀
                        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1))))
                  (h₁ : ∀ r, (outgoingFullStripHomeomorph hQ T pStar s (bStar s) w).map
                      (r, chordFinish) ∈ range (upperEmbedding edge hR s))
                  (hc₀ : ∀ r, cobordismFixedBoundary_compactCentre (RemainingDart edge)
                      (outgoingFullStripHomeomorph hQ T pStar s (bStar s) w).map (r, chordStart) ∈
                      range (movedLowerEmbedding G φ edge P₀))
                  (hc₁ : ∀ r, cobordismFixedBoundary_compactCentre (RemainingDart edge)
                      (outgoingFullStripHomeomorph hQ T pStar s (bStar s) w).map (r, chordFinish) ∈
                      range (compactEndEmbedding edge hR hSmall (endIndex edge s 0)))
                  (C : CobordismFixedBoundarySpatialSectionData
                      (retainedData hQ T pStar s (bStar s)) Tb δ
                      (cobordismFixedBoundaryTracePlanes
                        (lowerEmbedding G φ edge P₀
                          (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
                        (upperEmbedding edge hR s)
                        (outgoingFullStripHomeomorph hQ T pStar s (bStar s) w).map Fr.frame h₀ h₁))
                  (Dc : CobordismFixedBoundarySpatialSectionData
                      (endsCompactData edge (Q.data pStar) s 0) Tbc δ
                      (cobordismFixedBoundaryTracePlanes (movedLowerEmbedding G φ edge P₀)
                        (compactEndEmbedding edge hR hSmall (endIndex edge s 0))
                        (cobordismFixedBoundary_compactCentre (RemainingDart edge)
                          (outgoingFullStripHomeomorph hQ T pStar s (bStar s) w).map)
                        Kr.frame hc₀ hc₁)),
                  C.linearization.IsFredholm ∧ Dc.linearization.IsFredholm ∧
                    C.linearization.index = Dc.linearization.index) ∧
              ∀ (he : edge ∉ s) (i : Fin 2)
                  {x y : HamiltonianChord (Q.data pStar (endIndex edge s i.succ)) G.vertexConstraint
                    (EndSup (endIndex edge s i.succ))}
                  (w : Strip (Q.data pStar (endIndex edge s i.succ)) x y),
                ∃ (Fr : CobordismFixedBoundaryAmbientFrame
                      (cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge))
                      (incomingFullStripHomeomorph hQ T pStar s he (bStar s) i w).map)
                  (Kr : CobordismFixedBoundaryAmbientFrame
                      (cobordismFixedBoundary_compactProductInclusion (RemainingDart edge))
                      (cobordismFixedBoundary_compactCentre (RemainingDart edge)
                        (incomingFullStripHomeomorph hQ T pStar s he (bStar s) i w).map))
                  (_ : ∀ q z, Fr.frame q z = ((z.1.1, (Kr.frame q (z.1.2, z.2)).1),
                      (Kr.frame q (z.1.2, z.2)).2))
                  (_ : ∀ q z, Fr.matrix q z = ((z.1.1, (Kr.matrix q (z.1.2, z.2)).1),
                      (Kr.matrix q (z.1.2, z.2)).2))
                  (Tb : CobordismFixedBoundaryCompactTube
                      (cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge))
                      (lowerEmbedding G φ edge P₀
                        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
                      (upperEmbedding edge hR s)
                      (incomingFullStripHomeomorph hQ T pStar s he (bStar s) i w).map Fr.matrix)
                  (Tbc : CobordismFixedBoundaryCompactTube
                      (cobordismFixedBoundary_compactProductInclusion (RemainingDart edge))
                      (movedLowerEmbedding G φ edge P₀)
                      (compactEndEmbedding edge hR hSmall (endIndex edge s i.succ))
                      (cobordismFixedBoundary_compactCentre (RemainingDart edge)
                        (incomingFullStripHomeomorph hQ T pStar s he (bStar s) i w).map) Kr.matrix)
                  (h₀ : ∀ r, (incomingFullStripHomeomorph hQ T pStar s he (bStar s) i w).map
                      (r, chordStart) ∈ range (lowerEmbedding G φ edge P₀
                        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2))))
                  (h₁ : ∀ r, (incomingFullStripHomeomorph hQ T pStar s he (bStar s) i w).map
                      (r, chordFinish) ∈ range (upperEmbedding edge hR s))
                  (hc₀ : ∀ r, cobordismFixedBoundary_compactCentre (RemainingDart edge)
                      (incomingFullStripHomeomorph hQ T pStar s he (bStar s) i w).map
                      (r, chordStart) ∈ range (movedLowerEmbedding G φ edge P₀))
                  (hc₁ : ∀ r, cobordismFixedBoundary_compactCentre (RemainingDart edge)
                      (incomingFullStripHomeomorph hQ T pStar s he (bStar s) i w).map
                      (r, chordFinish) ∈
                      range (compactEndEmbedding edge hR hSmall (endIndex edge s i.succ)))
                  (C : CobordismFixedBoundarySpatialSectionData
                      (retainedData hQ T pStar s (bStar s)) Tb δ
                      (cobordismFixedBoundaryTracePlanes
                        (lowerEmbedding G φ edge P₀
                          (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
                        (upperEmbedding edge hR s)
                        (incomingFullStripHomeomorph hQ T pStar s he (bStar s) i w).map
                        Fr.frame h₀ h₁))
                  (Dc : CobordismFixedBoundarySpatialSectionData
                      (endsCompactData edge (Q.data pStar) s i.succ) Tbc δ
                      (cobordismFixedBoundaryTracePlanes (movedLowerEmbedding G φ edge P₀)
                        (compactEndEmbedding edge hR hSmall (endIndex edge s i.succ))
                        (cobordismFixedBoundary_compactCentre (RemainingDart edge)
                          (incomingFullStripHomeomorph hQ T pStar s he (bStar s) i w).map)
                        Kr.frame hc₀ hc₁)),
                  C.linearization.IsFredholm ∧ Dc.linearization.IsFredholm ∧
                    C.linearization.index = Dc.linearization.index) := by
  obtain ⟨β, hβ, rate, hRate, δ, hδ, hδβ, F, aL, hPacket, hWeight, hStat, hCross,
    pStar, hpAllowed, hEnds, hDiag, S, bStar, hbAllowed, hAllReg, hEI, hRF⟩ :=
    select_originalPacket_regularCylindricalMembers_rigidFinite hQ T hU hEsc axes ha hε hπ
      endAllowed hEndOpen hEndNe allowed hOpen hNe
  refine ⟨β, hβ, rate, hRate, δ, hδ, hδβ, F, aL, hPacket, hWeight, hStat, hCross,
    pStar, hpAllowed, hEnds, hDiag, S, bStar, hbAllowed, hAllReg, hEI, hRF,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    exact selectedStageRigidFinite_all hQ T S s (bStar s) (hRF s)
  · intro s f hFO
    exact outgoing_indexOne_block_identification hQ T pStar s (bStar s) f
      (S.outSelect s (bStar s)) hFO
  · intro s _ _ q
    exact ⟨outgoingFullModuli_paperEvaluation hQ T pStar s (bStar s) q,
      (exists_outgoing_nativeTraceEnd_gauge hQ T pStar s).choose_spec (bStar s) q⟩
  · intro s he
    refine ⟨incoming_anti_to_torus_isEmpty hQ T pStar s he (bStar s),
      fun i {_ _} q ↦ ⟨incomingFullModuli_paperEvaluation hQ T pStar s he (bStar s) i q,
        (exists_incoming_nativeTraceEnd_gauge hQ T pStar s he i).choose_spec (bStar s) q⟩,
      fun {_ _} q ↦ (exists_incoming_torus_graph_gauge hQ T pStar s he).choose_spec (bStar s) q,
      fun {_ _} q ↦ (exists_incoming_anti_graph_gauge hQ T pStar s he).choose_spec (bStar s) q⟩
  · intro s
    exact ⟨fun {_ _} w ↦ outgoing_levelIndex_eq_endRoundIndex hQ T pStar s (bStar s)
        (S.outSelect s (bStar s)) w,
      fun he i {_ _} w ↦ incoming_levelIndex_eq_endRoundIndex hQ T pStar s he (bStar s) i
        (S.inSelect s he (bStar s)) w⟩
  · intro s he f hFI
    exact incoming_indexOne_triangular_identification hQ T pStar s he (bStar s) f
      (S.inSelect s he (bStar s)) hFI
  · intro s
    exact ⟨fun {_ _} w ↦ (retainedData_outgoing_diagonal_index_eq hQ T hδ.le hWeight.2.2.1
        pStar s (bStar s) w
        (hWeight.2.2.2.2.2.2.2.1 pStar s (bStar s)
          (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) (Or.inl rfl)
          (outgoingFullStripHomeomorph hQ T pStar s (bStar s) w))).2.2,
      fun he i {_ _} w ↦ (retainedData_incoming_diagonal_index_eq hQ T hδ.le hWeight.2.2.1
        pStar s he (bStar s) i w
        (hWeight.2.2.2.2.2.2.2.1 pStar s (bStar s)
          (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) (Or.inr ⟨rfl, he⟩)
          (incomingFullStripHomeomorph hQ T pStar s he (bStar s) i w))).2.2⟩

end SelectedEndBlocks

end JainFirst.Unconditional.CylindricalEndBlocks
