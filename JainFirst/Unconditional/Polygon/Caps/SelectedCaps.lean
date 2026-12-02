module

public import JainFirst.Unconditional.Polygon.Capping.CentreReplacement
public import JainFirst.Unconditional.Polygon.Caps.InputCapPlanes
public import JainFirst.Unconditional.Polygon.Caps.OutputCapPlanes

/-!
# The caps of the literal selected centre (Seidel §11g, Lemma 11.11, (11.39))

For the selected native local model `M : SelectedLocalModel G φ a hn X d₀ x z u` (shared chart at the
centre `(a, d₀, x, z, u)`), Lemma 2 of C3 (`SelectedLocalModel.exists_centreDeepReplacement`) supplies
the end models of the literal centre derivative together with the deep replacement `D'`. This module
fixes that choice once (`selectedReplacementRow`, `selectedEndModel`; `selectedEndModel_spec` is the
complete statement of Lemma 2 for this choice, so later nodes read `D'` with the SAME end models), and
states the cap boundary conditions on these literal objects:

* `selectedInputCap_trace` / `selectedOutputCap_trace`: the input cap of every input end `i ≠ 0` and
  the output cap, on the polygon radii `Rh = harmonicAffineEndRadii d₀ hn`, carry Lagrangian boundary
  conditions that agree on the overlap with the deep polygon end with the polygon's linearized boundary
  planes `planes M.A` in the end model's source frame;
* `selectedInputCapPath_exists` / `selectedOutputCapPath_exists`: cap paths (from the lower to the
  upper end plane for inputs, reversed for the output) exist with any prescribed orientation
  behaviour of the end map.
-/

public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Module Set TauCeti
open JainFirst.Analysis
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal Manifold Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Chart
  JainFirst.Unconditional.Polygon.Capping
open JainFirst.Native.Slice.Block (stripFibreJetField)
open AffineEndRadiiCaps

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart E
local notation "J₀" => potentialProductStructure Dt
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "δ⋆" => selectedWeight G φ
local notation "P⋆" => selectedPair G φ
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "labels" => FloerGeometry.sideLabels X
local notation "Sₕ" => harmonicPolygonSobolevData d₀.val hn (selectedWeight G φ)
local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)
local notation "Kd" => FloerGeometry.polygonData (Base) n X d₀.val
local notation "Rh" => harmonicAffineEndRadii d₀.val hn

/-- **Negative control: the output cap needs the reversed convention.** A cap path with the input
convention (lower to upper) put on the output cap gives, on the cap end and neck, the plane of the
OPPOSITE polygon side, which is transverse to the correct one and hence different when the planes are
nonzero. -/
theorem outputCapPlanes_wrongConvention {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {m : ℕ} {d : Domain m} {hm : 1 ≤ m} (R : AffineEndRadii d hm) (c : StripTransverseModel W)
    (γ : CapPath c.form c.complexStructure c.lowerPlane c.upperPlane) (hne : c.lowerPlane ≠ ⊥)
    {L s : ℝ} (hs : s ≤ L) (b : Bool) :
    outputCapPlanes R γ L 0 (R.strip 0 (-s, 1 - (if b then 1 else 0))) ≠ c.planes (!b) s := by
  rw [outputCapPlanes_strip R γ hs b 0]
  intro h
  have hT := c.transverse
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, StripTransverseModel.planes_true] at h
    exact hne (disjoint_self.1 (h ▸ hT))
  · simp only [↓reduceIte, Bool.not_true, StripTransverseModel.planes_false] at h
    exact hne (disjoint_self.1 (h ▸ hT))

/-- The row of the deep replacement, chosen once from Lemma 2 of C3. -/
@[expose] def selectedReplacementRow (M : SelectedLocalModel G φ a hn X d₀ x z u) :
    ℂ → (Fibre × Fibre × Fibre) →L[ℝ] Fibre :=
  Classical.choose M.exists_centreDeepReplacement

/-- **The selected end models** of the literal centre derivative (the choice carrying `D'`). -/
@[expose] def selectedEndModel (M : SelectedLocalModel G φ a hn X d₀ x z u) :
    ∀ i : Fin (n + 1), EndFrameModel (Kd) (Rh) (δ⋆)
      (GraphPolygonReferenceField.planes G φ (labels) M.A u.onSide) i (selectedReplacementRow M) :=
  Classical.choose (Classical.choose_spec M.exists_centreDeepReplacement)

/-- **Lemma 2 of C3 for the selected end models**: the plane identifications of their transverse
models and the deep replacement `D'` (Fredholm, same index) with the same end models. The last three
components of the per-end clause (node `cap-degree`) say that the chord `g` is the end chord of the
generators, that the constant model is invertible on `|ν| < ε` with `δ⋆ < ε`, and give the source
frame `C` as the fibre derivative of the end chart tube. -/
theorem selectedEndModel_spec (M : SelectedLocalModel G φ a hn X d₀ x z u) :
    (∀ v : M.W, (M.centreDerivative v : ℂ → Fibre) =ᵐ[(Sₕ).measure]
      fun w ↦ selectedReplacementRow M w (v.val w)) ∧
    (∀ i : Fin (n + 1), ∃ (ψ : PartialDiffeomorph (sphereProductModel Dt) 𝓘(ℝ, Fibre)
        (Dt → UnitSphere) Fibre ∞)
        (g : HamiltonianChord (FloerGeometry.stripDataAtEnd (Base) X i)
          (V2.decoratedLabels G (Fin.cases (X 0) (fun k ↦ X (Fin.castSucc k)) i))
          (V2.decoratedLabels G (Fin.cases (X (Fin.last n)) (fun k ↦ X (Fin.succ k)) i))),
        g.val chordStart ∈ ψ.source ∧ ψ (g.val chordStart) = 0 ∧
        ψ.toOpenPartialHomeomorph.IsImage
          (V2.decoratedLabels G (Fin.cases (X 0) (fun k ↦ X (Fin.castSucc k)) i))
          (selectedEndModel M i).c.lowerPlane ∧
        ψ.toOpenPartialHomeomorph.IsImage (chordFlow (FloerGeometry.stripDataAtEnd (Base) X i) 0 1 ⁻¹'
          V2.decoratedLabels G (Fin.cases (X (Fin.last n)) (fun k ↦ X (Fin.succ k)) i))
          (selectedEndModel M i).c.upperPlane ∧
        (J₀).chartPushforward ψ.toOpenPartialHomeomorph 0 = (selectedEndModel M i).c.principal 0 ∧
        (selectedEndModel M i).sym = stripEndChartJetSymbol (J₀) ψ
          (chordFlowRawEnd (FloerGeometry.stripDataAtEnd (Base) X i)
            (u.toFun ∘ ((Kd).endChart i).toFun)) ∧
        (selectedGeometry G φ a).endPaths X x z i = g.val ∧
        (∃ ε > δ⋆, ∀ ν : ℝ, |ν| < ε →
          (Native.Slice.Block.stripConstantPrincipal ((selectedEndModel M i).c.principal 0) ν
            (selectedEndModel M i).c.planes 4).IsInvertible) ∧
        (selectedEndModel M i).C = fun q ↦ chartFibreFDeriv
          (polygonEndChartTube (FloerGeometry.stripDataAtEnd (Base) X i) ψ
            (StripLikeEnd.toFun (AffineEndRadii.chart (Rh) i)) (M.A.tube G φ (labels))) q 0) ∧
    ∃ (D' : M.W →L[ℝ] PolygonLp (V := Fibre) (Sₕ) 4)
      (row' : ℂ → (Fibre × Fibre × Fibre) →L[ℝ] Fibre) (a' : Fin (n + 1) → ℝ)
      (sym' : Fin (n + 1) → ℝ × ℝ → (Fibre × Fibre × Fibre) →L[ℝ] Fibre),
      D'.IsFredholm ∧ D'.index = M.centreDerivative.index ∧
      (∀ v : M.W, (D' v : ℂ → Fibre) =ᵐ[(Sₕ).measure] fun w ↦ row' w (v.val w)) ∧
      (∀ z, (∀ k, ∀ q ∈ endInterior k, ((Kd).endChart k).toFun q = z →
        signedStripTailLength (decide (k = 0)) q ≤ a' k) → row' z = selectedReplacementRow M z) ∧
      (∀ k, (selectedEndModel M k).start + 3 ≤ a' k ∧
        (∀ q ∈ openStrip, (selectedEndModel M k).start <
            signedStripTailLength (decide (k = 0)) q → ∀ j,
          sym' k q (stripFibreJetField (selectedEndModel M k).C q j) =
            (selectedEndModel M k).T q (row' (((Kd).endChart k).toFun q) j)) ∧
        (∀ q ∈ openStrip, signedStripTailLength (decide (k = 0)) q ≤ a' k →
          sym' k q = (selectedEndModel M k).sym q) ∧
        (∀ q ∈ openStrip, a' k + 1 ≤ signedStripTailLength (decide (k = 0)) q →
          sym' k q = stripTailConstantSymbol ((selectedEndModel M k).c.principal 0)) ∧
        (∀ q b, sym' k q (0, b, 0) = b) ∧
        (∀ q ∈ openStrip, (selectedEndModel M k).start <
            signedStripTailLength (decide (k = 0)) q →
          jetPrincipal (sym' k q) * jetPrincipal (sym' k q) = -1) ∧
        ContDiffOn ℝ ∞ (sym' k)
          {q | q ∈ openStrip ∧ (selectedEndModel M k).start <
            signedStripTailLength (decide (k = 0)) q} ∧
        (∀ q ∈ openStrip, a' k - 1 < signedStripTailLength (decide (k = 0)) q →
          sym' k q = replaceJet ((selectedEndModel M k).sym q)
            ((selectedEndModel M k).c.principal 0)
            (stripTailModelCutoff (decide (k = 0)) (a' k) q) ∧
          ‖(selectedEndModel M k).c.principal 0‖ *
            ‖(selectedEndModel M k).sym q -
              stripTailConstantSymbol ((selectedEndModel M k).c.principal 0)‖ ≤ 1) ∧
        (∃ θ > (0 : ℝ), (∀ P : Fibre →L[ℝ] Fibre, ‖P - (selectedEndModel M k).c.principal 0‖ ≤ θ →
            ∀ b s, Disjoint ((selectedEndModel M k).c.planes b s)
              (((selectedEndModel M k).c.planes b s).map (P : Fibre →ₗ[ℝ] Fibre))) ∧
          ∀ q ∈ openStrip, a' k - 1 < signedStripTailLength (decide (k = 0)) q →
            (2 * ‖(selectedEndModel M k).c.principal 0‖ ^ 2 + 1) *
              ‖(selectedEndModel M k).sym q -
                stripTailConstantSymbol ((selectedEndModel M k).c.principal 0)‖ ≤ θ / 2)) ∧
      ∃ (C : ℂ → AlmostComplexStructure Fibre) (Jc Bc : ℂ → Fibre →L[ℝ] Fibre),
        ContDiffOn ℝ ∞ Jc d₀.val.surface ∧ ContDiffOn ℝ ∞ Bc d₀.val.surface ∧
        (∀ w, (GraphPolygonReferenceField.modelSymplecticForm u.toFun).Compatible (C w)) ∧
        EqOn (fun w ↦ (C w).toLinearMap.toContinuousLinearMap) Jc d₀.val.surface ∧
        selectedReplacementRow M = fun w ↦ PolygonBodyLocalization.nativeBodyJetRow
          (polygonPartnerCoordinates (Sₕ) d₀.val d₀.val
            ((harmonicNormalizedSource hn d₀).discTransport (harmonicNormalizedSourceCenter hn d₀))
            ((harmonicNormalizedSource hn d₀).discTransportInverse
              (harmonicNormalizedSourceCenter hn d₀)) w) (Jc w) (Bc w) :=
  Classical.choose_spec (Classical.choose_spec M.exists_centreDeepReplacement)

/-- **The literal input caps: realization of the boundary condition.** For an input end `i ≠ 0` of
the selected centre and a cap path of its end model, the input cap boundary condition at depth `L`
agrees on `start < s ≤ L` with the polygon's linearized boundary planes `planes M.A` in the source
frame `C` of the selected end model. -/
theorem selectedInputCap_trace (M : SelectedLocalModel G φ a hn X d₀ x z u) {i : Fin (n + 1)}
    (hi : i ≠ 0)
    (γ : CapPath (selectedEndModel M i).c.form (selectedEndModel M i).c.complexStructure
      (selectedEndModel M i).c.lowerPlane (selectedEndModel M i).c.upperPlane)
    {L s : ℝ} (hstart : (selectedEndModel M i).start < s) (hsL : s ≤ L) (b : Bool) :
    ((Kd).endChart i).toFun (s, if b then 1 else 0) ∈ (inputCapDomain d₀.val).side 0 ∧
      ∀ v, (v ∈ GraphPolygonReferenceField.planes G φ (labels) M.A u.onSide
          ((selectedEndModel M i).side b) (((Kd).endChart i).toFun (s, if b then 1 else 0)) ↔
        (selectedEndModel M i).C (s, if b then 1 else 0) v ∈
          inputCapPlanes (Rh) γ i L 0 (((Kd).endChart i).toFun (s, if b then 1 else 0))) :=
  inputCapPlanes_trace (Rh) (selectedEndModel M i) hi γ hstart hsL b

/-- **Orientation-compatible input cap paths exist for the literal end planes.** -/
theorem selectedInputCapPath_exists (M : SelectedLocalModel G φ a hn X d₀ x z u)
    (i : Fin (n + 1)) {ι : Type} [Fintype ι] [Nonempty ι]
    (hι : Fintype.card ι = finrank ℝ (selectedEndModel M i).c.lowerPlane)
    (o₀ : Orientation ℝ (selectedEndModel M i).c.lowerPlane ι)
    (o₁ : Orientation ℝ (selectedEndModel M i).c.upperPlane ι) :
    ∃ γ : CapPath (selectedEndModel M i).c.form (selectedEndModel M i).c.complexStructure
        (selectedEndModel M i).c.lowerPlane (selectedEndModel M i).c.upperPlane,
      Orientation.map ι γ.endMap o₀ = o₁ :=
  CapPath.exists_map_orientation (selectedEndModel M i).c.compatible
    (selectedEndModel M i).c.lowerLagrangian (selectedEndModel M i).c.upperLagrangian
    (selectedEndModel M i).c.transverse hι o₀ o₁

/-- **The literal output cap: realization of the boundary condition** (reversed convention). -/
theorem selectedOutputCap_trace (M : SelectedLocalModel G φ a hn X d₀ x z u)
    (γ : CapPath (selectedEndModel M 0).c.form (selectedEndModel M 0).c.complexStructure
      (selectedEndModel M 0).c.upperPlane (selectedEndModel M 0).c.lowerPlane)
    {L s : ℝ} (hstart : (selectedEndModel M 0).start < -s) (hsL : -s ≤ L) (b : Bool) :
    ((Kd).endChart 0).toFun (s, if b then 1 else 0) ∈
        (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hn)).side 0 ∧
      ∀ v, (v ∈ GraphPolygonReferenceField.planes G φ (labels) M.A u.onSide
          ((selectedEndModel M 0).side b) (((Kd).endChart 0).toFun (s, if b then 1 else 0)) ↔
        (selectedEndModel M 0).C (s, if b then 1 else 0) v ∈
          outputCapPlanes (Rh) γ L 0 (((Kd).endChart 0).toFun (s, if b then 1 else 0))) :=
  outputCapPlanes_trace (Rh) (selectedEndModel M 0) γ hstart hsL b

/-- **Orientation-compatible output cap paths exist for the literal end planes** (from the upper to
the lower plane). -/
theorem selectedOutputCapPath_exists (M : SelectedLocalModel G φ a hn X d₀ x z u)
    {ι : Type} [Fintype ι] [Nonempty ι]
    (hι : Fintype.card ι = finrank ℝ (selectedEndModel M 0).c.upperPlane)
    (o₀ : Orientation ℝ (selectedEndModel M 0).c.upperPlane ι)
    (o₁ : Orientation ℝ (selectedEndModel M 0).c.lowerPlane ι) :
    ∃ γ : CapPath (selectedEndModel M 0).c.form (selectedEndModel M 0).c.complexStructure
        (selectedEndModel M 0).c.upperPlane (selectedEndModel M 0).c.lowerPlane,
      Orientation.map ι γ.endMap o₀ = o₁ :=
  CapPath.exists_map_orientation (selectedEndModel M 0).c.compatible
    (selectedEndModel M 0).c.upperLagrangian (selectedEndModel M 0).c.lowerLagrangian
    (selectedEndModel M 0).c.transverse.symm hι o₀ o₁

/-- **Orientation-compatible input cap paths for oriented bases of the literal end planes**,
including the zero-dimensional case (empty index type): for every pair of bases of the lower and
upper planes of the selected end model there is a cap path whose end map matches their
orientations. The cap-degree node instantiates `b₀`, `b₁` with the brane bases transported by the
chart differential (`JainFirst.Floer.V4.adaptedChart_frame_tangent`). -/
theorem selectedInputCapPath_exists_basis (M : SelectedLocalModel G φ a hn X d₀ x z u)
    (i : Fin (n + 1)) {ι : Type} [Fintype ι] [DecidableEq ι]
    (b₀ : Basis ι ℝ (selectedEndModel M i).c.lowerPlane)
    (b₁ : Basis ι ℝ (selectedEndModel M i).c.upperPlane) :
    ∃ γ : CapPath (selectedEndModel M i).c.form (selectedEndModel M i).c.complexStructure
        (selectedEndModel M i).c.lowerPlane (selectedEndModel M i).c.upperPlane,
      Orientation.map ι γ.endMap b₀.orientation = b₁.orientation :=
  CapPath.exists_map_basis_orientation (selectedEndModel M i).c.compatible
    (selectedEndModel M i).c.lowerLagrangian (selectedEndModel M i).c.upperLagrangian
    (selectedEndModel M i).c.transverse b₀ b₁

/-- **Orientation-compatible output cap paths for oriented bases of the literal end planes**
(reversed convention: from the upper to the lower plane), including the zero-dimensional case. -/
theorem selectedOutputCapPath_exists_basis (M : SelectedLocalModel G φ a hn X d₀ x z u)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (b₀ : Basis ι ℝ (selectedEndModel M 0).c.upperPlane)
    (b₁ : Basis ι ℝ (selectedEndModel M 0).c.lowerPlane) :
    ∃ γ : CapPath (selectedEndModel M 0).c.form (selectedEndModel M 0).c.complexStructure
        (selectedEndModel M 0).c.upperPlane (selectedEndModel M 0).c.lowerPlane,
      Orientation.map ι γ.endMap b₀.orientation = b₁.orientation :=
  CapPath.exists_map_basis_orientation (selectedEndModel M 0).c.compatible
    (selectedEndModel M 0).c.upperLagrangian (selectedEndModel M 0).c.lowerLagrangian
    (selectedEndModel M 0).c.transverse.symm b₀ b₁

end JainFirst.Unconditional.Polygon.Caps
