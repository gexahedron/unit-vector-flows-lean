module

public import JainFirst.Unconditional.Polygon.Caps.SelectedCaps
public import JainFirst.Floer.V4.PairExistence.RoundGraphHeightChordSign
public import JainFirst.Floer.V4.PairExistence.StationaryAdaptedCharts
public import JainFirst.Floer.V4.PairExistence.GraphLagrangians
public import JainFirst.Unconditional.Polygon.Centre.SelectedEndModels
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.PairExistence.RoundGraphHeightChordDegree

/-!
# Orientation-compatible cap paths for the transported brane orientations

(Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11g, (11.39), Lemma 11.11; the brane
orientations of §12a.)

At an end of the selected centre, Lemma 2 of C3 (`selectedEndModel_spec`) supplies a chart `ψ` centred
at the initial point `p = g(0)` of the end chord `g` (a chord of `stripDataAtEnd Base X i`) which
straightens the lower brane `L_lower` to the constant lower plane `Λ₀` of the end model and the moved
upper brane `φ_{0,1}⁻¹ L_upper` to the constant upper plane `Λ₁`. The chord degree of the selected
geometry (`roundGraphHeightChordGeometricDegree`) is the oriented intersection sign of the two brane
frames at `p`: the oriented lower brane tangent `dι_lower` and the oriented reverse-flowed upper brane
tangent `d(φ_{1,0} ∘ ι_upper)`, both on the reference pair `roundGraphHeightPairData` (same Hamiltonian).

This module constructs the two transports of the oriented brane tangent spaces onto the model end
planes, as the restriction of the chart differential `dψ_p` (`partialChartFrame`):

* `braneLowerTransport : T_{a₀} L_lower ≃ₗ Λ₀`, `(braneLowerTransport v : V) = dψ_p (dι_lower v)`;
* `braneUpperTransport : T_{b₁} L_upper ≃ₗ Λ₁`, `(braneUpperTransport v : V) = dψ_p (d(φ_{1,0} ∘ ι_upper) v)`;

with `a₀`, `b₁` the exact preimage parameters used by the degree, and proves

* `chartFrame_comp_lowerFrame`, `chartFrame_comp_upperFrame`: the two frames of the degree's pairing
  determinant, pushed by `dψ_p`, are exactly the transported positive bases (the form in which
  `cap-degree` reads the degree);
* `exists_inputCapPath_braneOrientation` / `exists_outputCapPath_braneOrientation`: there is a cap path
  whose end map carries the transported orientation of `L_lower` to that of `L_upper` (input,
  `Λ₀ → Λ₁`), resp. that of `L_upper` to that of `L_lower` (output, reversed path `Λ₁ → Λ₀`), for every
  chart and chord with these plane identifications;
* the literal instances `selectedInputCap_braneOrientation`, `selectedOutputCap_braneOrientation` at the
  chart and chord chosen in `selectedEndModel_spec`, including the empty dart set (the degree is then
  `0` and no positive basis exists; the clause is then vacuous and a cap path still exists).
-/

public noncomputable section

open Filter Function Manifold Module Set TauCeti
open scoped ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Capping

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "Iₛ" => sphereProductModel Dt
local notation "Pt" => (Dt → UnitSphere)
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "σ" => sphereProductForm_isSymplectic Dt
local notation "ι" => Fin (Fintype.card Dt)
local notation "Br" k:max => graphBranes G φ (V2.decoration k)

/-- The three graph brane models (vertex: a product of `𝓘`, edge: `sphereProductModel E`, torus:
a product of `𝓡 1`) have no boundary. -/
theorem graphBranes_model_boundaryless (k : V2.Label) : (graphBranes G φ k).model.Boundaryless := by
  cases k <;> dsimp [graphBranes] <;> infer_instance

section Transport

variable {Xl Xu : Option V2.Label}
  (pair : StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E)))
  (hH : pair.hamiltonian = (roundGraphHeightPairData G φ Xl Xu).hamiltonian)
  (g : HamiltonianChord pair (V2.decoratedLabels G Xl) (V2.decoratedLabels G Xu))
  (ψ : PartialDiffeomorph (sphereProductModel (Dart E)) 𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2))
    (Dart E → UnitSphere) (Dart E → EuclideanSpace ℝ (Fin 2)) ∞)
  (hg : g.val chordStart ∈ ψ.source)
  {Q₀ Q₁ : Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}


/-- The exact lower brane parameter of the end chord used by the degree. -/
abbrev braneLowerParam : (Br Xl).carrier := roundGraphHeightChordLowerParam G φ Xl Xu (roundGraphHeightChordOfSameHamiltonian G φ Xl Xu pair hH g)

/-- The exact upper brane parameter of the end chord used by the degree. -/
abbrev braneUpperParam : (Br Xu).carrier := roundGraphHeightChordUpperParam G φ Xl Xu (roundGraphHeightChordOfSameHamiltonian G φ Xl Xu pair hH g)

variable (Xl Xu) in
/-- The moved upper embedding `φ_{1,0} ∘ ι_upper` of the degree. -/
abbrev braneUpperMoved : (Br Xu).carrier → Pt := chordFlow (roundGraphHeightPairData G φ Xl Xu) 1 0 ∘ (Br Xu).embedding

theorem braneLowerParam_image :
    (Br Xl).embedding (braneLowerParam G φ pair hH g) = g.val chordStart :=
  roundGraphHeightChordLowerParam_image G φ Xl Xu (roundGraphHeightChordOfSameHamiltonian G φ Xl Xu pair hH g)

theorem braneUpperParam_image :
    braneUpperMoved G φ Xl Xu (braneUpperParam G φ pair hH g) = g.val chordStart :=
  roundGraphHeightChordUpperParam_untwisted_image G φ Xl Xu (roundGraphHeightChordOfSameHamiltonian G φ Xl Xu pair hH g)

private theorem partialChartFrame_congr {x y : Pt} (hx : x ∈ ψ.source) (hy : y ∈ ψ.source)
    (h : x = y) : (partialChartFrame ψ x hx : Fibre ≃L[ℝ] Fibre) = partialChartFrame ψ y hy := by
  subst y
  rfl

/-- The chart differential at `p` composed with the lower brane differential. -/
@[expose] def braneLowerDiff : TangentSpace (Br Xl).model (braneLowerParam G φ pair hH g) →ₗ[ℝ] Fibre :=
  (partialChartFrame ψ (g.val chordStart) hg).toLinearMap ∘ₗ
    (tangentSpaceCast Iₛ ((Br Xl).embedding (braneLowerParam G φ pair hH g))
      (g.val chordStart)).toLinearMap ∘ₗ
    (mfderiv (Br Xl).model Iₛ (Br Xl).embedding (braneLowerParam G φ pair hH g)).toLinearMap

/-- The chart differential at `p` composed with the moved upper brane differential. -/
@[expose] def braneUpperDiff : TangentSpace (Br Xu).model (braneUpperParam G φ pair hH g) →ₗ[ℝ] Fibre :=
  (partialChartFrame ψ (g.val chordStart) hg).toLinearMap ∘ₗ
    (tangentSpaceCast Iₛ (braneUpperMoved G φ Xl Xu (braneUpperParam G φ pair hH g))
      (g.val chordStart)).toLinearMap ∘ₗ
    (mfderiv (Br Xu).model Iₛ (braneUpperMoved G φ Xl Xu) (braneUpperParam G φ pair hH g)).toLinearMap

theorem braneLowerDiff_injective : Injective (braneLowerDiff G φ pair hH g ψ hg) := by
  have hB := JainFirst.Floer.V4.graphBranes_valid G φ (V2.decoration Xl)
  let : IsManifold (Br Xl).model ∞ (Br Xl).carrier := hB.1
  have hm := hB.2.1.isImmersion.mfderiv_injective (by simp) (braneLowerParam G φ pair hH g)
  exact (partialChartFrame ψ (g.val chordStart) hg).injective.comp
    ((tangentSpaceCast Iₛ _ (g.val chordStart)).injective.comp hm)

theorem braneUpperDiff_injective : Injective (braneUpperDiff G φ pair hH g ψ hg) := by
  have hB := JainFirst.Floer.V4.graphBranes_valid G φ (V2.decoration Xu)
  let : IsManifold (Br Xu).model ∞ (Br Xu).carrier := hB.1
  have hU := chordFlowReverse_lagrangianEmbedding (roundGraphHeightPairData G φ Xl Xu) σ hB.2.1 1
  have hm := hU.isImmersion.mfderiv_injective (by simp) (braneUpperParam G φ pair hH g)
  exact (partialChartFrame ψ (g.val chordStart) hg).injective.comp
    ((tangentSpaceCast Iₛ _ (g.val chordStart)).injective.comp hm)

/-- **The lower brane tangent, transported by the chart differential, is the model lower plane.** -/
theorem range_braneLowerDiff
    (h₀ : ψ.toOpenPartialHomeomorph.IsImage (V2.decoratedLabels G Xl) Q₀) :
    LinearMap.range (braneLowerDiff G φ pair hH g ψ hg) = Q₀ := by
  have hB := JainFirst.Floer.V4.graphBranes_valid G φ (V2.decoration Xl)
  let : IsManifold (Br Xl).model ∞ (Br Xl).carrier := hB.1
  let : (Br Xl).model.Boundaryless := graphBranes_model_boundaryless G φ _
  have himg := braneLowerParam_image G φ pair hH g
  have ha : (Br Xl).embedding (braneLowerParam G φ pair hH g) ∈ ψ.source := himg ▸ hg
  have hP : ψ.toOpenPartialHomeomorph.IsImage (range (Br Xl).embedding) Q₀ := by
    change ψ.toOpenPartialHomeomorph.IsImage (Br Xl).support Q₀
    rw [show (Br Xl).support = V2.decoratedLabels G Xl from graphBranes_support G φ (V2.decoration Xl)]
    exact h₀
  have h := adaptedChart_frame_tangent hB.2.1.isSmoothEmbedding ha hP
  rw [partialChartFrame_congr ψ ha hg himg] at h
  rw [← h, braneLowerDiff, LinearMap.range_comp, LinearMap.range_comp]
  congr 1
  have hc : (tangentSpaceCast Iₛ ((Br Xl).embedding (braneLowerParam G φ pair hH g))
      (g.val chordStart)).toLinearMap = LinearMap.id := by
    ext v
    rfl
  rw [hc, Submodule.map_id]

/-- **The moved upper brane tangent, transported by the chart differential, is the model upper
plane.** -/
theorem range_braneUpperDiff
    (h₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow pair 0 1 ⁻¹' V2.decoratedLabels G Xu) Q₁) :
    LinearMap.range (braneUpperDiff G φ pair hH g ψ hg) = Q₁ := by
  have hB := JainFirst.Floer.V4.graphBranes_valid G φ (V2.decoration Xu)
  let : IsManifold (Br Xu).model ∞ (Br Xu).carrier := hB.1
  let : (Br Xu).model.Boundaryless := graphBranes_model_boundaryless G φ _
  have hU := chordFlowReverse_lagrangianEmbedding (roundGraphHeightPairData G φ Xl Xu) σ hB.2.1 1
  have himg := braneUpperParam_image G φ pair hH g
  have ha : braneUpperMoved G φ Xl Xu (braneUpperParam G φ pair hH g) ∈ ψ.source := himg ▸ hg
  have hF : chordFlow pair 0 1 = chordFlow (roundGraphHeightPairData G φ Xl Xu) 0 1 :=
    funext (Centre.chordFlow_congr_hamiltonian' pair (roundGraphHeightPairData G φ Xl Xu) hH 0 1)
  have hP : ψ.toOpenPartialHomeomorph.IsImage (range (braneUpperMoved G φ Xl Xu)) Q₁ := by
    rw [chordFlowReverse_range (roundGraphHeightPairData G φ Xl Xu) σ (Br Xu).embedding]
    change ψ.toOpenPartialHomeomorph.IsImage (chordFlow (roundGraphHeightPairData G φ Xl Xu) 0 1 ⁻¹' (Br Xu).support) Q₁
    rw [show (Br Xu).support = V2.decoratedLabels G Xu from graphBranes_support G φ (V2.decoration Xu),
      ← hF]
    exact h₁
  have h := adaptedChart_frame_tangent hU.isSmoothEmbedding ha hP
  rw [partialChartFrame_congr ψ ha hg himg] at h
  rw [← h, braneUpperDiff, LinearMap.range_comp, LinearMap.range_comp]
  congr 1
  have hc : (tangentSpaceCast Iₛ (braneUpperMoved G φ Xl Xu (braneUpperParam G φ pair hH g))
      (g.val chordStart)).toLinearMap = LinearMap.id := by
    ext v
    rfl
  rw [hc, Submodule.map_id]

/-- **The lower transport** `T₀ : T_{a₀} L_lower ≃ₗ Λ₀`, the chart differential `dψ_p ∘ dι_lower`
corestricted to its range `Λ₀`. -/
@[expose] def braneLowerTransport
    (h₀ : ψ.toOpenPartialHomeomorph.IsImage (V2.decoratedLabels G Xl) Q₀) :
    TangentSpace (Br Xl).model (braneLowerParam G φ pair hH g) ≃ₗ[ℝ] Q₀ :=
  (LinearEquiv.ofInjective _ (braneLowerDiff_injective G φ pair hH g ψ hg)).trans
    (LinearEquiv.ofEq _ _ (range_braneLowerDiff G φ pair hH g ψ hg h₀))

/-- **The upper transport** `T₁ : T_{b₁} L_upper ≃ₗ Λ₁`, the chart differential
`dψ_p ∘ d(φ_{1,0} ∘ ι_upper)` corestricted to its range `Λ₁`. -/
@[expose] def braneUpperTransport
    (h₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow pair 0 1 ⁻¹' V2.decoratedLabels G Xu) Q₁) :
    TangentSpace (Br Xu).model (braneUpperParam G φ pair hH g) ≃ₗ[ℝ] Q₁ :=
  (LinearEquiv.ofInjective _ (braneUpperDiff_injective G φ pair hH g ψ hg)).trans
    (LinearEquiv.ofEq _ _ (range_braneUpperDiff G φ pair hH g ψ hg h₁))

/-- The defining property of the lower transport: the chart differential of the lower brane. -/
theorem braneLowerTransport_apply
    (h₀ : ψ.toOpenPartialHomeomorph.IsImage (V2.decoratedLabels G Xl) Q₀)
    (v : TangentSpace (Br Xl).model (braneLowerParam G φ pair hH g)) :
    (braneLowerTransport G φ pair hH g ψ hg h₀ v : Fibre) =
      partialChartFrame ψ (g.val chordStart) hg
        (mfderiv (Br Xl).model Iₛ (Br Xl).embedding (braneLowerParam G φ pair hH g) v) :=
  rfl

/-- The defining property of the upper transport: the chart differential of the moved upper brane. -/
theorem braneUpperTransport_apply
    (h₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow pair 0 1 ⁻¹' V2.decoratedLabels G Xu) Q₁)
    (v : TangentSpace (Br Xu).model (braneUpperParam G φ pair hH g)) :
    (braneUpperTransport G φ pair hH g ψ hg h₁ v : Fibre) =
      partialChartFrame ψ (g.val chordStart) hg
        (mfderiv (Br Xu).model Iₛ (braneUpperMoved G φ Xl Xu) (braneUpperParam G φ pair hH g) v) :=
  rfl

/-- **The degree's lower frame in the chart** is the transported positive lower basis: `dψ_p` applied
to `roundGraphHeightChordLowerFrame` (the first frame of the pairing determinant defining the chord
degree) equals `Λ₀.subtype ∘ T₀ ∘ (positive basis)`. -/
theorem chartFrame_comp_lowerFrame [Nonempty Dt]
    (h₀ : ψ.toOpenPartialHomeomorph.IsImage (V2.decoratedLabels G Xl) Q₀) :
    (partialChartFrame ψ (g.val chordStart) hg).toLinearMap ∘ₗ
        roundGraphHeightChordLowerFrame G φ Xl Xu (roundGraphHeightChordOfSameHamiltonian G φ Xl Xu pair hH g) =
      Q₀.subtype ∘ₗ (braneLowerTransport G φ pair hH g ψ hg h₀).toLinearMap ∘ₗ
        (graphBraneChordPositiveBasis G φ (V2.decoration Xl)
          (braneLowerParam G φ pair hH g)).equivFun.symm.toLinearMap :=
  LinearMap.ext fun _ ↦ rfl

/-- **The degree's upper frame in the chart** is the transported positive upper basis. -/
theorem chartFrame_comp_upperFrame [Nonempty Dt]
    (h₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow pair 0 1 ⁻¹' V2.decoratedLabels G Xu) Q₁) :
    (partialChartFrame ψ (g.val chordStart) hg).toLinearMap ∘ₗ
        roundGraphHeightChordUpperFrame G φ Xl Xu (roundGraphHeightChordOfSameHamiltonian G φ Xl Xu pair hH g) =
      Q₁.subtype ∘ₗ (braneUpperTransport G φ pair hH g ψ hg h₁).toLinearMap ∘ₗ
        (graphBraneChordPositiveBasis G φ (V2.decoration Xu)
          (braneUpperParam G φ pair hH g)).equivFun.symm.toLinearMap :=
  LinearMap.ext fun _ ↦ rfl

/-- The transported positive lower basis of `Λ₀`. -/
abbrev braneLowerBasis [Nonempty Dt]
    (h₀ : ψ.toOpenPartialHomeomorph.IsImage (V2.decoratedLabels G Xl) Q₀) : Basis ι ℝ Q₀ :=
  (graphBraneChordPositiveBasis G φ (V2.decoration Xl) (braneLowerParam G φ pair hH g)).map
    (braneLowerTransport G φ pair hH g ψ hg h₀)

/-- The transported positive upper basis of `Λ₁`. -/
abbrev braneUpperBasis [Nonempty Dt]
    (h₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow pair 0 1 ⁻¹' V2.decoratedLabels G Xu) Q₁) :
    Basis ι ℝ Q₁ :=
  (graphBraneChordPositiveBasis G φ (V2.decoration Xu) (braneUpperParam G φ pair hH g)).map
    (braneUpperTransport G φ pair hH g ψ hg h₁)

/-- **Input caps: a cap path carrying the transported lower brane orientation to the transported
upper brane orientation** exists, for every transverse model whose end planes are the chart images
of the two branes. With `Dt` empty the orientation clause is vacuous (there is no positive basis and
the degree is `0`), and a cap path exists. -/
theorem exists_inputCapPath_braneOrientation (c : StripTransverseModel Fibre)
    (h₀ : ψ.toOpenPartialHomeomorph.IsImage (V2.decoratedLabels G Xl) c.lowerPlane)
    (h₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow pair 0 1 ⁻¹' V2.decoratedLabels G Xu)
      c.upperPlane) :
    ∃ γ : CapPath c.form c.complexStructure c.lowerPlane c.upperPlane,
      ∀ [Nonempty Dt], Orientation.map ι γ.endMap
          (braneLowerBasis G φ pair hH g ψ hg h₀).orientation =
        (braneUpperBasis G φ pair hH g ψ hg h₁).orientation := by
  classical
  rcases isEmpty_or_nonempty Dt with hD | hD
  · obtain ⟨γ⟩ := CapPath.nonempty c.compatible c.lowerLagrangian c.upperLagrangian c.transverse
    exact ⟨γ, fun {h} ↦ (not_isEmpty_of_nonempty Dt hD).elim⟩
  · obtain ⟨γ, hγ⟩ := CapPath.exists_map_basis_orientation c.compatible c.lowerLagrangian
      c.upperLagrangian c.transverse (braneLowerBasis G φ pair hH g ψ hg h₀)
      (braneUpperBasis G φ pair hH g ψ hg h₁)
    refine ⟨γ, fun {h} ↦ ?_⟩
    convert hγ using 3

/-- **Negative control:** the orientation clause is a genuine constraint. For nonempty `Dt` there is
also a cap path between the same planes whose end map carries the transported lower orientation to
the OPPOSITE of the transported upper orientation. -/
theorem exists_inputCapPath_not_braneOrientation [Nonempty Dt] (c : StripTransverseModel Fibre)
    (h₀ : ψ.toOpenPartialHomeomorph.IsImage (V2.decoratedLabels G Xl) c.lowerPlane)
    (h₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow pair 0 1 ⁻¹' V2.decoratedLabels G Xu)
      c.upperPlane) :
    ∃ γ : CapPath c.form c.complexStructure c.lowerPlane c.upperPlane,
      Orientation.map ι γ.endMap (braneLowerBasis G φ pair hH g ψ hg h₀).orientation ≠
        (braneUpperBasis G φ pair hH g ψ hg h₁).orientation := by
  classical
  have : Nonempty ι := ⟨⟨0, Fintype.card_pos⟩⟩
  obtain ⟨γ, hγ⟩ := CapPath.exists_map_orientation c.compatible c.lowerLagrangian c.upperLagrangian
    c.transverse (Module.finrank_eq_card_basis (braneLowerBasis G φ pair hH g ψ hg h₀)).symm
    (braneLowerBasis G φ pair hH g ψ hg h₀).orientation
    (-(braneUpperBasis G φ pair hH g ψ hg h₁).orientation)
  refine ⟨γ, ?_⟩
  rw [hγ]
  exact (Module.Ray.ne_neg_self _).symm

/-- **Output caps: a reversed cap path carrying the transported upper brane orientation to the
transported lower brane orientation** exists (path from `Λ₁` to `Λ₀`). -/
theorem exists_outputCapPath_braneOrientation (c : StripTransverseModel Fibre)
    (h₀ : ψ.toOpenPartialHomeomorph.IsImage (V2.decoratedLabels G Xl) c.lowerPlane)
    (h₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow pair 0 1 ⁻¹' V2.decoratedLabels G Xu)
      c.upperPlane) :
    ∃ γ : CapPath c.form c.complexStructure c.upperPlane c.lowerPlane,
      ∀ [Nonempty Dt], Orientation.map ι γ.endMap
          (braneUpperBasis G φ pair hH g ψ hg h₁).orientation =
        (braneLowerBasis G φ pair hH g ψ hg h₀).orientation := by
  classical
  rcases isEmpty_or_nonempty Dt with hD | hD
  · obtain ⟨γ⟩ := CapPath.nonempty c.compatible c.upperLagrangian c.lowerLagrangian
      c.transverse.symm
    exact ⟨γ, fun {h} ↦ (not_isEmpty_of_nonempty Dt hD).elim⟩
  · obtain ⟨γ, hγ⟩ := CapPath.exists_map_basis_orientation c.compatible c.upperLagrangian
      c.lowerLagrangian c.transverse.symm (braneUpperBasis G φ pair hH g ψ hg h₁)
      (braneLowerBasis G φ pair hH g ψ hg h₀)
    refine ⟨γ, fun {h} ↦ ?_⟩
    convert hγ using 3

end Transport

section Selected

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "J₀" => potentialProductStructure Dt
local notation "P⋆" => selectedPair G φ
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt

variable {G φ}
variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)
local notation "XL" i:max => Fin.cases (X 0) (fun k ↦ X (Fin.castSucc k)) i
local notation "XU" i:max => Fin.cases (X (Fin.last n)) (fun k ↦ X (Fin.succ k)) i

variable (X) in
/-- The strip datum at an end of the selected geometry has the reference height Hamiltonian of its
two labels (`selectedPair_hamiltonian`). -/
theorem selectedStripDataAtEnd_hamiltonian (i : Fin (n + 1)) :
    (FloerGeometry.stripDataAtEnd (Base) X i).hamiltonian =
      (roundGraphHeightPairData G φ (XL i) (XU i)).hamiltonian := by
  have hPairEq : FloerGeometry.stripDataAtEnd (Base) X i = selectedPair G φ (XL i) (XU i) := by
    unfold FloerGeometry.stripDataAtEnd
    rw [blockFloerGeometry_pairData]
    cases i using Fin.cases <;> rfl
  rw [hPairEq]
  exact selectedPair_hamiltonian G φ _ _

/-- **The end chart of Lemma 2** at end `i`: the chart `ψ` chosen in `selectedEndModel_spec`. -/
@[expose] def selectedEndChart (M : SelectedLocalModel G φ a hn X d₀ x z u) (i : Fin (n + 1)) :
    PartialDiffeomorph (sphereProductModel Dt) 𝓘(ℝ, Fibre) (Dt → UnitSphere) Fibre ∞ :=
  Classical.choose ((selectedEndModel_spec M).2.1 i)

/-- **The end chord of Lemma 2** at end `i`: the chord `g` chosen in `selectedEndModel_spec`. -/
@[expose] def selectedEndChord (M : SelectedLocalModel G φ a hn X d₀ x z u) (i : Fin (n + 1)) :
    HamiltonianChord (FloerGeometry.stripDataAtEnd (Base) X i) (V2.decoratedLabels G (XL i))
      (V2.decoratedLabels G (XU i)) :=
  Classical.choose (Classical.choose_spec ((selectedEndModel_spec M).2.1 i))

/-- The clauses of Lemma 2 for the selected end chart and chord: centred at the chord's initial
point, straightening the lower brane to `Λ₀` and the moved upper brane to `Λ₁`, pushing `J₀` to the
model structure, and carrying the end symbol. -/
theorem selectedEndChord_spec (M : SelectedLocalModel G φ a hn X d₀ x z u) (i : Fin (n + 1)) :
    (selectedEndChord M i).val chordStart ∈ (selectedEndChart M i).source ∧
      selectedEndChart M i ((selectedEndChord M i).val chordStart) = 0 ∧
      (selectedEndChart M i).toOpenPartialHomeomorph.IsImage (V2.decoratedLabels G (XL i))
        (selectedEndModel M i).c.lowerPlane ∧
      (selectedEndChart M i).toOpenPartialHomeomorph.IsImage
        (chordFlow (FloerGeometry.stripDataAtEnd (Base) X i) 0 1 ⁻¹' V2.decoratedLabels G (XU i))
        (selectedEndModel M i).c.upperPlane ∧
      (J₀).chartPushforward (selectedEndChart M i).toOpenPartialHomeomorph 0 =
        (selectedEndModel M i).c.principal 0 ∧
      (selectedEndModel M i).sym = stripEndChartJetSymbol (J₀) (selectedEndChart M i)
        (chordFlowRawEnd (FloerGeometry.stripDataAtEnd (Base) X i)
          (u.toFun ∘ ((FloerGeometry.polygonData (Base) n X d₀.val).endChart i).toFun)) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, -⟩ :=
    Classical.choose_spec (Classical.choose_spec ((selectedEndModel_spec M).2.1 i))
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

/-- **Node `input-cap`, orientation clause.** For every end `i` of the selected centre there is a
cap path from the lower to the upper end plane of the selected end model whose end map carries the
positive orientation of the lower brane at the end chord, transported by the chart differential
(`braneLowerTransport`), to the positive orientation of the moved upper brane, transported likewise
(`braneUpperTransport`). These are the two frames of the degree's pairing determinant read in the
chart (`chartFrame_comp_lowerFrame`, `chartFrame_comp_upperFrame`). For `Dart E` empty the clause is
vacuous and a cap path exists. -/
theorem selectedInputCap_braneOrientation (M : SelectedLocalModel G φ a hn X d₀ x z u)
    (i : Fin (n + 1)) :
    ∃ γ : CapPath (selectedEndModel M i).c.form (selectedEndModel M i).c.complexStructure
        (selectedEndModel M i).c.lowerPlane (selectedEndModel M i).c.upperPlane,
      ∀ [Nonempty Dt], Orientation.map ι γ.endMap
          (braneLowerBasis G φ (FloerGeometry.stripDataAtEnd (Base) X i)
            (selectedStripDataAtEnd_hamiltonian X i) (selectedEndChord M i) (selectedEndChart M i)
            (selectedEndChord_spec M i).1 (selectedEndChord_spec M i).2.2.1).orientation =
        (braneUpperBasis G φ (FloerGeometry.stripDataAtEnd (Base) X i)
            (selectedStripDataAtEnd_hamiltonian X i) (selectedEndChord M i) (selectedEndChart M i)
            (selectedEndChord_spec M i).1 (selectedEndChord_spec M i).2.2.2.1).orientation :=
  exists_inputCapPath_braneOrientation G φ _ _ _ _ _ (selectedEndModel M i).c _ _

/-- **Node `output-cap`, orientation clause.** At the output end `0` there is a reversed cap path
(from the upper to the lower end plane) whose end map carries the transported positive orientation
of the moved upper brane to the transported positive orientation of the lower brane. -/
theorem selectedOutputCap_braneOrientation (M : SelectedLocalModel G φ a hn X d₀ x z u) :
    ∃ γ : CapPath (selectedEndModel M 0).c.form (selectedEndModel M 0).c.complexStructure
        (selectedEndModel M 0).c.upperPlane (selectedEndModel M 0).c.lowerPlane,
      ∀ [Nonempty Dt], Orientation.map ι γ.endMap
          (braneUpperBasis G φ (FloerGeometry.stripDataAtEnd (Base) X 0)
            (selectedStripDataAtEnd_hamiltonian X 0) (selectedEndChord M 0) (selectedEndChart M 0)
            (selectedEndChord_spec M 0).1 (selectedEndChord_spec M 0).2.2.2.1).orientation =
        (braneLowerBasis G φ (FloerGeometry.stripDataAtEnd (Base) X 0)
            (selectedStripDataAtEnd_hamiltonian X 0) (selectedEndChord M 0) (selectedEndChart M 0)
            (selectedEndChord_spec M 0).1 (selectedEndChord_spec M 0).2.2.1).orientation :=
  exists_outputCapPath_braneOrientation G φ _ _ _ _ _ (selectedEndModel M 0).c _ _

end Selected

end JainFirst.Unconditional.Polygon.Caps
