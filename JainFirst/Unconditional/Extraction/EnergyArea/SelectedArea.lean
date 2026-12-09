module

public import JainFirst.Unconditional.Extraction.EnergyArea.AreaFamily
public import JainFirst.Unconditional.Extraction.EnergyArea.LabelCharts
public import JainFirst.Unconditional.Extraction.EnergyArea.Assembly
public import JainFirst.Floer.V4.PairExistence.GraphLagrangians
public import JainFirst.Unconditional.Polygon.Spec.SelectedPair

/-!
# The symplectic area of the selected labelled classes and the node acceptance statement

The four decorated labels `V2.decoratedLabels G` (vertex trines, edge antidiagonals, the torus
twice) are the supports of the brane presentations `graphBranes G φ`. Pulling the carrier atlases
back to these supports (`LabelCharts.lean`) makes each label a smooth manifold whose inclusion is
smooth and Lagrangian (`Floer.V4.graphBranes_valid`). The labelled area evaluation with the
smooth-chain normalization (`AreaFamily.lean`) then gives `selectedArea G φ`, the symplectic area
of the relative classes of the selected geometry: the area term of Seidel, *Fukaya Categories and
Picard–Lefschetz Theory*, §8g (8.12), and the area agreed for `Extraction.EnergyAreaBound`
(gate3 `FACES.md` §6; it resolves the missing label structures of final_wrapper item O2).

`EnergyAreaAcceptance G φ` is the exact acceptance statement of the blueprint node
`energy-area-bound`: the fixed-arity energy bound for every seed parameter of the selected
geometry, and for its literal source pullback (the geometry read by the endpoint). It is reduced
here to the two analytic inputs of `Assembly.lean` on the selected geometry
(`energyAreaAcceptance_of_identity`); those inputs are not proved here.
-/

public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.Extraction.EnergyArea

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open JainFirst.Floer JainFirst.NativeInterface.V2

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Fₛ" => sphereProductForm (Dart E)
local notation "hσ" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))

/-- The brane presentation of a decorated label. -/
abbrev labelBrane (X : Option V2.Label) : BraneData Iₛ Mₛ :=
  graphBranes G φ (V2.decoration X)

theorem labelBrane_range (X : Option V2.Label) :
    range (labelBrane G φ X).embedding = V2.decoratedLabels G X :=
  graphBranes_support G φ (V2.decoration X)

theorem labelBrane_isEmbedding (X : Option V2.Label) :
    Topology.IsEmbedding (labelBrane G φ X).embedding :=
  (graphBranes_embedded G φ (V2.decoration X)).2.1

/-- The pulled-back atlas on each actual decorated label. -/
@[instance_reducible] def labelCharts (X : Option V2.Label) :
    ChartedSpace (labelBrane G φ X).chartSpace (V2.decoratedLabels G X) :=
  supportCharts (labelBrane G φ X) (labelBrane_range G φ X) (labelBrane_isEmbedding G φ X)

theorem labelCharts_isManifold (X : Option V2.Label) :
    letI := labelCharts G φ X
    IsManifold (labelBrane G φ X).model ∞ (V2.decoratedLabels G X) := by
  have := (Floer.V4.graphBranes_valid G φ (V2.decoration X)).1
  exact support_isManifold _ _ _

include φ in
theorem label_sigmaCompact (X : Option V2.Label) : SigmaCompactSpace (V2.decoratedLabels G X) :=
  support_sigmaCompact (by
    rw [← labelBrane_range G φ X]
    exact (graphBranes_embedded G φ (V2.decoration X)).2.2)

theorem contMDiff_label_val (X : Option V2.Label) :
    letI := labelCharts G φ X
    ContMDiff (labelBrane G φ X).model Iₛ ∞ (Subtype.val : V2.decoratedLabels G X → Mₛ) := by
  have := (Floer.V4.graphBranes_valid G φ (V2.decoration X)).1
  exact contMDiff_support_val _ _ _ (graphBranes_embedded G φ (V2.decoration X)).1

private theorem mpullback_brane_eq_zero (X : Option V2.Label) :
    mpullback (labelBrane G φ X).model Iₛ (labelBrane G φ X).embedding (Fₛ).1 = 0 := by
  have hL := (Floer.V4.graphBranes_valid G φ (V2.decoration X)).2.1
  have hiso := SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff.mp
    hL.isLagrangianMap.isIsotropicMap
  funext n
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [mpullback_apply]
  have hv : (fun j ↦ mfderiv (labelBrane G φ X).model Iₛ (labelBrane G φ X).embedding n (v j)) =
      ![mfderiv (labelBrane G φ X).model Iₛ (labelBrane G φ X).embedding n (v 0),
        mfderiv (labelBrane G φ X).model Iₛ (labelBrane G φ X).embedding n (v 1)] := by
    funext j
    fin_cases j <;> rfl
  rw [hv]
  have h := hiso n (v 0) (v 1)
  rw [SmoothBundleForm.eval₂_apply] at h
  exact h

/-- Each actual decorated label is Lagrangian for its pulled-back atlas. -/
theorem mpullback_label_val_eq_zero (X : Option V2.Label) :
    letI := labelCharts G φ X
    mpullback (labelBrane G φ X).model Iₛ (Subtype.val : V2.decoratedLabels G X → Mₛ) (Fₛ).val =
      0 := by
  have := (Floer.V4.graphBranes_valid G φ (V2.decoration X)).1
  exact mpullback_support_val_eq_zero _ _ _ (graphBranes_embedded G φ (V2.decoration X)).1 Fₛ
    (mpullback_brane_eq_zero G φ X)

private theorem sphereProductForm_closed : mextDeriv (Fₛ).val = 0 :=
  (SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic (Dart E)).isClosed

include φ in
/-- **The symplectic area of the selected relative classes**: the labelled area evaluation of
`sphereProductForm (Dart E)` with the smooth-chain normalization, for the label atlases pulled
back from the actual brane presentations. -/
def selectedArea : NativeInterface.RelativeClass (V2.decoratedLabels G) →+ ℝ :=
  letI := labelCharts G φ
  haveI := labelCharts_isManifold G φ
  haveI := label_sigmaCompact G φ
  (areaEvaluationFamily (V2.decoratedLabels G) (fun X ↦ (labelBrane G φ X).model) Fₛ
    sphereProductForm_closed (contMDiff_label_val G φ) (mpullback_label_val_eq_zero G φ)
    ).toAddMonoidHom

local notation "Cₘ" I:max X:max =>
  SSet.chainComplex (smoothSingularSubcomplex I X : SSet) (ModuleCat.of ℤ ℤ)

/-- Normalization of `selectedArea` on smooth ambient two-chains: the symplectic integral. -/
theorem selectedArea_ambient (c : (Cₘ Iₛ Mₛ).X 2) :
    selectedArea G φ (PolygonClass.ofChains (X := TopCat.of Mₛ) (V2.decoratedLabels G)
        ((PolygonClass.smoothChainInclusion (N := Mₛ) Iₛ).f 2 c) 0) =
      (integrationIntCochain (Fₛ).val).hom c := by
  let := labelCharts G φ
  have := labelCharts_isManifold G φ
  have := label_sigmaCompact G φ
  exact areaEvaluationFamily_ambient (V2.decoratedLabels G) (fun X ↦ (labelBrane G φ X).model) Fₛ
    _ _ _ c

/-- Normalization of `selectedArea` on smooth labelled one-chains: no contribution. -/
theorem selectedArea_side (X : Option V2.Label)
    (l : letI := labelCharts G φ X
      (Cₘ (labelBrane G φ X).model (V2.decoratedLabels G X)).X 1) :
    letI := labelCharts G φ X
    selectedArea G φ (PolygonClass.ofChains (X := TopCat.of Mₛ) (V2.decoratedLabels G) 0
        (PolygonClass.side (X := TopCat.of Mₛ) (V2.decoratedLabels G) X 1
          ((PolygonClass.smoothChainInclusion (N := V2.decoratedLabels G X)
            (labelBrane G φ X).model).f 1 l))) = 0 := by
  let := labelCharts G φ
  have := labelCharts_isManifold G φ
  have := label_sigmaCompact G φ
  exact areaEvaluationFamily_side (V2.decoratedLabels G) (fun X ↦ (labelBrane G φ X).model) Fₛ
    _ _ _ X l

local notation "Λ" => V5.Native.HamiltonianSeedParameters

/-- **Acceptance statement of the node `energy-area-bound`.** For every seed parameter of the
selected family: the fixed-arity energy bound `energy ≤ selectedArea (class) + C(n, X, x, z)`,
uniform over all marked domains of each arity, on the selected geometry and on its literal
source pullback (the geometry of `Simplified.WitnessConstruction`). Source: Seidel §8g (8.12)
with the curvature bounded uniformly by consistency (§9i, Lemma 9.5). -/
@[expose] def EnergyAreaAcceptance : Prop :=
  ∀ a : Λ,
    EnergyAreaBound (Polygon.selectedGeometry G φ a) (selectedArea G φ) ∧
      EnergyAreaBound (V2.pullbackGeometry (Polygon.selectedGeometry G φ a)
          (some : V2.Label → Option V2.Label))
        ((selectedArea G φ).comp (V3.pullbackClassMap (some : V2.Label → Option V2.Label)))

/-- The source clause of the acceptance statement follows from the clause on the selected
geometry. -/
theorem energyAreaAcceptance_of_selected
    (h : ∀ a : Λ, EnergyAreaBound (Polygon.selectedGeometry G φ a) (selectedArea G φ)) :
    EnergyAreaAcceptance G φ :=
  fun a ↦ ⟨h a, energyAreaBound_pullback _ _ (h a)⟩

/-- **Reduction of the node to its two analytic inputs** (intermediate result): the uniform
curvature cost and the class energy identity (Seidel (8.12)) on the selected geometry, for every
seed parameter, give the acceptance statement. -/
theorem energyAreaAcceptance_of_identity
    (hR : ∀ a : Λ, UniformCurvatureCost (Polygon.selectedGeometry G φ a))
    (hE : ∀ a : Λ, ClassEnergyIdentity (Polygon.selectedGeometry G φ a) (selectedArea G φ)) :
    EnergyAreaAcceptance G φ :=
  energyAreaAcceptance_of_selected G φ fun a ↦ energyAreaBound_of_identity _ (hR a) (hE a)

end JainFirst.Unconditional.Extraction.EnergyArea
