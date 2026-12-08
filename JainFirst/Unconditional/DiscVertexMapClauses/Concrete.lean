module

public import JainFirst.Unconditional.DiscVertexMapClauses.Main
public import JainFirst.GraphNativeStripConcentration
public import JainFirst.Pairwise.TrineSpatialResidualDomain

/-!
# Disc-vertex map clauses: the embeddings of the retained witnesses

Blueprint action `ordinary-low-dimensional-compactification--disc-vertex-map-clauses`.

The map and smooth clauses (`discVertexClauses`) use the embedding parameter `e` of the first-bubble
witness only through `Topology.IsInducing e`. The retained witnesses named in the record use two
embeddings, both inducing:

* `isInducing_sphereProductInclusion`: `sphereProductInclusion Dt` (stage witnesses, e.g.
  `SelectedDiscAlternative`, base stage included), an isometry
  (`Floer.V4.sphereProductInclusion_isometry`);
* `isInducing_trineSpatialInclusion`: `trineSpatialInclusion = sphereProductInclusion (Fin 3) ∘ toPi`
  (local-S critical disc witness), `toPi` being the homeomorphism
  `TrineReindex.coordinateDiffeomorph.symm`.

`discVertexClauses_sphereProduct` and `discVertexClauses_trine` are the clauses for these two
embeddings, with no hypothesis on the embedding.
-/

@[expose] public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscVertexMapClauses

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction
  JainFirst.Unconditional.DiscWindowData JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The ambient inclusion `sphereProductInclusion Dt` of a finite sphere product (the embedding of
every stage witness, e.g. `SelectedDiscAlternative`, base stage included) is inducing: it is an
isometry (`Floer.V4.sphereProductInclusion_isometry`). -/
theorem isInducing_sphereProductInclusion (Dt : Type) [Fintype Dt] :
    IsInducing (V4.sphereProductInclusion Dt) :=
  (V4.sphereProductInclusion_isometry Dt).isEmbedding.isInducing

/-- The ambient inclusion `trineSpatialInclusion` of the trine target (the embedding of the local-S
critical disc witness `TrineHeightCriticalBoundaryProfile.exists_classifiedPhysicalFirstDisc`) is
inducing: it is the isometric inclusion of `Fin 3 → UnitSphere` after the homeomorphism `toPi`
(`TrineReindex.coordinateDiffeomorph.symm`). -/
theorem isInducing_trineSpatialInclusion :
    IsInducing JainFirst.Pairwise.TrineAmbient.trineSpatialInclusion := by
  have h : (JainFirst.Pairwise.TrineReindex.toPi : TrineProduct → Fin 3 → UnitSphere) =
      ⇑JainFirst.Pairwise.TrineReindex.coordinateDiffeomorph.symm := by
    funext p
    rfl
  have hπ :
      IsInducing (JainFirst.Pairwise.TrineReindex.toPi : TrineProduct → Fin 3 → UnitSphere) := by
    rw [h]
    exact JainFirst.Pairwise.TrineReindex.coordinateDiffeomorph.symm.toHomeomorph.isInducing
  exact (isInducing_sphereProductInclusion (Fin 3)).comp hπ

/-- **The stage witnesses.** `discVertexClauses` for the embedding `sphereProductInclusion Dt` of a
finite sphere product (the embedding of every stage witness, `SelectedDiscAlternative` of the energy
and class actions, base stage included): no hypothesis on the embedding. -/
theorem discVertexClauses_sphereProduct {Dt : Type} [Fintype Dt] {O : Type}
    {form : SmoothTwoForm (sphereProductModel Dt) (Dt → UnitSphere)} {L : O → Set (Dt → UnitSphere)}
    (D : NativeInterface.Geometry (form := form) L)
    (J : O → SmoothAlmostComplexStructure (sphereProductModel Dt) (Dt → UnitSphere)) {a b : O}
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D (![a, b] : Fin 2 → O) d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
    {input output : D.Generators a b}
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b input) output) (c : ℕ → ℝ)
    {upper : Bool} {z₀ : ℂ} {A : ℝ}
    (w : PhysicalFirstBubbleWitness
      (fun m ↦ (unaryConfigurationStrip D a b input output hData (u m)).val.longitudinalShift (c m))
      (V4.sphereProductInclusion Dt) upper z₀ A)
    {d : HolomorphicDisc (sphereProductModel Dt) (if upper then L b else L a)
      ((D.pairData a b).complexStructure.freezeSmooth (if upper then 1 else 0))}
    (hd : w.component = .inr d)
    (bb : ParametrizedBuilding D J) (v : Fin (bb.val.edges + 1)) {l : O}
    {δ : HolomorphicDisc (sphereProductModel Dt) (L l) (J l)} (hv : bb.val.component v = .disc l δ)
    (hδ : δ.val.toFun = d.val.toFun) (hflag : (1 : ℂ) ∈ nodeFlags bb v) :
    AllChartMapConverges (I := sphereProductModel Dt)
      (fun n p ↦ p.elim ((u (w.sub n)).val.2.solution.toFun 0)
        (u (w.sub n)).val.2.solution.toFun)
      ((bb.val.component v).map D J)
      (fun n ↦ boundaryWindowGauge (u (w.sub n)).val.1 (c (w.sub n) + (w.center n).re)
        ((2 * (if upper then 1 else 0 : ℝ) - 1 : ℝ) : ℂ) (Real.pi * w.scale n))
      (buildingLocus D J bb v) ∧
    PuncturedLevels.SmoothClauseAt D J bb v (fun n ↦ (u (w.sub n)).val.2.solution.toFun)
      (fun n ↦ boundaryWindowGauge (u (w.sub n)).val.1 (c (w.sub n) + (w.center n).re)
        ((2 * (if upper then 1 else 0 : ℝ) - 1 : ℝ) : ℂ) (Real.pi * w.scale n)) :=
  discVertexClauses D J hData u c (isInducing_sphereProductInclusion Dt) w hd bb v hv hδ hflag

/-- **The local-S witness.** `discVertexClauses` for the embedding `trineSpatialInclusion` of the
trine target `TrineProduct` (the embedding of the critical disc witness of
`TrineHeightCriticalBoundaryProfile.exists_classifiedPhysicalFirstDisc`): no hypothesis on the
embedding. -/
theorem discVertexClauses_trine {O : Type} {form : SmoothTwoForm triangleModel TrineProduct}
    {L : O → Set TrineProduct}
    (D : NativeInterface.Geometry (form := form) L)
    (J : O → SmoothAlmostComplexStructure triangleModel TrineProduct) {a b : O}
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D (![a, b] : Fin 2 → O) d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
    {input output : D.Generators a b}
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b input) output) (c : ℕ → ℝ)
    {upper : Bool} {z₀ : ℂ} {A : ℝ}
    (w : PhysicalFirstBubbleWitness
      (fun m ↦ (unaryConfigurationStrip D a b input output hData (u m)).val.longitudinalShift (c m))
      (JainFirst.Pairwise.TrineAmbient.trineSpatialInclusion) upper z₀ A)
    {d : HolomorphicDisc triangleModel (if upper then L b else L a)
      ((D.pairData a b).complexStructure.freezeSmooth (if upper then 1 else 0))}
    (hd : w.component = .inr d)
    (bb : ParametrizedBuilding D J) (v : Fin (bb.val.edges + 1)) {l : O}
    {δ : HolomorphicDisc triangleModel (L l) (J l)} (hv : bb.val.component v = .disc l δ)
    (hδ : δ.val.toFun = d.val.toFun) (hflag : (1 : ℂ) ∈ nodeFlags bb v) :
    AllChartMapConverges (I := triangleModel)
      (fun n p ↦ p.elim ((u (w.sub n)).val.2.solution.toFun 0)
        (u (w.sub n)).val.2.solution.toFun)
      ((bb.val.component v).map D J)
      (fun n ↦ boundaryWindowGauge (u (w.sub n)).val.1 (c (w.sub n) + (w.center n).re)
        ((2 * (if upper then 1 else 0 : ℝ) - 1 : ℝ) : ℂ) (Real.pi * w.scale n))
      (buildingLocus D J bb v) ∧
    PuncturedLevels.SmoothClauseAt D J bb v (fun n ↦ (u (w.sub n)).val.2.solution.toFun)
      (fun n ↦ boundaryWindowGauge (u (w.sub n)).val.1 (c (w.sub n) + (w.center n).re)
        ((2 * (if upper then 1 else 0 : ℝ) - 1 : ℝ) : ℂ) (Real.pi * w.scale n)) :=
  discVertexClauses D J hData u c isInducing_trineSpatialInclusion w hd bb v hv hδ hflag

end JainFirst.Unconditional.DiscVertexMapClauses
