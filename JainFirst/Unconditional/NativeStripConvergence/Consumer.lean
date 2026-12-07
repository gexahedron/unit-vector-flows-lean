module

public import JainFirst.Unconditional.NativeStripConvergence.Carriers
public import JainFirst.Unconditional.Gluing.M1Reduction
import all JainFirst.Unconditional.NativeStripConvergence.GaugeData
import all JainFirst.Unconditional.NativeStripConvergence.Mobius
import all JainFirst.Unconditional.NativeStripConvergence.Transfer
import all JainFirst.Unconditional.NativeStripConvergence.HalfPlane
import all JainFirst.Unconditional.NativeStripConvergence.Centres
import all JainFirst.Unconditional.NativeStripConvergence.Main
import all JainFirst.Unconditional.NativeStripConvergence.SphereCharts
import all JainFirst.Unconditional.NativeStripConvergence.Applications
import all JainFirst.Unconditional.NativeStripConvergence.ReparamRelation
import all JainFirst.Unconditional.NativeStripConvergence.ReparamConvergence
import all JainFirst.Unconditional.NativeStripConvergence.Reparametrization
import all JainFirst.Unconditional.NativeStripConvergence.FaceBuilding
import all JainFirst.Unconditional.NativeStripConvergence.FaceReading
import all JainFirst.Unconditional.NativeStripConvergence.Dictionary
import all JainFirst.Unconditional.NativeStripConvergence.Carriers

/-!
# Native strip convergence: the reading on the collar carriers, as the consumer uses it

Blueprint action `collar-coverage--native-strip-convergence`. Theorems of the independent statement referee
(nscref, second pass), ported verbatim from its compiled check:

* `trine_designated_hdictRead`: the consumer hypothesis `hdictRead` of `Gluing.gluingAtFace_of_stripGluing` for
  the collar's own designated representatives of a local-S carrier member;
* `trine_face_exists`: the hypothesis `hf` of the carrier theorems only names the face — for every carrier
  member the face exists, at its own stable end class;
* `stage_gluingAtFace`: `hdictRead_stageCarrier` and `unaryPolygonStripPoint_injective` are passed literally to
  `Gluing.gluingAtFace_of_stripGluing` for a member of the all-stage carrier (every stage, `∅` included);
* `stage_general_reading`: the recorded clause at a stage-carrier member — EVERY sequence of native unary
  configurations that `FullConverges` to the published face building is read at strip level at the designated
  pair `(b.left, b.right)`.

Nothing is selected and no hypothesis is the reading itself.
-/

open Filter Function Set TauCeti Topology JainFirst.Floer
open JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction JainFirst.Unconditional.Gluing
open JainFirst.Floer.SplitProduct (IsolatedStrip)
open scoped BigOperators ContDiff Manifold Topology

@[expose] public noncomputable section

namespace JainFirst.Unconditional.NativeStripConvergence.Consumer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! ## 2, 3. The trine carrier -/

section Trine

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

open JainFirst.Pairwise.TrineAmbient (globalTrine globalEquators TrineHeightBrokenConfigurations
  TrineHeightGluingBranchData)

variable {O : Type} {L : O → Set TrineProduct}
  {D : NativeInterface.Geometry (form := trineProductForm) L}
  {J : O → SmoothAlmostComplexStructure I₃ TrineProduct}
  {μ : ∀ a, DiscClass (L a) → ℤ} {l₀ l₁ : O}

/-- `hdictRead` for the designated trine pair of a branch of the collar data: the representatives
`br.left`, `br.right`, whose `point` fields are the carrier classes. No hypothesis beyond the
attachment, the naming `hf` and the data. -/
theorem trine_designated_hdictRead [Nonempty (FullBuilding D J)] (A : StripData trineProductForm)
    (hA : A = D.pairData l₀ l₁) (h₀ : globalTrine = L l₀) (h₁ : globalEquators = L l₁)
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![l₀, l₁] d =
      ⟨UnaryStrip.polygonData (D.pairData l₀ l₁) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData l₀ l₁) d)⟩)
    (hU : UnaryComponentStable D J)
    (stat : ∀ n (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))),
      Floer.V2.StationaryBubbles D J μ n X x z → FullBuilding D J)
    (d : PolygonDomain 1) (c : TrineHeightBrokenConfigurations A) {δ rate : ℝ}
    (br : TrineHeightGluingBranchData δ rate c) {B : NativeInterface.RelativeClass L}
    (f : FacesOfClass D J μ ![l₀, l₁] (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ c.1))
      (chordTransport hA h₀ h₁ c.2.1) B)
    (hf : f.val = Sum.inl (isolatedFace hData d (h₀ ▸ isClosed_globalTrine)
      (h₁ ▸ isClosed_globalEquators) (chordTransport hA h₀ h₁ c.2.2.1)
      (isolatedTransport hA h₀ h₁ c.2.2.2.1) (isolatedTransport hA h₀ h₁ c.2.2.2.2))) :
    ∀ seq : ℕ → D.OneDimensionalPolygons ![l₀, l₁]
        (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ c.1)) (chordTransport hA h₀ h₁ c.2.1) B,
      nativeConv (assembledFaceBuildings D J μ hU stat) ![l₀, l₁]
          (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ c.1)) (chordTransport hA h₀ h₁ c.2.1) B
          seq (Sum.inr f) →
        ModuliBrokenConverges (D.pairData l₀ l₁)
          (fun m ↦ unaryPolygonStripPoint hData d (h₀ ▸ isClosed_globalTrine)
            (h₁ ▸ isClosed_globalEquators) _ _ B (seq m))
          (nonstationaryTransport hA h₀ h₁
            ⟨br.left.representative, br.left.nonstationary⟩).val
          (nonstationaryTransport hA h₀ h₁
            ⟨br.right.representative, br.right.nonstationary⟩).val :=
  hdictRead_trineCarrier A hA h₀ h₁ hData hU stat d c f hf _ _ br.left.point br.right.point

/-- `hf` only names the face: for every carrier member the face of class its own stable end class
exists and satisfies `hf` by `rfl`. -/
theorem trine_face_exists (A : StripData trineProductForm)
    (hA : A = D.pairData l₀ l₁) (h₀ : globalTrine = L l₀) (h₁ : globalEquators = L l₁)
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![l₀, l₁] d =
      ⟨UnaryStrip.polygonData (D.pairData l₀ l₁) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData l₀ l₁) d)⟩)
    (d : PolygonDomain 1) (c : TrineHeightBrokenConfigurations A) :
    ∃ f : FacesOfClass D J μ ![l₀, l₁] (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ c.1))
        (chordTransport hA h₀ h₁ c.2.1)
        (Floer.V2.stableEndClass D J μ _ _ _ (Sum.inl (isolatedFace hData d
          (h₀ ▸ isClosed_globalTrine) (h₁ ▸ isClosed_globalEquators)
          (chordTransport hA h₀ h₁ c.2.2.1) (isolatedTransport hA h₀ h₁ c.2.2.2.1)
          (isolatedTransport hA h₀ h₁ c.2.2.2.2)))),
      f.val = Sum.inl (isolatedFace hData d (h₀ ▸ isClosed_globalTrine)
        (h₁ ▸ isClosed_globalEquators) (chordTransport hA h₀ h₁ c.2.2.1)
        (isolatedTransport hA h₀ h₁ c.2.2.2.1) (isolatedTransport hA h₀ h₁ c.2.2.2.2)) :=
  ⟨⟨_, rfl⟩, rfl⟩

end Trine

/-! ## 4. Consumer fit for the stage carrier -/

section Stage

open JainFirst.Pairwise JainFirst.Unconditional.OrdinaryStage JainFirst.Analysis
open JainFirst.Unconditional.StageGluing.BaseCorrection

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
  {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}
  {O : Type} {L : O → Set (Dart E → UnitSphere)}
  {D : NativeInterface.Geometry (form := sphereProductForm (Dart E)) L}
  {J : O → SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {μ : ∀ a, DiscClass (L a) → ℤ} {l₀ l₁ : O}

/-- `GluingAtFace` at the face of a stage-carrier member from the consumer's own analytic
hypotheses, with `hdictRead := hdictRead_stageCarrier` and `hπ := unaryPolygonStripPoint_injective`
for the transported designated pair `(b.left, b.right)`. -/
theorem stage_gluingAtFace [Nonempty V] [Nonempty (FullBuilding D J)]
    (b : AllStageBrokenConfigurations G φ P) (hA : P.data b.stage = D.pairData l₀ l₁)
    (h₀ : G.vertexConstraint = L l₀) (h₁ : edgeStage b.stage = L l₁)
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![l₀, l₁] d =
      ⟨UnaryStrip.polygonData (D.pairData l₀ l₁) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData l₀ l₁) d)⟩)
    (hU : UnaryComponentStable D J)
    (stat : ∀ n (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))),
      Floer.V2.StationaryBubbles D J μ n X x z → FullBuilding D J)
    (d : PolygonDomain 1) {B : NativeInterface.RelativeClass L}
    (f : FacesOfClass D J μ ![l₀, l₁] (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ b.input))
      (chordTransport hA h₀ h₁ b.output) B)
    (hf : f.val = Sum.inl (isolatedFace hData d (h₀ ▸ Floer.V4.isClosed_vertexConstraint G)
      (h₁ ▸ isClosed_edgeStage b.stage) (chordTransport hA h₀ h₁ b.middle)
      (isolatedTransport hA h₀ h₁ (leftClass b)) (isolatedTransport hA h₀ h₁ (rightClass b))))
    (R₀ : ℝ) (hR₀ : 0 < R₀)
    (glue : ℝ → D.OneDimensionalPolygons ![l₀, l₁]
      (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ b.input)) (chordTransport hA h₀ h₁ b.output) B)
    (hcont : ContinuousOn glue (Ioi R₀)) (hinj : InjOn glue (Ioi R₀))
    (gs : ℝ → StripModuli (chordTransport hA h₀ h₁ b.input) (chordTransport hA h₀ h₁ b.output))
    (hgs : ∀ R, R₀ < R → unaryPolygonStripPoint hData d (h₀ ▸ Floer.V4.isClosed_vertexConstraint G)
      (h₁ ▸ isClosed_edgeStage b.stage) _ _ B (glue R) = gs R)
    (hdictConv : ∀ seq : ℕ → D.OneDimensionalPolygons ![l₀, l₁]
        (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ b.input)) (chordTransport hA h₀ h₁ b.output) B,
      ModuliBrokenConverges (D.pairData l₀ l₁)
          (fun m ↦ unaryPolygonStripPoint hData d (h₀ ▸ Floer.V4.isClosed_vertexConstraint G)
            (h₁ ▸ isClosed_edgeStage b.stage) _ _ B (seq m))
          (nonstationaryTransport hA h₀ h₁ b.left).val
          (nonstationaryTransport hA h₀ h₁ b.right).val →
        nativeConv (assembledFaceBuildings D J μ hU stat) ![l₀, l₁]
          (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ b.input))
          (chordTransport hA h₀ h₁ b.output) B seq (Sum.inr f))
    (hconvS : ∀ R : ℕ → ℝ, (∀ m, R₀ < R m) → Tendsto R atTop atTop →
      ModuliBrokenConverges (D.pairData l₀ l₁) (fun m ↦ gs (R m))
        (nonstationaryTransport hA h₀ h₁ b.left).val (nonstationaryTransport hA h₀ h₁ b.right).val)
    (hcoverS : ∀ s : ℕ → StripModuli (chordTransport hA h₀ h₁ b.input)
        (chordTransport hA h₀ h₁ b.output),
      ModuliBrokenConverges (D.pairData l₀ l₁) s
        (nonstationaryTransport hA h₀ h₁ b.left).val (nonstationaryTransport hA h₀ h₁ b.right).val →
        ∀ R₁ : ℝ, ∀ᶠ m in atTop, ∃ R, R₀ < R ∧ R₁ < R ∧ gs R = s m) :
    GluingAtFace (assembledFaceBuildings D J μ hU stat) f :=
  gluingAtFace_of_stripGluing (D.pairData l₀ l₁) (nonstationaryTransport hA h₀ h₁ b.left).val
    (nonstationaryTransport hA h₀ h₁ b.right).val (assembledFaceBuildings D J μ hU stat) f
    (unaryPolygonStripPoint hData d (h₀ ▸ Floer.V4.isClosed_vertexConstraint G)
      (h₁ ▸ isClosed_edgeStage b.stage) _ _ B)
    (unaryPolygonStripPoint_injective hData d _ _ _ _ B) R₀ hR₀ glue hcont hinj gs hgs hdictConv
    (hdictRead_stageCarrier b hA h₀ h₁ hData hU stat d f hf) hconvS hcoverS

/-- The record's general clause at a stage-carrier member: EVERY sequence of native unary
configurations FullConverging to the published face building of the member's face converges, in
`ModuliBrokenConverges`, to the transported designated pair; composed from
`moduliBrokenConverges_of_fullConverges_unaryFace` and the carrier lemmas, no new hypothesis. -/
theorem stage_general_reading [Nonempty V]
    (b : AllStageBrokenConfigurations G φ P) (hA : P.data b.stage = D.pairData l₀ l₁)
    (h₀ : G.vertexConstraint = L l₀) (h₁ : edgeStage b.stage = L l₁)
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![l₀, l₁] d =
      ⟨UnaryStrip.polygonData (D.pairData l₀ l₁) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData l₀ l₁) d)⟩)
    (hU : UnaryComponentStable D J) (d : PolygonDomain 1)
    (u : ℕ → D.Configurations ![l₀, l₁] (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ b.input))
      (chordTransport hA h₀ h₁ b.output))
    (h : FullConverges D J ![l₀, l₁] (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ b.input))
      (chordTransport hA h₀ h₁ b.output) u
      (positiveFaceBuilding D J ![l₀, l₁] (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ b.input))
        (chordTransport hA h₀ h₁ b.output) hU
        (isolatedFace hData d (h₀ ▸ Floer.V4.isClosed_vertexConstraint G)
          (h₁ ▸ isClosed_edgeStage b.stage) (chordTransport hA h₀ h₁ b.middle)
          (isolatedTransport hA h₀ h₁ (leftClass b)) (isolatedTransport hA h₀ h₁ (rightClass b))))) :
    ModuliBrokenConverges (D.pairData l₀ l₁)
      (fun m ↦ unaryConfigurationModuliHomeomorph D l₀ l₁ _ _ hData d
        (h₀ ▸ Floer.V4.isClosed_vertexConstraint G) (h₁ ▸ isClosed_edgeStage b.stage)
        (moduliPoint D ![l₀, l₁] (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ b.input))
          (chordTransport hA h₀ h₁ b.output) (u m)))
      (nonstationaryTransport hA h₀ h₁ b.left).val (nonstationaryTransport hA h₀ h₁ b.right).val :=
  moduliBrokenConverges_of_fullConverges_unaryFace hData (twoPointCharts_sphereProduct (Dart E)) hU
    d (h₀ ▸ Floer.V4.isClosed_vertexConstraint G) (h₁ ▸ isClosed_edgeStage b.stage)
    (chordTransport hA h₀ h₁ b.middle)
    (rigidOfIsolated hData d (h₀ ▸ Floer.V4.isClosed_vertexConstraint G)
      (h₁ ▸ isClosed_edgeStage b.stage) (isolatedTransport hA h₀ h₁ (rightClass b)))
    (rigidOfIsolated hData d (h₀ ▸ Floer.V4.isClosed_vertexConstraint G)
      (h₁ ▸ isClosed_edgeStage b.stage) (isolatedTransport hA h₀ h₁ (leftClass b)))
    _ _
    ((stripPoint_nonstationaryTransport hA h₀ h₁ b.left _ rfl).trans
      (homeomorph_rigidOfIsolated hData d _ _ _).symm)
    ((stripPoint_nonstationaryTransport hA h₀ h₁ b.right _ rfl).trans
      (homeomorph_rigidOfIsolated hData d _ _ _).symm)
    u (Or.inl (ne_of_stage_branes G φ b.stage h₀.symm h₁.symm)) h

/-- The base stage: a member `.inr bb` of the carrier has stage `∅`. -/
example (bb : BaseBrokenConfigurations G φ P) :
    AllStageBrokenConfigurations.stage (G := G) (φ := φ) (P := P) (Sum.inr bb) = ∅ := rfl

end Stage

end JainFirst.Unconditional.NativeStripConvergence.Consumer
