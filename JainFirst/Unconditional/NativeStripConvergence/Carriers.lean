module

public import JainFirst.Unconditional.NativeStripConvergence.Dictionary
public import JainFirst.Floer.IsolatedStripCore
public import JainFirst.Pairwise.TrineHeightGluingFiniteFamily
public import JainFirst.Pairwise.TrineGlobalEmbeddings
public import JainFirst.Unconditional.StageGluing.BaseCorrection.InterfacesBase
public import JainFirst.Floer.V4.Cards.Generators
import all JainFirst.NativeInterface.V2.Rigid
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.StripTopologyCore

/-!
# Native strip convergence, F4 on the carriers of the broken collars

Blueprint action `collar-coverage--native-strip-convergence` (target F4 of Agent F, carrier form).

The broken collars of `collar-coverage--broken-collar` are indexed by the complete original
carriers: for the local trine datum `S`, `TrineHeightBrokenConfigurations A` (chords of `A` between
`globalTrine` and `globalEquators`, a middle chord and two isolated classes `IsolatedStrip middle
output`, `IsolatedStrip input middle`); for the ordinary stages, `AllStageBrokenConfigurations G φ P`
(every stage, `∅` included, chords `mixedStageChord G (P.data s) s` and the designated
representatives `left`, `right`). A native geometry `D` is attached to the original datum by the
structural equations `A = D.pairData l₀ l₁`, `L₀ = L l₀`, `L₁ = L l₁` (as in
`Unconditional/PuncturedLevels/Interfaces.lean`); the chords, isolated classes and strips are
transported along them (`chordTransport`, `isolatedTransport`, `nonstationaryTransport`, by
substitution). No published map from carrier members to native faces exists; it is constructed
here:

* `rigidOfIsolated`, `isolatedOfRigid`: isolated strip classes and rigid native unary points
  correspond under the published homeomorphism `unaryConfigurationModuliHomeomorph`;
* `isolatedFace mid q₀ q₁`: the unary positive face of a pair-level carrier member;
  `exists_isolatedFace`: every unary positive face is one;
* `hdictRead_assembled_isolated`: `hdictRead` at `isolatedFace mid q₀ q₁` for every pair of
  nonstationary strips in the classes `q₀`, `q₁`;
* `hdictRead_trineCarrier`: for every member of `TrineHeightBrokenConfigurations A`, the native
  face of its transport and every pair of strips in its two classes;
* `hdictRead_stageCarrier`: for every member `b` of `AllStageBrokenConfigurations G φ P`, the native
  face of its transport and its designated pair `(b.left, b.right)`.

Closedness of the four branes and distinctness of the labels are discharged.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology JainFirst.Floer
open JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction JainFirst.Unconditional.Gluing
open JainFirst.Floer.SplitProduct (IsolatedStrip)
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeStripConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Isolated

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {μ : ∀ a, DiscClass (L a) → ℤ} {a b : O}

variable (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a, b] d =
  ⟨UnaryStrip.polygonData (D.pairData a b) d,
    explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)

/-- The rigid native unary point whose image under the published homeomorphism is a given isolated
strip class. -/
@[no_expose] def rigidOfIsolated (d : PolygonDomain 1) (hLa : IsClosed (L a))
    (hLb : IsClosed (L b)) {input output : D.Generators a b} (q : IsolatedStrip input output) :
    D.Rigid ![a, b] (unaryInputs D a b input) output :=
  ⟨(unaryConfigurationModuliHomeomorph D a b input output hData d hLa hLb).symm q.val, by
    rw [← Set.image_singleton]
    exact (unaryConfigurationModuliHomeomorph D a b input output hData d hLa hLb).symm.isOpenMap
      _ q.property⟩

theorem homeomorph_rigidOfIsolated (d : PolygonDomain 1) (hLa : IsClosed (L a))
    (hLb : IsClosed (L b)) {input output : D.Generators a b} (q : IsolatedStrip input output) :
    unaryConfigurationModuliHomeomorph D a b input output hData d hLa hLb
        (rigidPoint D _ _ _ (rigidOfIsolated hData d hLa hLb q)) = q.val := by
  unfold rigidOfIsolated rigidPoint
  exact Homeomorph.apply_symm_apply _ _

/-- The isolated strip class of a rigid native unary point. -/
@[no_expose] def isolatedOfRigid (d : PolygonDomain 1) (hLa : IsClosed (L a))
    (hLb : IsClosed (L b)) {input output : D.Generators a b}
    (p : D.Rigid ![a, b] (unaryInputs D a b input) output) : IsolatedStrip input output :=
  ⟨unaryConfigurationModuliHomeomorph D a b input output hData d hLa hLb (rigidPoint D _ _ _ p), by
    rw [← Set.image_singleton]
    unfold rigidPoint
    exact (unaryConfigurationModuliHomeomorph D a b input output hData d hLa hLb).isOpenMap
      _ p.property⟩

theorem rigidOfIsolated_isolatedOfRigid (d : PolygonDomain 1) (hLa : IsClosed (L a))
    (hLb : IsClosed (L b)) {input output : D.Generators a b}
    (p : D.Rigid ![a, b] (unaryInputs D a b input) output) :
    rigidOfIsolated hData d hLa hLb (isolatedOfRigid hData d hLa hLb p) = p := by
  unfold rigidOfIsolated isolatedOfRigid rigidPoint
  exact Subtype.ext (Homeomorph.symm_apply_apply _ _)

/-- **The unary positive face of a pair-level carrier member** `(mid, q₀, q₁)`:
`q₀ : mid → output` (outer), `q₁ : input → mid` (inner). -/
def isolatedFace (d : PolygonDomain 1) (hLa : IsClosed (L a)) (hLb : IsClosed (L b))
    {input output : D.Generators a b} (mid : D.Generators a b) (q₀ : IsolatedStrip mid output)
    (q₁ : IsolatedStrip input mid) :
    Floer.V2.PositiveBroken D ![a, b] (unaryInputs D a b input) output :=
  unaryFace mid (rigidOfIsolated hData d hLa hLb q₁) (rigidOfIsolated hData d hLa hLb q₀)

/-- Every unary positive face is the face of a pair-level carrier member. -/
theorem exists_isolatedFace (d : PolygonDomain 1) (hLa : IsClosed (L a)) (hLb : IsClosed (L b))
    {input output : D.Generators a b}
    (pf : Floer.V2.PositiveBroken D ![a, b] (unaryInputs D a b input) output) :
    ∃ (mid : D.Generators a b) (q₀ : IsolatedStrip mid output) (q₁ : IsolatedStrip input mid),
      pf = isolatedFace hData d hLa hLb mid q₀ q₁ := by
  obtain ⟨mid, p, q, rfl⟩ := exists_unaryFace pf
  refine ⟨mid, isolatedOfRigid hData d hLa hLb q, isolatedOfRigid hData d hLa hLb p, ?_⟩
  unfold isolatedFace
  rw [rigidOfIsolated_isolatedOfRigid, rigidOfIsolated_isolatedOfRigid]

/-- **(F4) at the face of a pair-level carrier member.** For the published face buildings and a
face `f` whose codimension-one face is `isolatedFace mid q₀ q₁`, the hypothesis `hdictRead` of
`Gluing.gluingAtFace_of_stripGluing` holds for every pair of nonstationary strips in the classes
`q₀` (output side) and `q₁` (input side). -/
theorem hdictRead_assembled_isolated [Nonempty (FullBuilding D J)] [CompactSpace M]
    (hTP : TwoPointCharts I M) (hU : UnaryComponentStable D J)
    (stat : ∀ n (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))),
      Floer.V2.StationaryBubbles D J μ n X x z → FullBuilding D J)
    (d : PolygonDomain 1) (hLa : IsClosed (L a)) (hLb : IsClosed (L b))
    {input output : D.Generators a b} {B : NativeInterface.RelativeClass L}
    (f : FacesOfClass D J μ ![a, b] (unaryInputs D a b input) output B)
    (mid : D.Generators a b) (q₀ : IsolatedStrip mid output) (q₁ : IsolatedStrip input mid)
    (hf : f.val = Sum.inl (isolatedFace hData d hLa hLb mid q₀ q₁))
    (u : {w : Strip (D.pairData a b) mid output // w.Nonstationary})
    (v : {w : Strip (D.pairData a b) input mid // w.Nonstationary})
    (hu : stripPoint (D.pairData a b) mid output u = q₀.val)
    (hv : stripPoint (D.pairData a b) input mid v = q₁.val)
    (hend : a ≠ b ∨ output.val ≠ input.val) :
    ∀ seq : ℕ → D.OneDimensionalPolygons ![a, b] (unaryInputs D a b input) output B,
      nativeConv (assembledFaceBuildings D J μ hU stat) ![a, b] (unaryInputs D a b input) output B
        seq (Sum.inr f) →
        ModuliBrokenConverges (D.pairData a b)
          (fun m ↦ unaryPolygonStripPoint hData d hLa hLb input output B (seq m)) u.val v.val :=
  hdictRead_assembled hData hTP hU stat d hLa hLb f mid _ _ hf u v
    (hu.trans (homeomorph_rigidOfIsolated hData d hLa hLb q₀).symm)
    (hv.trans (homeomorph_rigidOfIsolated hData d hLa hLb q₁).symm) hend

end Isolated

section Transport

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A A' : StripData form} {L₀ L₀' L₁ L₁' : Set M}

/-- Transport of a chord along equalities of strip data and branes. -/
def chordTransport (hA : A = A') (h₀ : L₀ = L₀') (h₁ : L₁ = L₁')
    (x : HamiltonianChord A L₀ L₁) : HamiltonianChord A' L₀' L₁' := by
  subst hA h₀ h₁
  exact x

/-- Transport of a nonstationary strip along equalities of strip data and branes. -/
def nonstationaryTransport (hA : A = A') (h₀ : L₀ = L₀') (h₁ : L₁ = L₁')
    {x y : HamiltonianChord A L₀ L₁} (u : {w : Strip A x y // w.Nonstationary}) :
    {w : Strip A' (chordTransport hA h₀ h₁ x) (chordTransport hA h₀ h₁ y) // w.Nonstationary} := by
  subst hA h₀ h₁
  exact u

/-- Transport of an isolated strip class along equalities of strip data and branes. -/
def isolatedTransport (hA : A = A') (h₀ : L₀ = L₀') (h₁ : L₁ = L₁')
    {x y : HamiltonianChord A L₀ L₁} (q : IsolatedStrip x y) :
    IsolatedStrip (chordTransport hA h₀ h₁ x) (chordTransport hA h₀ h₁ y) := by
  subst hA h₀ h₁
  exact q

/-- The transport commutes with taking classes. -/
theorem stripPoint_nonstationaryTransport (hA : A = A') (h₀ : L₀ = L₀') (h₁ : L₁ = L₁')
    {x y : HamiltonianChord A L₀ L₁} (u : {w : Strip A x y // w.Nonstationary})
    (q : IsolatedStrip x y) (h : stripPoint A x y u = q.val) :
    stripPoint A' _ _ (nonstationaryTransport hA h₀ h₁ u) = (isolatedTransport hA h₀ h₁ q).val := by
  subst hA h₀ h₁
  exact h

end Transport

section TrineCarrier

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

open JainFirst.Pairwise.TrineAmbient (globalTrine globalEquators TrineHeightBrokenConfigurations)

theorem isClosed_globalTrine : IsClosed globalTrine :=
  Pairwise.TrineAmbient.isCompact_globalTrine.isClosed

theorem isClosed_globalEquators : IsClosed globalEquators :=
  Pairwise.TrineAmbient.isCompact_globalEquators.isClosed

variable {O : Type} {L : O → Set TrineProduct}
  {D : NativeInterface.Geometry (form := trineProductForm) L}
  {J : O → SmoothAlmostComplexStructure I₃ TrineProduct}
  {μ : ∀ a, DiscClass (L a) → ℤ} {l₀ l₁ : O}

/-- **(F4) on the trine carrier.** Let the native geometry `D` be attached to the trine datum `A`
(`A = D.pairData l₀ l₁`, `globalTrine = L l₀`, `globalEquators = L l₁`). For every member `c` of
the complete original carrier `TrineHeightBrokenConfigurations A` and every face `f` of the
published face buildings whose codimension-one face is the face of the transported member, the
hypothesis `hdictRead` of `Gluing.gluingAtFace_of_stripGluing` holds for every pair of
nonstationary strips `(u, v)` in the two classes of `c` (transported): every designation of
representatives is covered. -/
theorem hdictRead_trineCarrier [Nonempty (FullBuilding D J)] (A : StripData trineProductForm)
    (hA : A = D.pairData l₀ l₁) (h₀ : globalTrine = L l₀) (h₁ : globalEquators = L l₁)
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![l₀, l₁] d =
      ⟨UnaryStrip.polygonData (D.pairData l₀ l₁) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData l₀ l₁) d)⟩)
    (hU : UnaryComponentStable D J)
    (stat : ∀ n (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))),
      Floer.V2.StationaryBubbles D J μ n X x z → FullBuilding D J)
    (d : PolygonDomain 1) (c : TrineHeightBrokenConfigurations A)
    {B : NativeInterface.RelativeClass L}
    (f : FacesOfClass D J μ ![l₀, l₁] (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ c.1))
      (chordTransport hA h₀ h₁ c.2.1) B)
    (hf : f.val = Sum.inl (isolatedFace hData d (h₀ ▸ isClosed_globalTrine)
      (h₁ ▸ isClosed_globalEquators) (chordTransport hA h₀ h₁ c.2.2.1)
      (isolatedTransport hA h₀ h₁ c.2.2.2.1) (isolatedTransport hA h₀ h₁ c.2.2.2.2)))
    (u : {w : Strip A c.2.2.1 c.2.1 // w.Nonstationary})
    (v : {w : Strip A c.1 c.2.2.1 // w.Nonstationary})
    (hu : stripPoint A c.2.2.1 c.2.1 u = c.2.2.2.1.val)
    (hv : stripPoint A c.1 c.2.2.1 v = c.2.2.2.2.val) :
    ∀ seq : ℕ → D.OneDimensionalPolygons ![l₀, l₁]
        (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ c.1)) (chordTransport hA h₀ h₁ c.2.1) B,
      nativeConv (assembledFaceBuildings D J μ hU stat) ![l₀, l₁]
          (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ c.1)) (chordTransport hA h₀ h₁ c.2.1) B
          seq (Sum.inr f) →
        ModuliBrokenConverges (D.pairData l₀ l₁)
          (fun m ↦ unaryPolygonStripPoint hData d (h₀ ▸ isClosed_globalTrine)
            (h₁ ▸ isClosed_globalEquators) _ _ B (seq m))
          (nonstationaryTransport hA h₀ h₁ u).val (nonstationaryTransport hA h₀ h₁ v).val :=
  hdictRead_assembled_isolated hData twoPointCharts_trineProduct hU stat d _ _ f _ _ _ hf _ _
    (stripPoint_nonstationaryTransport hA h₀ h₁ u _ hu)
    (stripPoint_nonstationaryTransport hA h₀ h₁ v _ hv)
    (Or.inl (ne_of_trine_branes h₀.symm h₁.symm))

end TrineCarrier

section StageCarrier

open JainFirst.Pairwise JainFirst.Unconditional.OrdinaryStage JainFirst.Analysis
open JainFirst.Unconditional.StageGluing.BaseCorrection

/-- Every stage brane, the base stage `∅` included, is closed. -/
theorem isClosed_edgeStage {E : Type} (s : Finset E) : IsClosed (edgeStage s) := by
  unfold edgeStage
  simp only [ofPred_forall]
  refine isClosed_iInter fun e ↦ ?_
  by_cases he : e ∈ s
  · simp only [he, ↓reduceIte]
    exact isClosed_eq (by fun_prop) (by fun_prop)
  · simp only [he, ↓reduceIte, ofPred_forall]
    exact isClosed_iInter fun b ↦ isClosed_eq (by fun_prop) continuous_const

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
  {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}

/-- The class of the designated left representative of a carrier member is isolated. -/
theorem isOpen_stripPoint_left (b : AllStageBrokenConfigurations G φ P) :
    IsOpen ({stripPoint (P.data b.stage) b.middle b.output b.left} :
      Set (StripModuli b.middle b.output)) := by
  rcases b with b | b
  · change IsOpen ({stripPoint _ _ _ b.leftRepresentative} : Set (StripModuli _ _))
    rw [b.leftRepresentative_point]
    exact b.2.2.2.2.1.property
  · change IsOpen ({stripPoint _ _ _ (Quotient.out b.2.2.2.1.val)} : Set (StripModuli _ _))
    unfold NativeInterface.V2.stripPoint
    rw [Quotient.out_eq]
    exact b.2.2.2.1.property

/-- The class of the designated right representative of a carrier member is isolated. -/
theorem isOpen_stripPoint_right (b : AllStageBrokenConfigurations G φ P) :
    IsOpen ({stripPoint (P.data b.stage) b.input b.middle b.right} :
      Set (StripModuli b.input b.middle)) := by
  rcases b with b | b
  · change IsOpen ({stripPoint _ _ _ b.rightRepresentative} : Set (StripModuli _ _))
    rw [b.rightRepresentative_point]
    exact b.2.2.2.2.2.property
  · change IsOpen ({stripPoint _ _ _ (Quotient.out b.2.2.2.2.val)} : Set (StripModuli _ _))
    unfold NativeInterface.V2.stripPoint
    rw [Quotient.out_eq]
    exact b.2.2.2.2.property

/-- The isolated class of the designated left representative (`middle → output`). -/
def leftClass (b : AllStageBrokenConfigurations G φ P) : IsolatedStrip b.middle b.output :=
  ⟨stripPoint (P.data b.stage) b.middle b.output b.left, isOpen_stripPoint_left b⟩

/-- The isolated class of the designated right representative (`input → middle`). -/
def rightClass (b : AllStageBrokenConfigurations G φ P) : IsolatedStrip b.input b.middle :=
  ⟨stripPoint (P.data b.stage) b.input b.middle b.right, isOpen_stripPoint_right b⟩

variable {O : Type} {L : O → Set (Dart E → UnitSphere)}
  {D : NativeInterface.Geometry (form := sphereProductForm (Dart E)) L}
  {J : O → SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {μ : ∀ a, DiscClass (L a) → ℤ} {l₀ l₁ : O}

/-- **(F4) on the stage carrier.** Let the native geometry `D` be attached to the stage of a
member `b` of the complete original carrier `AllStageBrokenConfigurations G φ P` (every stage,
`∅` included): `P.data b.stage = D.pairData l₀ l₁`, `G.vertexConstraint = L l₀`,
`edgeStage b.stage = L l₁`. For every face `f` of the published face buildings whose
codimension-one face is the face of the transported member, the hypothesis `hdictRead` of
`Gluing.gluingAtFace_of_stripGluing` holds for the transported designated pair
`(b.left, b.right)`. -/
theorem hdictRead_stageCarrier [Nonempty V] [Nonempty (FullBuilding D J)]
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
      (isolatedTransport hA h₀ h₁ (leftClass b)) (isolatedTransport hA h₀ h₁ (rightClass b)))) :
    ∀ seq : ℕ → D.OneDimensionalPolygons ![l₀, l₁]
        (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ b.input)) (chordTransport hA h₀ h₁ b.output)
        B,
      nativeConv (assembledFaceBuildings D J μ hU stat) ![l₀, l₁]
          (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ b.input))
          (chordTransport hA h₀ h₁ b.output) B seq (Sum.inr f) →
        ModuliBrokenConverges (D.pairData l₀ l₁)
          (fun m ↦ unaryPolygonStripPoint hData d (h₀ ▸ Floer.V4.isClosed_vertexConstraint G)
            (h₁ ▸ isClosed_edgeStage b.stage) _ _ B (seq m))
          (nonstationaryTransport hA h₀ h₁ b.left).val
          (nonstationaryTransport hA h₀ h₁ b.right).val :=
  hdictRead_assembled_isolated hData (twoPointCharts_sphereProduct (Dart E)) hU stat d _ _ f _ _ _
    hf _ _ (stripPoint_nonstationaryTransport hA h₀ h₁ b.left _ rfl)
    (stripPoint_nonstationaryTransport hA h₀ h₁ b.right _ rfl)
    (Or.inl (ne_of_stage_branes G φ b.stage h₀.symm h₁.symm))

end StageCarrier

end JainFirst.Unconditional.NativeStripConvergence
