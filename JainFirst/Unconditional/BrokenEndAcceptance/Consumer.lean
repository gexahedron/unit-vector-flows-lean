module

public import JainFirst.Unconditional.BrokenEndAcceptance.Stage
public import JainFirst.Unconditional.BrokenEndAcceptance.Trine
public import JainFirst.Unconditional.NativeStripConvergence.Consumer

/-!
# Broken-end acceptance: the form used by the strip-gluing consumer (fit check)

Blueprint action `strip-gluing--broken-end-acceptance`; consumer `strip-gluing`, through
`Gluing.gluingAtFace_of_stripGluing` (`Gluing/M1Reduction.lean`) and its stage form
`NativeStripConvergence.Consumer.stage_gluingAtFace`.

The consumer takes a gluing family `glue : ℝ → OneDimensionalPolygons`, continuous and injective on `Ioi R₀`,
whose transport `unaryPolygonStripPoint (glue R)` is the strip-level glued point `gs R`. Here:

* `ClassFibreCollar.glue`: a class-fibre collar read in the neck coordinate `R = 1 / t`;
  `continuousOn_glue`, `injOn_glue`, `unaryPolygonStripPoint_glue`;
* `stageClassFibreCollar_glue`, `trineClassFibreCollar_glue`: for the collars of `stageClassFibreCollar` and
  `trineClassFibreCollar`, at every neck `R > K.neck` the transport of the glued point is exactly the
  (transported) strip point of the native recovery of the SAME correction family at neck `R`; continuity and
  injectivity hold on `Ioi K.neck`;
* `stage_gluingAtFace_of_classFibreCollar`: fit check — the published consumer `stage_gluingAtFace` accepts
  `glue := (stageClassFibreCollar …).glue`, `R₀ := K.neck` and any `gs` equal on `Ioi K.neck` to the
  transported recovery points; its remaining analytic hypotheses (`hdictConv`, `hconvS`, `hcoverS`) are the
  convergence and coverage inputs of other actions and stay hypotheses here.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology JainFirst.Floer
open JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction JainFirst.Unconditional.Gluing
open JainFirst.Unconditional.NativeStripConvergence
open JainFirst.Analysis.NativeCoherentBrokenCollar
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.BrokenEndAcceptance

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

/-! ### A class-fibre collar in the neck coordinate -/

namespace ClassFibreCollar

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {a b : O}
  {hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a, b] d =
    ⟨UnaryStrip.polygonData (D.pairData a b) d,
      explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩}
  {d : PolygonDomain 1} {hLa : IsClosed (L a)} {hLb : IsClosed (L b)}
  {input output : D.Generators a b} {B : NativeInterface.RelativeClass L}
  (c : ClassFibreCollar D a b input output hData d hLa hLb B)

/-- The collar parameter `1 / R` of a neck length `R > 1 / radius`. -/
def neckParameter (R : ℝ) (hR : 1 / c.radius < R) : Ioo (0 : ℝ) c.radius :=
  ⟨1 / R, one_div_pos.2 ((one_div_pos.2 c.radius_pos).trans hR),
    (one_div_lt ((one_div_pos.2 c.radius_pos).trans hR) c.radius_pos).2 hR⟩

/-- **The collar in the neck coordinate** `R = 1 / t`: for `R > 1 / radius` the collar point at parameter
`1 / R`; for smaller `R` (never used by the consumer) the collar point at `radius / 2`. -/
def glue (R : ℝ) : D.OneDimensionalPolygons ![a, b] (unaryInputs D a b input) output B :=
  if hR : 1 / c.radius < R then (c.chart (c.neckParameter R hR)).val
  else (c.chart ⟨c.radius / 2, half_pos c.radius_pos, half_lt_self c.radius_pos⟩).val

/-- For `R > 1 / radius` the glued point is the collar point at parameter `1 / R`. -/
theorem glue_of_lt (R : ℝ) (hR : 1 / c.radius < R) :
    c.glue R = (c.chart (c.neckParameter R hR)).val := by
  simp only [glue, hR, ↓reduceDIte]

/-- Continuity of the gluing family for `R > 1 / radius`. -/
theorem continuousOn_glue : ContinuousOn c.glue (Ioi (1 / c.radius)) := by
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  have hp : Continuous (fun R : Ioi (1 / c.radius) ↦ c.neckParameter R.val R.property) :=
    (continuous_const.div continuous_subtype_val
      fun R ↦ ((one_div_pos.2 c.radius_pos).trans R.property).ne').subtype_mk _
  exact (continuous_subtype_val.comp (c.chart.continuous.comp hp)).congr
    fun R ↦ (c.glue_of_lt R.val R.property).symm

/-- Injectivity of the gluing family for `R > 1 / radius`. -/
theorem injOn_glue : InjOn c.glue (Ioi (1 / c.radius)) := by
  intro R hR R' hR' h
  rw [c.glue_of_lt R hR, c.glue_of_lt R' hR'] at h
  have h' : (1 : ℝ) / R = 1 / R' :=
    congrArg Subtype.val (c.chart.injective (Subtype.ext h))
  rw [one_div, one_div, inv_inj] at h'
  exact h'

/-- The transport of the glued point at neck `R` is the strip point of the collar strip at parameter `1 / R`. -/
theorem unaryPolygonStripPoint_glue (R : ℝ) (hR : 1 / c.radius < R) :
    unaryPolygonStripPoint hData d hLa hLb input output B (c.glue R) =
      stripPoint (D.pairData a b) input output (c.strip (c.neckParameter R hR)) := by
  rw [c.glue_of_lt R hR]
  exact c.unaryPolygonStripPoint_chart _

end ClassFibreCollar

/-! ### Ordinary stages -/

section Stage

open JainFirst.Pairwise JainFirst.Unconditional.OrdinaryStage JainFirst.Analysis
open JainFirst.Unconditional.StageGluing.BaseCorrection JainFirst.Unconditional.StageGluing.Recovery
open JainFirst.Unconditional.SelectedWeight

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {G : Graph V E}
  {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
  {C : StageCorrectionFamily P hw}
  {O : Type} {L : O → Set (Dart E → UnitSphere)}
  {D : NativeInterface.Geometry (form := sphereProductForm (Dart E)) L} {l₀ l₁ : O}
  (K : NativeOrdinaryCoherentCollar.CollarFamily C) (b : AllStageBrokenConfigurations G φ P)
  (hA : P.data b.stage = D.pairData l₀ l₁) (h₀ : G.vertexConstraint = L l₀)
  (h₁ : edgeStage b.stage = L l₁)
  (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![l₀, l₁] d =
    ⟨UnaryStrip.polygonData (D.pairData l₀ l₁) d,
      explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData l₀ l₁) d)⟩)
  (d : PolygonDomain 1) (hLa : IsClosed (L l₀)) (hLb : IsClosed (L l₁))
  (B : NativeInterface.RelativeClass L)
  (hB : Floer.V2.positiveBrokenClass D ![l₀, l₁] (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ b.input))
    (chordTransport hA h₀ h₁ b.output)
    (isolatedFace hData d hLa hLb (chordTransport hA h₀ h₁ b.middle)
      (isolatedTransport hA h₀ h₁ (leftClass b)) (isolatedTransport hA h₀ h₁ (rightClass b))) = B)

/-- The native recovery of the same family at equal necks. -/
theorem stage_nativeStrip_congr {R R' : ℝ} (h : R = R') (hR : C.threshold ≤ R) (hR' : C.threshold ≤ R') :
    C.nativeStrip b R hR = C.nativeStrip b R' hR' := by
  subst h
  rfl

/-- The reciprocal of the parameter radius is the collar neck. -/
theorem stageClassFibreCollar_one_div_radius :
    1 / (stageClassFibreCollar K b hA h₀ h₁ hData d hLa hLb B hB).radius = K.neck :=
  one_div_one_div K.neck

/-- **The glued point at neck `R` is the recovery at neck `R`.** For every `R > K.neck`, the transport of the
glued point of the collar of `b` is the (transported) strip point of the native recovery `C.nativeStrip b R` of
the same correction family at neck `R`: the hypothesis `hgs` of `Gluing.gluingAtFace_of_stripGluing` for the
strip-level family of recoveries. -/
theorem stageClassFibreCollar_glue (R : ℝ) (hR : K.neck < R) :
    unaryPolygonStripPoint hData d hLa hLb _ _ B
        ((stageClassFibreCollar K b hA h₀ h₁ hData d hLa hLb B hB).glue R) =
      stripPoint (D.pairData l₀ l₁) _ _ (nonstationaryTransport hA h₀ h₁
        ⟨C.nativeStrip b R (K.threshold_le.trans hR.le), K.nonstationary b ⟨R, hR⟩⟩) := by
  have hR' : 1 / (stageClassFibreCollar K b hA h₀ h₁ hData d hLa hLb B hB).radius < R := by
    rw [stageClassFibreCollar_one_div_radius]
    exact hR
  rw [(stageClassFibreCollar K b hA h₀ h₁ hData d hLa hLb B hB).unaryPolygonStripPoint_glue R hR']
  congr 1
  change nonstationaryTransport hA h₀ h₁ (stageCollarStrip K b _) = _
  congr 1
  exact Subtype.ext (stage_nativeStrip_congr b (one_div_one_div R) _ _)

/-- Continuity of the stage gluing family on `Ioi K.neck`. -/
theorem continuousOn_stageGlue :
    ContinuousOn (stageClassFibreCollar K b hA h₀ h₁ hData d hLa hLb B hB).glue (Ioi K.neck) := by
  have h := (stageClassFibreCollar K b hA h₀ h₁ hData d hLa hLb B hB).continuousOn_glue
  rwa [stageClassFibreCollar_one_div_radius] at h

/-- Injectivity of the stage gluing family on `Ioi K.neck`. -/
theorem injOn_stageGlue :
    InjOn (stageClassFibreCollar K b hA h₀ h₁ hData d hLa hLb B hB).glue (Ioi K.neck) := by
  have h := (stageClassFibreCollar K b hA h₀ h₁ hData d hLa hLb B hB).injOn_glue
  rwa [stageClassFibreCollar_one_div_radius] at h

/-- **Fit check with the strip-gluing consumer** (`NativeStripConvergence.Consumer.stage_gluingAtFace`, i.e.
`Gluing.gluingAtFace_of_stripGluing`). The gluing family is the class-fibre collar of `b` in the neck
coordinate, `R₀ = K.neck`; `gs` is any strip-level family equal, for `R > K.neck`, to the transported recovery
points of the same correction family. The convergence and coverage hypotheses `hdictConv`, `hconvS`,
`hcoverS` belong to other actions and remain hypotheses. -/
theorem stage_gluingAtFace_of_classFibreCollar [Nonempty V]
    {J : O → SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    {μ : ∀ a, DiscClass (L a) → ℤ} [Nonempty (FullBuilding D J)]
    (hU : UnaryComponentStable D J)
    (stat : ∀ n (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))),
      Floer.V2.StationaryBubbles D J μ n X x z → FullBuilding D J)
    (f : FacesOfClass D J μ ![l₀, l₁] (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ b.input))
      (chordTransport hA h₀ h₁ b.output) B)
    (hf : f.val = Sum.inl (isolatedFace hData d (h₀ ▸ Floer.V4.isClosed_vertexConstraint G)
      (h₁ ▸ isClosed_edgeStage b.stage) (chordTransport hA h₀ h₁ b.middle)
      (isolatedTransport hA h₀ h₁ (leftClass b)) (isolatedTransport hA h₀ h₁ (rightClass b))))
    (gs : ℝ → StripModuli (chordTransport hA h₀ h₁ b.input) (chordTransport hA h₀ h₁ b.output))
    (hgs : ∀ R (hR : K.neck < R), gs R = stripPoint (D.pairData l₀ l₁) _ _ (nonstationaryTransport hA h₀ h₁
      ⟨C.nativeStrip b R (K.threshold_le.trans hR.le), K.nonstationary b ⟨R, hR⟩⟩))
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
    (hconvS : ∀ R : ℕ → ℝ, (∀ m, K.neck < R m) → Tendsto R atTop atTop →
      ModuliBrokenConverges (D.pairData l₀ l₁) (fun m ↦ gs (R m))
        (nonstationaryTransport hA h₀ h₁ b.left).val (nonstationaryTransport hA h₀ h₁ b.right).val)
    (hcoverS : ∀ s : ℕ → StripModuli (chordTransport hA h₀ h₁ b.input)
        (chordTransport hA h₀ h₁ b.output),
      ModuliBrokenConverges (D.pairData l₀ l₁) s
        (nonstationaryTransport hA h₀ h₁ b.left).val (nonstationaryTransport hA h₀ h₁ b.right).val →
        ∀ R₁ : ℝ, ∀ᶠ m in atTop, ∃ R, K.neck < R ∧ R₁ < R ∧ gs R = s m) :
    GluingAtFace (assembledFaceBuildings D J μ hU stat) f :=
  Consumer.stage_gluingAtFace b hA h₀ h₁ hData hU stat d f hf K.neck K.neck_pos
    (stageClassFibreCollar K b hA h₀ h₁ hData d _ _ B (positiveBrokenClass_eq_of_face f _ hf)).glue
    (continuousOn_stageGlue K b hA h₀ h₁ hData d _ _ B (positiveBrokenClass_eq_of_face f _ hf))
    (injOn_stageGlue K b hA h₀ h₁ hData d _ _ B (positiveBrokenClass_eq_of_face f _ hf)) gs
    (fun R hR ↦ (stageClassFibreCollar_glue K b hA h₀ h₁ hData d _ _ B
      (positiveBrokenClass_eq_of_face f _ hf) R hR).trans (hgs R hR).symm)
    hdictConv hconvS hcoverS

end Stage

/-! ### The local trine datum -/

section Trine

open JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Unconditional.TrineCoherentCorrections

variable {Q : StripData trineProductForm} {δ rate : ℝ}
  {A : TrineHeightSourceGluingFiniteFamilyData Q δ rate} {hδ : 0 ≤ δ}
  {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
  {C : TrineCoherentCorrectionFamily A hδ Csl} {hδ' : 0 < δ}
  {O : Type} {L : O → Set TrineProduct}
  {D : NativeInterface.Geometry (form := trineProductForm) L} {l₀ l₁ : O}
  (K : NativeTrineCoherentCollar.CollarFamily C hδ') (c : TrineHeightBrokenConfigurations Q)
  (hA : Q = D.pairData l₀ l₁) (h₀ : globalTrine = L l₀) (h₁ : globalEquators = L l₁)
  (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![l₀, l₁] d =
    ⟨UnaryStrip.polygonData (D.pairData l₀ l₁) d,
      explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData l₀ l₁) d)⟩)
  (d : PolygonDomain 1) (hLa : IsClosed (L l₀)) (hLb : IsClosed (L l₁))
  (B : NativeInterface.RelativeClass L)
  (hB : Floer.V2.positiveBrokenClass D ![l₀, l₁] (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ c.1))
    (chordTransport hA h₀ h₁ c.2.1)
    (isolatedFace hData d hLa hLb (chordTransport hA h₀ h₁ c.2.2.1)
      (isolatedTransport hA h₀ h₁ c.2.2.2.1) (isolatedTransport hA h₀ h₁ c.2.2.2.2)) = B)

/-- The coherent native recovery of the same family at equal necks. -/
theorem trine_nativeStrip_congr {R R' : ℝ} (h : R = R') (hR : C.neck ≤ R) (hR' : C.neck ≤ R') :
    C.nativeStrip hδ' c R hR = C.nativeStrip hδ' c R' hR' := by
  subst h
  rfl

/-- The reciprocal of the parameter radius is the collar neck. -/
theorem trineClassFibreCollar_one_div_radius :
    1 / (trineClassFibreCollar K c hA h₀ h₁ hData d hLa hLb B hB).radius = K.neck :=
  one_div_one_div K.neck

/-- **The glued point at neck `R` is the recovery at neck `R`.** For every `R > K.neck`, the transport of the
glued point of the collar of `c` is the (transported) strip point of the coherent native recovery
`C.nativeStrip hδ' c R` of the same family at neck `R`. -/
theorem trineClassFibreCollar_glue (R : ℝ) (hR : K.neck < R) :
    unaryPolygonStripPoint hData d hLa hLb _ _ B
        ((trineClassFibreCollar K c hA h₀ h₁ hData d hLa hLb B hB).glue R) =
      stripPoint (D.pairData l₀ l₁) _ _ (nonstationaryTransport hA h₀ h₁
        ⟨C.nativeStrip hδ' c R (K.original_neck_le.trans hR.le), K.nonstationary c ⟨R, hR⟩⟩) := by
  have hR' : 1 / (trineClassFibreCollar K c hA h₀ h₁ hData d hLa hLb B hB).radius < R := by
    rw [trineClassFibreCollar_one_div_radius]
    exact hR
  rw [(trineClassFibreCollar K c hA h₀ h₁ hData d hLa hLb B hB).unaryPolygonStripPoint_glue R hR']
  congr 1
  change nonstationaryTransport hA h₀ h₁ (trineCollarStrip K c _) = _
  congr 1
  exact Subtype.ext (trine_nativeStrip_congr (hδ' := hδ') c (one_div_one_div R) _ _)

/-- Continuity of the local-S gluing family on `Ioi K.neck`. -/
theorem continuousOn_trineGlue :
    ContinuousOn (trineClassFibreCollar K c hA h₀ h₁ hData d hLa hLb B hB).glue (Ioi K.neck) := by
  have h := (trineClassFibreCollar K c hA h₀ h₁ hData d hLa hLb B hB).continuousOn_glue
  rwa [trineClassFibreCollar_one_div_radius] at h

/-- Injectivity of the local-S gluing family on `Ioi K.neck`. -/
theorem injOn_trineGlue :
    InjOn (trineClassFibreCollar K c hA h₀ h₁ hData d hLa hLb B hB).glue (Ioi K.neck) := by
  have h := (trineClassFibreCollar K c hA h₀ h₁ hData d hLa hLb B hB).injOn_glue
  rwa [trineClassFibreCollar_one_div_radius] at h

/-- **Fit check with the strip-gluing consumer** (`Gluing.gluingAtFace_of_stripGluing`, with the published
`hdictRead` of the designated pair, `Consumer.trine_designated_hdictRead`). The gluing family is the
class-fibre collar of `c` in the neck coordinate, `R₀ = K.neck`; `gs` is any strip-level family equal, for
`R > K.neck`, to the transported coherent recovery points of the same family. The convergence and coverage
hypotheses `hdictConv`, `hconvS`, `hcoverS` belong to other actions and remain hypotheses. -/
theorem trine_gluingAtFace_of_classFibreCollar
    {J : O → SmoothAlmostComplexStructure (ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      TrineProduct}
    {μ : ∀ a, DiscClass (L a) → ℤ} [Nonempty (FullBuilding D J)]
    (hU : UnaryComponentStable D J)
    (stat : ∀ n (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))),
      Floer.V2.StationaryBubbles D J μ n X x z → FullBuilding D J)
    (f : FacesOfClass D J μ ![l₀, l₁] (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ c.1))
      (chordTransport hA h₀ h₁ c.2.1) B)
    (hf : f.val = Sum.inl (isolatedFace hData d (h₀ ▸ isClosed_globalTrine)
      (h₁ ▸ isClosed_globalEquators) (chordTransport hA h₀ h₁ c.2.2.1)
      (isolatedTransport hA h₀ h₁ c.2.2.2.1) (isolatedTransport hA h₀ h₁ c.2.2.2.2)))
    (gs : ℝ → StripModuli (chordTransport hA h₀ h₁ c.1) (chordTransport hA h₀ h₁ c.2.1))
    (hgs : ∀ R (hR : K.neck < R), gs R = stripPoint (D.pairData l₀ l₁) _ _ (nonstationaryTransport hA h₀ h₁
      ⟨C.nativeStrip hδ' c R (K.original_neck_le.trans hR.le), K.nonstationary c ⟨R, hR⟩⟩))
    (hdictConv : ∀ seq : ℕ → D.OneDimensionalPolygons ![l₀, l₁]
        (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ c.1)) (chordTransport hA h₀ h₁ c.2.1) B,
      ModuliBrokenConverges (D.pairData l₀ l₁)
          (fun m ↦ unaryPolygonStripPoint hData d (h₀ ▸ isClosed_globalTrine)
            (h₁ ▸ isClosed_globalEquators) _ _ B (seq m))
          (nonstationaryTransport hA h₀ h₁ (trineLeft A c)).val
          (nonstationaryTransport hA h₀ h₁ (trineRight A c)).val →
        nativeConv (assembledFaceBuildings D J μ hU stat) ![l₀, l₁]
          (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ c.1)) (chordTransport hA h₀ h₁ c.2.1) B seq
          (Sum.inr f))
    (hconvS : ∀ R : ℕ → ℝ, (∀ m, K.neck < R m) → Tendsto R atTop atTop →
      ModuliBrokenConverges (D.pairData l₀ l₁) (fun m ↦ gs (R m))
        (nonstationaryTransport hA h₀ h₁ (trineLeft A c)).val
        (nonstationaryTransport hA h₀ h₁ (trineRight A c)).val)
    (hcoverS : ∀ s : ℕ → StripModuli (chordTransport hA h₀ h₁ c.1) (chordTransport hA h₀ h₁ c.2.1),
      ModuliBrokenConverges (D.pairData l₀ l₁) s
        (nonstationaryTransport hA h₀ h₁ (trineLeft A c)).val
        (nonstationaryTransport hA h₀ h₁ (trineRight A c)).val →
        ∀ R₁ : ℝ, ∀ᶠ m in atTop, ∃ R, K.neck < R ∧ R₁ < R ∧ gs R = s m) :
    GluingAtFace (assembledFaceBuildings D J μ hU stat) f :=
  gluingAtFace_of_stripGluing (D.pairData l₀ l₁) (nonstationaryTransport hA h₀ h₁ (trineLeft A c)).val
    (nonstationaryTransport hA h₀ h₁ (trineRight A c)).val (assembledFaceBuildings D J μ hU stat) f
    (unaryPolygonStripPoint hData d (h₀ ▸ isClosed_globalTrine) (h₁ ▸ isClosed_globalEquators) _ _ B)
    (unaryPolygonStripPoint_injective hData d _ _ _ _ B) K.neck K.neck_pos
    (trineClassFibreCollar K c hA h₀ h₁ hData d _ _ B (positiveBrokenClass_eq_of_face f _ hf)).glue
    (continuousOn_trineGlue K c hA h₀ h₁ hData d _ _ B (positiveBrokenClass_eq_of_face f _ hf))
    (injOn_trineGlue K c hA h₀ h₁ hData d _ _ B (positiveBrokenClass_eq_of_face f _ hf)) gs
    (fun R hR ↦ (trineClassFibreCollar_glue K c hA h₀ h₁ hData d _ _ B
      (positiveBrokenClass_eq_of_face f _ hf) R hR).trans (hgs R hR).symm)
    hdictConv
    (Consumer.trine_designated_hdictRead Q hA h₀ h₁ hData hU stat d c (A.branches c) f hf) hconvS hcoverS

end Trine

end JainFirst.Unconditional.BrokenEndAcceptance
