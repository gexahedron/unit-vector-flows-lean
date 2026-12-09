module

public import JainFirst.Unconditional.BrokenCollarFullConvergence.Stage
public import JainFirst.Unconditional.BrokenCollarFullConvergence.Trine
public import JainFirst.Unconditional.NativeBreakingFaceParameterLimit.Stage
public import JainFirst.Unconditional.NativeBreakingFaceParameterLimit.Trine

/-!
# Broken-collar full convergence: fit check against the published converse

Blueprint action `collar-coverage--broken-collar-full-convergence`, consumer fit check.

The consumer `collar-coverage--parameter-full-convergence` asks, for the SAME broken collar, that the
parameter of a represented sequence tends to zero if and only if the sequence converges natively to
the face. Its converse half is published (`collar-coverage--broken-collar-parameter-limit`:
`tendsto_stage_collar_parameter_of_nativeConv`, `tendsto_trine_collar_parameter_of_nativeConv`).
This file checks that the forward theorems of this lane take exactly the same objects — the same
attached geometry `D`, the same collar, face `f`, sequence `seq` and representation hypothesis
`hRep`, the same published face buildings — by stating the two halves together as an equivalence
on both carriers.

These equivalences concern broken faces only. They are not the consumer action, which also covers
the disc collars and is not claimed here. The converse half needs the original packet
`OriginalLocalPacket` (its own hypothesis); the forward half needs, on the local datum, the
positivity of the original rate.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology JainFirst.Floer
open JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction JainFirst.Unconditional.Gluing
open JainFirst.Unconditional.NativeStripConvergence
open JainFirst.Analysis.NativeCoherentBrokenCollar
open JainFirst.Unconditional.NativeBreakingFaceParameterLimit
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.BrokenCollarFullConvergence

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 240000

section Stage

open JainFirst.Pairwise JainFirst.Unconditional.OrdinaryStage JainFirst.Analysis
open JainFirst.Unconditional.StageGluing.BaseCorrection
open JainFirst.Unconditional.SelectedWeight JainFirst.Pairwise.NativeBaseStage
open JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices
open JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource
open JainFirst.Unconditional.StageCoherentCorrections (StageCoherentCorrectionFamily)

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {G : Graph V E}
  {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}
  {O : Type} {L : O → Set (Dart E → UnitSphere)}
  {D : NativeInterface.Geometry (form := sphereProductForm (Dart E)) L}
  {J : O → SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {μ : ∀ a, DiscClass (L a) → ℤ} {l₀ l₁ : O}

/-- **Fit check, ordinary stages.** On the same collar, face and represented sequence, the
parameter tends to zero if and only if the sequence converges natively to the face: the forward
half is `nativeConv_stage_collar`, the converse the published
`tendsto_stage_collar_parameter_of_nativeConv`. -/
theorem stage_collar_parameter_tendsto_iff_nativeConv [Nonempty V]
    [Nonempty (FullBuilding D J)]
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
    {δ rate : ℝ} {hw : StageWeight G φ P δ} {S : AllStageTwistedSourceThreshold G φ hw}
    {C : AllStagePhysicalPhaseSlices G φ hw S}
    {K : StageCoherentCorrectionFamily S C}
    (L' : NativeOrdinaryCoherentCollar.CollarFamily K.family)
    (hPacket : OriginalLocalPacket εL P.local_pos P.local_lt_pi rate δ F aL)
    (seq : ℕ → D.OneDimensionalPolygons ![l₀, l₁]
      (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ b.input)) (chordTransport hA h₀ h₁ b.output) B)
    (ts : ℕ → Ioo (0 : ℝ) (1 / L'.neck))
    (hRep : ∀ n, stripPoint (D.pairData l₀ l₁) _ _ (nonstationaryTransport hA h₀ h₁
        ⟨L'.nativeStrip b (ts n), L'.nonstationary b (reciprocalNeckHomeomorph L'.neck_pos (ts n))⟩) =
        unaryPolygonStripPoint hData d (h₀ ▸ Floer.V4.isClosed_vertexConstraint G)
          (h₁ ▸ isClosed_edgeStage b.stage) _ _ B (seq n)) :
    Tendsto (fun n ↦ (ts n).val) atTop (𝓝 (0 : ℝ)) ↔
      nativeConv (assembledFaceBuildings D J μ hU stat) ![l₀, l₁]
        (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ b.input))
        (chordTransport hA h₀ h₁ b.output) B seq (Sum.inr f) :=
  ⟨nativeConv_stage_collar b hA h₀ h₁ hData hU stat d f hf L' seq ts hRep,
    fun hSeq ↦ tendsto_stage_collar_parameter_of_nativeConv b hA h₀ h₁ hData hU stat d f hf L'
      hPacket seq hSeq ts hRep⟩

end Stage

section Trine

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

open JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices JainFirst.Pairwise.NativeBaseStage
open JainFirst.Unconditional.TrineCoherentCorrections

variable {O : Type} {L : O → Set TrineProduct}
  {D : NativeInterface.Geometry (form := trineProductForm) L}
  {J : O → SmoothAlmostComplexStructure I₃ TrineProduct}
  {μ : ∀ a, DiscClass (L a) → ℤ} {l₀ l₁ : O}

/-- **Fit check, local S.** On the same collar, face and represented sequence, the parameter tends
to zero if and only if the sequence converges natively to the face: the forward half is
`nativeConv_trine_collar`, the converse the published
`tendsto_trine_collar_parameter_of_nativeConv`. -/
theorem trine_collar_parameter_tendsto_iff_nativeConv [Nonempty (FullBuilding D J)]
    {ε rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
    {F : TrineKleinHilbertHeightFamily ε} {a : JainFirst.Analysis.HilbertParameters}
    (hA : F.data a = D.pairData l₀ l₁) (h₀ : globalTrine = L l₀) (h₁ : globalEquators = L l₁)
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![l₀, l₁] d =
      ⟨UnaryStrip.polygonData (D.pairData l₀ l₁) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData l₀ l₁) d)⟩)
    (hU : UnaryComponentStable D J)
    (stat : ∀ n (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))),
      Floer.V2.StationaryBubbles D J μ n X x z → FullBuilding D J)
    (d : PolygonDomain 1) {A : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate}
    (c : TrineHeightBrokenConfigurations (F.data a)) {B : NativeInterface.RelativeClass L}
    (f : FacesOfClass D J μ ![l₀, l₁] (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ c.1))
      (chordTransport hA h₀ h₁ c.2.1) B)
    (hf : f.val = Sum.inl (isolatedFace hData d (h₀ ▸ isClosed_globalTrine)
      (h₁ ▸ isClosed_globalEquators) (chordTransport hA h₀ h₁ c.2.2.1)
      (isolatedTransport hA h₀ h₁ c.2.2.2.1) (isolatedTransport hA h₀ h₁ c.2.2.2.2)))
    {hδ : 0 ≤ δ} {hδ' : 0 < δ}
    {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
    {C : TrineCoherentCorrectionFamily A hδ Csl}
    (K : NativeTrineCoherentCollar.CollarFamily C hδ')
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F a) (hRate : 0 < rate)
    (seq : ℕ → D.OneDimensionalPolygons ![l₀, l₁]
      (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ c.1)) (chordTransport hA h₀ h₁ c.2.1) B)
    (ts : ℕ → Ioo (0 : ℝ) (1 / K.neck))
    (hRep : ∀ n, stripPoint (D.pairData l₀ l₁) _ _ (nonstationaryTransport hA h₀ h₁
        ⟨K.nativeStrip c (ts n), K.nonstationary c (reciprocalNeckHomeomorph K.neck_pos (ts n))⟩) =
        unaryPolygonStripPoint hData d (h₀ ▸ isClosed_globalTrine) (h₁ ▸ isClosed_globalEquators)
          _ _ B (seq n)) :
    Tendsto (fun n ↦ (ts n).val) atTop (𝓝 (0 : ℝ)) ↔
      nativeConv (assembledFaceBuildings D J μ hU stat) ![l₀, l₁]
        (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ c.1))
        (chordTransport hA h₀ h₁ c.2.1) B seq (Sum.inr f) :=
  ⟨nativeConv_trine_collar hA h₀ h₁ hData hU stat d c f hf K hRate seq ts hRep,
    fun hSeq ↦ tendsto_trine_collar_parameter_of_nativeConv hA h₀ h₁ hData hU stat d c f hf K
      hPacket seq hSeq ts hRep⟩

end Trine

end JainFirst.Unconditional.BrokenCollarFullConvergence
