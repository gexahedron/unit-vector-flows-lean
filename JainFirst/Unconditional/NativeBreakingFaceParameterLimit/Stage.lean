module

public import JainFirst.Pairwise.NativeOrdinarySliceClosenessQuotient
public import JainFirst.Unconditional.NativeStripConvergence.Consumer
public import JainFirst.Unconditional.NativeBreakingFaceParameterLimit.Transport
public import JainFirst.Unconditional.NativeBreakingFaceCoverage.Stage
import all JainFirst.Unconditional.NativeStripConvergence.Consumer
import all JainFirst.Unconditional.NativeStripConvergence.Carriers
import all JainFirst.Pairwise.NativeOrdinaryCoherentCollar

/-! The parameter in the same original native collar tends to zero
whenever the represented sequence fully converges to its broken face. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology JainFirst.Floer
open JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction JainFirst.Unconditional.Gluing
open JainFirst.Unconditional.NativeStripConvergence
open JainFirst.Unconditional.NativeBreakingFaceCoverage
open JainFirst.Floer.SplitProduct (IsolatedStrip)
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeBreakingFaceParameterLimit

open JainFirst.Analysis.NativeCoherentBrokenCollar

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 240000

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

open JainFirst.Unconditional.SelectedWeight JainFirst.Pairwise.NativeBaseStage
open JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices
open JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource
open JainFirst.Unconditional.StageCoherentCorrections (StageCoherentCorrectionFamily)
open JainFirst.Pairwise.NativeOrdinarySliceCoverage

local instance stageCoverManifold :
    IsManifold (sphereProductModel (Dart E)) ∞ (Dart E → UnitSphere) := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : Dart E, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi
    (I := fun _ : Dart E ↦ 𝓡 2) (M := fun _ : Dart E ↦ UnitSphere)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Full convergence on the original collar forces its reciprocal-neck parameter to zero. -/
theorem tendsto_stage_collar_parameter_of_nativeConv [Nonempty V] [DecidableEq V] [Nonempty (FullBuilding D J)]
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
    (hSeq : nativeConv (assembledFaceBuildings D J μ hU stat) ![l₀, l₁]
      (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ b.input))
      (chordTransport hA h₀ h₁ b.output) B seq (Sum.inr f))
    (ts : ℕ → Ioo (0 : ℝ) (1 / L'.neck))
    (hRep : ∀ n, stripPoint (D.pairData l₀ l₁) _ _ (nonstationaryTransport hA h₀ h₁
        ⟨L'.nativeStrip b (ts n), L'.nonstationary b (reciprocalNeckHomeomorph L'.neck_pos (ts n))⟩) =
        unaryPolygonStripPoint hData d (h₀ ▸ Floer.V4.isClosed_vertexConstraint G) (h₁ ▸ isClosed_edgeStage b.stage) _ _ B (seq n)) :
    Tendsto (fun n ↦ (ts n).val) atTop (𝓝 (0 : ℝ)) := by
  refine tendsto_parameter_zero_of_cofinal_neck L'.neck_pos
    (fun t ↦ stripPoint (D.pairData l₀ l₁) _ _ (nonstationaryTransport hA h₀ h₁
      ⟨L'.nativeStrip b t, L'.nonstationary b (reciprocalNeckHomeomorph L'.neck_pos t)⟩))
    ?_ ts ?_
  · apply injective_stripPoint_transport hA h₀ h₁
    intro t t' h
    apply (L'.chart b).injective
    apply Subtype.ext
    simpa only [L'.chart_eq_stripPoint b] using h
  · intro R₁
    filter_upwards [eventually_stage_collar_of_nativeConv b hA h₀ h₁ hData hU stat d f hf L' hPacket seq hSeq R₁] with n hn
    obtain ⟨t, hR, he⟩ := hn
    exact ⟨t, hR, he.trans (hRep n).symm⟩

end Stage

end JainFirst.Unconditional.NativeBreakingFaceParameterLimit

/-- info: 'JainFirst.Unconditional.NativeBreakingFaceParameterLimit.tendsto_stage_collar_parameter_of_nativeConv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeBreakingFaceParameterLimit.tendsto_stage_collar_parameter_of_nativeConv
