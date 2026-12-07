module

public import JainFirst.Pairwise.NativeTrineSliceClosenessQuotient
public import JainFirst.Unconditional.NativeStripConvergence.Consumer
public import JainFirst.Unconditional.NativeBreakingFaceParameterLimit.Transport
public import JainFirst.Unconditional.NativeBreakingFaceCoverage.Trine
import all JainFirst.Unconditional.NativeStripConvergence.Consumer
import all JainFirst.Unconditional.NativeStripConvergence.Carriers
import all JainFirst.Pairwise.NativeTrineCoherentCollar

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


local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

open JainFirst.Pairwise.TrineAmbient (globalTrine globalEquators TrineHeightBrokenConfigurations
  TrineHeightGluingBranchData)

variable {O : Type} {L : O → Set TrineProduct}
  {D : NativeInterface.Geometry (form := trineProductForm) L}
  {J : O → SmoothAlmostComplexStructure I₃ TrineProduct}
  {μ : ∀ a, DiscClass (L a) → ℤ} {l₀ l₁ : O}

open JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Pairwise.TrineAmbient
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices JainFirst.Pairwise.NativeBaseStage
open JainFirst.Unconditional.TrineCoherentCorrections

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Full convergence on the original collar forces its reciprocal-neck parameter to zero. -/
theorem tendsto_trine_collar_parameter_of_nativeConv [Nonempty (FullBuilding D J)] {ε rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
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
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F a)
    (seq : ℕ → D.OneDimensionalPolygons ![l₀, l₁]
      (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ c.1)) (chordTransport hA h₀ h₁ c.2.1) B)
    (hSeq : nativeConv (assembledFaceBuildings D J μ hU stat) ![l₀, l₁]
      (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ c.1))
      (chordTransport hA h₀ h₁ c.2.1) B seq (Sum.inr f))
    (ts : ℕ → Ioo (0 : ℝ) (1 / K.neck))
    (hRep : ∀ n, stripPoint (D.pairData l₀ l₁) _ _ (nonstationaryTransport hA h₀ h₁
        ⟨K.nativeStrip c (ts n), K.nonstationary c (reciprocalNeckHomeomorph K.neck_pos (ts n))⟩) =
        unaryPolygonStripPoint hData d (h₀ ▸ isClosed_globalTrine) (h₁ ▸ isClosed_globalEquators) _ _ B (seq n)) :
    Tendsto (fun n ↦ (ts n).val) atTop (𝓝 (0 : ℝ)) := by
  refine tendsto_parameter_zero_of_cofinal_neck K.neck_pos
    (fun t ↦ stripPoint (D.pairData l₀ l₁) _ _ (nonstationaryTransport hA h₀ h₁
      ⟨K.nativeStrip c t, K.nonstationary c (reciprocalNeckHomeomorph K.neck_pos t)⟩))
    ?_ ts ?_
  · apply injective_stripPoint_transport hA h₀ h₁
    intro t t' h
    apply (K.chart c).injective
    apply Subtype.ext
    simpa only [K.chart_eq_stripPoint c] using h
  · intro R₁
    filter_upwards [eventually_trine_collar_of_nativeConv hA h₀ h₁ hData hU stat d c f hf K hPacket seq hSeq R₁] with n hn
    obtain ⟨t, hR, he⟩ := hn
    exact ⟨t, hR, he.trans (hRep n).symm⟩

end JainFirst.Unconditional.NativeBreakingFaceParameterLimit

/-- info: 'JainFirst.Unconditional.NativeBreakingFaceParameterLimit.tendsto_trine_collar_parameter_of_nativeConv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeBreakingFaceParameterLimit.tendsto_trine_collar_parameter_of_nativeConv
