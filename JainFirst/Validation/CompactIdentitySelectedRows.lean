module

public import JainFirst.Validation.CompactIdentitySameRetainedSection
public import JainFirst.Unconditional.CylindricalEndData.Selection.Main
public import JainFirst.Unconditional.StageRegularity.Main.AllStrips
public import JainFirst.Pairwise.NativeBaseStageOriginalPacket
public import JainFirst.Pairwise.NativeBaseStageRegularProduct
import all JainFirst.Unconditional.SelectedSection.Interfaces
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart

/-! Original selected compact endpoints. Both selected-end indices are retained;
the common-weight stationary selected-end proof is a separate leaf. Both ordinary
cases, including the original empty stage, retain their actual regularity input.
Compiler not run. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CompactIdentityFace

open JainFirst.Pairwise Floer Floer.V4 NativeInterface NativeInterface.V2 Analysis
  Native.StripAnalysis Pairwise.NativeBaseStage Pairwise.NativeRelativeContinuation
  Pairwise.NativeRelativeContinuationSection Pairwise.NativeCylindricalGraph
  Pairwise.NativeCylindricalOriginalEnds Pairwise.CylindricalGraphBraneAttachment
  Unconditional.OrdinaryStage Unconditional.SelectedSection Unconditional.SelectedWeight
  Unconditional.StageRegularity Unconditional.CylindricalEndData
  Unconditional.CylindricalEndData.Boundary Unconditional.CylindricalEndData.Selection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

local instance compactIdentityEndpointsFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)

private local instance compactIdentityEndpointsStateNormedSpace (index : Type) [Fintype index]
    (weight : ℝ) (boundaryPlanes : Bool → ℝ → Submodule ℝ (index → R²)) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Target" => D → UnitSphere
local notation "Model" => sphereProductModel D
local notation "Form" => sphereProductForm D
local notation "Vertex" => graphBranes G φ Floer.V2.Label.vertex
local notation "Λ" => HilbertParameters

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {j₀ : SmoothEmbedding I₀ Model ∞ N₀ Target}
  {j₁ : SmoothEmbedding I₁ Model ∞ N₁ Target}
  {δ : ℝ}

section Selected

variable {edge : E} {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : D → Vec3} {U : Set Target}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible D)
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}

local notation "hRef" => Native.Slice.Block.productStructure_compatible D
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "EndBrane" k:arg => nativeTraceEndStageBrane hR small edge k

/-- Use the exact retained end tuple, before any moving profile comparison,
on an arbitrary actual nonstationary identity solution of a used end. For
U and O specialize to indices 2 and 0 of the same proper stage. -/
theorem selectedCompactIdentity_derivative_surjective_nonstationary
    (p : Λ) (s : Finset E) (k : Fin 3)
    (hRegular : EndTupleRegular G φ edge hRef Up hUp hR a U Q p δ)
    {B : StripData Form}
    {Qf : CompactContinuationFamily (E := E) (Q.data p (endIndex edge s k)) B}
    {Qr : CompactContinuationFamily (E := E) B (Q.data p (endIndex edge s k))}
    {bf br c : Λ}
    {input output : nativeTraceEndFamilyChord G hR small edge (Q.data p (endIndex edge s k))
      (endIndex edge s k)}
    {u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br 0 c)
      (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val}
    (hL : range ⇑j₀ = G.vertexConstraint)
    (hU : range ⇑j₁ = (EndBrane (endIndex edge s k)).support)
    (h₀ : cobordismFixedBoundary_embeddingBrane j₀ = Vertex)
    (h₁ : cobordismFixedBoundary_embeddingBrane j₁ = EndBrane (endIndex edge s k))
    (hNonstationary : (compactIdentityStrip hL hU u).Nonstationary)
    (P : RetainedCompactSectionConstruction Qf Qr bf br (0,c) j₀ j₁ u δ)
    (K : FixedSphereProductReadoutGeometry P.reference)
    (hδ : 0 < δ) (hFred : P.linearization.IsFredholm) :
    Surjective (fderiv ℝ (fun b : StripW1p δ P.reference.planes 4 ↦
      P.sectionMap (b,(0,c))) 0) := by
  apply compactIdentity_derivative_surjective hL hU P K hδ hFred
  rw [h₀, h₁]
  exact hRegular s k (compactIdentityStrip hL hU u) hNonstationary

end Selected

section Ordinary

local notation "LocalFamily" => TrineAmbient.TrineKleinHilbertHeightFamily

/-- At the identical original ordinary stage, use the retained mixed
regularity at any nonempty stage or the same original local packet at the
protected empty stage. Neither branch invokes a member/weight selector. -/
theorem ordinaryCompactIdentity_derivative_surjective
    {a : D → Vec3} {ε rate : ℝ} {F : LocalFamily ε} {aL : Λ}
    (hε : 0 < ε) (hπ : ε < Real.pi)
    (hLocal : OriginalLocalPacket ε hε hπ rate δ F aL)
    (A₀ : OrdinaryStageFamily G φ a F aL)
    (hw : StageWeight G φ A₀ δ) (hRegular : AllStripsRegular G φ A₀ hw)
    (s : Finset E) {B : StripData Form}
    {Qf : CompactContinuationFamily (E := E) (A₀.data s) B}
    {Qr : CompactContinuationFamily (E := E) B (A₀.data s)}
    {bf br c : Λ}
    {input output : mixedStageChord G (A₀.data s) s}
    {u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br 0 c)
      (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val}
    (hL : range ⇑j₀ = G.vertexConstraint) (hU : range ⇑j₁ = edgeStage s)
    (h₀ : cobordismFixedBoundary_embeddingBrane j₀ = Vertex)
    (h₁ : cobordismFixedBoundary_embeddingBrane j₁ = nativeStageBrane s)
    (P : RetainedCompactSectionConstruction Qf Qr bf br (0,c) j₀ j₁ u δ)
    (K : FixedSphereProductReadoutGeometry P.reference)
    (hδ : 0 < δ) (hFred : P.linearization.IsFredholm) :
    Surjective (fderiv ℝ (fun b : StripW1p δ P.reference.planes 4 ↦
      P.sectionMap (b,(0,c))) 0) := by
  apply compactIdentity_derivative_surjective hL hU P K hδ hFred
  rw [h₀, h₁]
  let v := compactIdentityStrip hL hU u
  change ActualStripStateRegular Vertex (nativeStageBrane s) δ v
  by_cases hs : s = ∅
  · subst s
    obtain ⟨gap, hAcc, hOff⟩ := originalLocalPacket_nativeFields ε hε hπ rate δ F aL hLocal
    obtain ⟨C,hReal,x,hx,hMap,hZero,_,hOnto⟩ :=
      baseStage_nativeRegular_all_of_localPacket G φ F aL hAcc hOff A₀ input output v
    exact ⟨C,hReal,x,hx,hMap,hZero,hOnto⟩
  · let C := selectedSection G φ A₀ hw hs v
    have hZero : C.chart.sectionMap 0 = 0 := by
      simp only [CompletedPhysicalSection.chart, SpatialStripTube.spatialSectionChart,
        SpatialStripTube.spatialSection_zero]
    have hOnto : Surjective (fderiv ℝ C.chart.sectionMap 0) := by
      rw [(selectedSection_hasFDerivAt G φ A₀ hw hs v).fderiv]
      exact hRegular s hs input output v
    exact ⟨C.chart, selectedSection_realized G φ A₀ hw hs v,
      0, C.tube.zero_mem_core, selectedSection_map_zero G φ A₀ hw hs v, hZero, hOnto⟩

end Ordinary

end JainFirst.Unconditional.CompactIdentityFace
