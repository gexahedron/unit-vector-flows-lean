module

public import JainFirst.Validation.CompactIdentitySelectedRows
public import JainFirst.Validation.CompactIdentityStationaryTerminal
public import JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.NativeInterface.V2.Application

/-! The original selected incoming, outgoing, and ordinary compact
identity faces are regular on their same retained state derivatives.
This is fixed-parameter state onto, not the positive-neck parameter
theorem. Original witnesses are unpacked and returned unchanged.
Compiler not run. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CompactIdentityFace

open JainFirst.Pairwise Floer Floer.V4 NativeInterface NativeInterface.V2 Analysis
  Native.StripAnalysis Pairwise.NativeBaseStage Pairwise.NativeRelativeContinuation
  Pairwise.NativeRelativeContinuationSection Pairwise.NativeCylindricalGraph
  Pairwise.NativeCylindricalOriginalEnds Pairwise.CylindricalGraphBraneAttachment
  Pairwise.NativeCylindricalMemberCapAssembly Unconditional.RelativeContinuationFredholm
  Unconditional.OrdinaryStage Unconditional.SelectedSection Unconditional.SelectedWeight
  Unconditional.StageRegularity Unconditional.CylindricalEndData
  Unconditional.CylindricalEndData.Boundary Unconditional.CylindricalEndData.Selection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

local instance compactIdentityAllRowsFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)

private local instance compactIdentityAllRowsStateNormedSpace (index : Type) [Fintype index]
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

/-- All original indexed compact end solutions, at the given p and c.
Specialize k = 2 to the incoming antidiagonal sphere, or k = 0 to the
outgoing selected sphere. The nonstationary and stationary providers
both use this same original full-H datum and the same δ. -/
theorem selectedCompactIdentity_derivative_surjective_all
    (p : Λ) (s : Finset E) (k : Fin 3)
    (hRegular : EndTupleRegular G φ edge hRef Up hUp hR a U Q p δ)
    (hSpec : CompactMemberSpectralWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)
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
    (P : RetainedCompactSectionConstruction Qf Qr bf br (0,c) j₀ j₁ u δ)
    (K : FixedSphereProductReadoutGeometry P.reference)
    (hδ : 0 < δ) (hFred : P.linearization.IsFredholm) :
    Surjective (fderiv ℝ (fun b : StripW1p δ P.reference.planes 4 ↦
      P.sectionMap (b,(0,c))) 0) := by
  by_cases hs : (compactIdentityStrip hL hU u).Nonstationary
  · exact selectedCompactIdentity_derivative_surjective_nonstationary G φ p s k hRegular
      hL hU h₀ h₁ hs P K hδ hFred
  · obtain ⟨gap,hGap⟩ := hSpec p
    have hGap' := hGap (endIndex edge s k) input
    have hS := hGap'.2.1
    rw [← h₀, ← h₁] at hS
    have hh₀ := (Floer.V4.graphBranes_valid G φ Floer.V2.Label.vertex).2.1
    have hh₁ := (nativeTraceEndStageBrane_valid hR small edge (endIndex edge s k)).2.1
    rw [← h₀] at hh₀
    rw [← h₁] at hh₁
    exact compactIdentity_derivative_surjective_stationary P K
      (compactIdentity_stationary_map_eq_input hL hU hs) hL hU hh₀ hh₁ hδ.le hGap'.1.2 hS

end Selected

section OriginalPacket

local notation "Square" => ChordInterval × ChordInterval
local notation "LocalFamily" => TrineAmbient.TrineKleinHilbertHeightFamily

private theorem regularity_embeddingBrane_eq
    (L : BraneData Model Target) [L.model.Boundaryless]
    [IsManifold L.model ∞ L.carrier]
    (j : SmoothEmbedding L.model Model ∞ L.carrier Target)
    (hj : (j : L.carrier → Target) = L.embedding) :
    cobordismFixedBoundary_embeddingBrane j = L := by
  cases L
  simp only [cobordismFixedBoundary_embeddingBrane,hj]

/-- The already retained physical carrier and chart, with the exact
state-onto conclusion appended. This is not a new choice of section. -/
def OriginalCompactIdentityLocalZerosAt
    (low high : BraneData Model Target)
    {A B : StripData Form}
    (Qf : CompactContinuationFamily (E := E) A B)
    (Qr : CompactContinuationFamily (E := E) B A)
    (bf br c : Λ) (δ : ℝ)
    (L₀ L₁ : Set Target) (u : C(Square,Target)) (input output : C(ChordInterval,Target)) : Prop :=
  ∃ (j₀ : SmoothEmbedding low.model Model ∞ low.carrier Target)
    (j₁ : SmoothEmbedding high.model Model ∞ high.carrier Target)
    (u' : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br 0 c)
      (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output)
    (P : RetainedCompactSectionConstruction Qf Qr bf br (0,c) j₀ j₁ u' δ),
    (j₀ : low.carrier → Target) = low.embedding ∧
    (j₁ : high.carrier → Target) = high.embedding ∧
    u'.map = u ∧
    Nonempty (FixedSphereProductReadoutGeometry P.reference) ∧ P.linearization.IsFredholm ∧
    (fderiv ℝ (fun b : StripW1p δ P.reference.planes 4 × ℝ ↦
      P.sectionMap (b.1,(b.2,c))) (0,0)).IsFredholm ∧
    (fderiv ℝ (fun b : StripW1p δ P.reference.planes 4 × ℝ ↦
      P.sectionMap (b.1,(b.2,c))) (0,0)).index = P.linearization.index + 1 ∧
    CompactJointZeroChart P L₀ L₁ u ∧
    Surjective (fderiv ℝ (fun b : StripW1p δ P.reference.planes 4 ↦
      P.sectionMap (b,(0,c))) 0)

section SelectedPacket

variable {edge : E} {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : D → Vec3} {U : Set Target}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible D)
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}

local notation "hRef" => Native.Slice.Block.productStructure_compatible D
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "EndBrane" k:arg => nativeTraceEndStageBrane hR small edge k

/-- Incoming and outgoing zero-neck supplement to the exact #346 retained
packet, with the chosen ordinary full chord and original end-weight receipt. -/
theorem selectedCompactLocalZerosAt_identity_face
    (p : Λ) (s : Finset E) (k : Fin 3)
    (hRegular : EndTupleRegular G φ edge hRef Up hUp hR a U Q p δ)
    (hSpec : CompactMemberSpectralWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ) (hδ : 0 < δ)
    {B : StripData Form}
    {Qf : CompactContinuationFamily (E := E) (Q.data p (endIndex edge s k)) B}
    {Qr : CompactContinuationFamily (E := E) B (Q.data p (endIndex edge s k))}
    {bf br c : Λ}
    {input output : nativeTraceEndFamilyChord G hR small edge (Q.data p (endIndex edge s k))
      (endIndex edge s k)}
    {u : C(Square,Target)}
    (h : OriginalCompactLocalZerosAt Vertex (EndBrane (endIndex edge s k))
      Qf Qr bf br (0,c) δ G.vertexConstraint (EndBrane (endIndex edge s k)).support
      u input.val output.val) :
    OriginalCompactIdentityLocalZerosAt Vertex (EndBrane (endIndex edge s k))
      Qf Qr bf br c δ G.vertexConstraint (EndBrane (endIndex edge s k)).support
      u input.val output.val := by
  let _ : (Vertex).model.Boundaryless := inferInstanceAs
    (ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))).Boundaryless
  let _ : IsManifold (Vertex).model ∞ (Vertex).carrier :=
    (Floer.V4.graphBranes_valid G φ _).1
  let _ : (EndBrane (endIndex edge s k)).model.Boundaryless :=
    inferInstanceAs (nativeStageModel (endIndex edge s k).1).Boundaryless
  let _ : IsManifold (EndBrane (endIndex edge s k)).model ∞
      (EndBrane (endIndex edge s k)).carrier :=
    (nativeTraceEndStageBrane_valid hR small edge (endIndex edge s k)).1
  obtain ⟨j₀,j₁,v,P,hj₀,hj₁,hu,⟨K⟩,hFred,hNeck,hIdx,hChart⟩ := h
  have hL : range ⇑j₀ = G.vertexConstraint := by
    rw [hj₀]
    exact graphBranes_support G φ Floer.V2.Label.vertex
  have hU : range ⇑j₁ = (EndBrane (endIndex edge s k)).support := by
    rw [hj₁] <;> rfl
  exact ⟨j₀,j₁,v,P,hj₀,hj₁,hu,⟨K⟩,hFred,hNeck,hIdx,hChart,
    selectedCompactIdentity_derivative_surjective_all G φ p s k hRegular hSpec hL hU
      (regularity_embeddingBrane_eq _ _ hj₀) (regularity_embeddingBrane_eq _ _ hj₁)
      P K hδ hFred⟩

end SelectedPacket

/-- The ordinary zero-neck packet, with the protected empty-stage input
applied at the same original F, aL and δ. -/
theorem ordinaryCompactLocalZerosAt_identity_face
    {a : D → Vec3} {ε rate : ℝ} {F : LocalFamily ε} {aL : Λ}
    (hε : 0 < ε) (hπ : ε < Real.pi)
    (hLocal : OriginalLocalPacket ε hε hπ rate δ F aL)
    (A₀ : OrdinaryStageFamily G φ a F aL)
    (hw : StageWeight G φ A₀ δ) (hRegular : AllStripsRegular G φ A₀ hw)
    (hδ : 0 < δ) (s : Finset E)
    {B : StripData Form}
    {Qf : CompactContinuationFamily (E := E) (A₀.data s) B}
    {Qr : CompactContinuationFamily (E := E) B (A₀.data s)}
    {bf br c : Λ} {input output : mixedStageChord G (A₀.data s) s}
    {u : C(Square,Target)}
    (h : OriginalCompactLocalZerosAt Vertex (nativeStageBrane s) Qf Qr bf br (0,c) δ
      G.vertexConstraint (edgeStage s) u input.val output.val) :
    OriginalCompactIdentityLocalZerosAt Vertex (nativeStageBrane s) Qf Qr bf br c δ
      G.vertexConstraint (edgeStage s) u input.val output.val := by
  let _ : (Vertex).model.Boundaryless := inferInstanceAs
    (ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))).Boundaryless
  let _ : IsManifold (Vertex).model ∞ (Vertex).carrier :=
    (Floer.V4.graphBranes_valid G φ _).1
  let _ : (nativeStageBrane s).model.Boundaryless := inferInstanceAs (nativeStageModel s).Boundaryless
  let _ : IsManifold (nativeStageBrane s).model ∞ (nativeStageBrane s).carrier :=
    (nativeStageBrane_valid s).1
  obtain ⟨j₀,j₁,v,P,hj₀,hj₁,hu,⟨K⟩,hFred,hNeck,hIdx,hChart⟩ := h
  have hL : range ⇑j₀ = G.vertexConstraint := by
    rw [hj₀]
    exact graphBranes_support G φ Floer.V2.Label.vertex
  have hU : range ⇑j₁ = edgeStage s := by
    rw [hj₁]
    exact nativeStageBrane_support s
  exact ⟨j₀,j₁,v,P,hj₀,hj₁,hu,⟨K⟩,hFred,hNeck,hIdx,hChart,
    ordinaryCompactIdentity_derivative_surjective G φ hε hπ hLocal A₀ hw hRegular s hL hU
      (regularity_embeddingBrane_eq _ _ hj₀) (regularity_embeddingBrane_eq _ _ hj₁)
      P K hδ hFred⟩

end OriginalPacket
end JainFirst.Unconditional.CompactIdentityFace
