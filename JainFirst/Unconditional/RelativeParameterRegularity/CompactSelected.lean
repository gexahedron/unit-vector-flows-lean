module

public import JainFirst.Unconditional.RelativeParameterRegularity.CompactGraph
public import JainFirst.Unconditional.RelativeHomotopyChartCover.Carriers
import all JainFirst.Floer.ContinuationCore
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral

/-!
# One parameter tuple for the three required compact comparisons

Intersect all requirements before choosing a point in the prescribed ball.
The two spheres start at the incoming and outgoing auxiliary data. The
torus starts at the ordinary stage after insertion. The middle datum of
the outgoing comparison is supplied in its physical coordinates.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeParameterRegularity

open JainFirst.Unconditional.RelativeContinuationFredholm
  JainFirst.Unconditional.RelativeHomotopyChartCover

open JainFirst.Pairwise
open Pairwise.NativeRelativeContinuationMoving
open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationSection
  Unconditional.ContinuationData Unconditional.ContinuationEndJets
  Unconditional.RelativeIdentityRegularity JainFirst.Native.StripAnalysis
  Unconditional.ContinuationNearbyCoordinates Pairwise.NativeSelectedContinuationSection
  Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 5400000

open Pairwise.NativeBaseStage Unconditional.SelectedWeight Unconditional.StageRegularity
  Unconditional.CylindricalEndData.Selection

open _root_.JainFirst.Pairwise Pairwise.GraphTrace Pairwise.CylindricalGraphBraneAttachment
  Pairwise.NativeCylindricalGraph Pairwise.NativeCylindricalOriginalEnds
  Pairwise.NativeCylindricalReindex Pairwise.NativeCylindricalMemberCapAssembly
  Unconditional.ContinuationWeight Unconditional.OrdinaryStage
  Unconditional.CylindricalEndData Unconditional.CylindricalEndData.Boundary

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Vertex" => graphBranes G φ Floer.V2.Label.vertex
local notation "VertexModel" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))

local notation "Λ" => HilbertParameters
local notation "Triple" => Λ × Λ × Λ

/-- A common residual intersection suffices even on the diagonal of
the product. The same tuple works for every specified stage. -/
theorem exists_compact_triple {ι : Type} [Finite ι] (f g h : ι → HilbertParameters → Prop)
    (hf : ∀ i, ∀ᶠ c in residual HilbertParameters, f i c)
    (hg : ∀ i, ∀ᶠ c in residual HilbertParameters, g i c)
    (hh : ∀ i, ∀ᶠ c in residual HilbertParameters, h i c)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ c ∈ Metric.ball (0 : Triple) ρ, ∀ i, f i c.1 ∧ g i c.2.1 ∧ h i c.2.2 := by
  let Rg := fun i c ↦ f i c ∧ g i c ∧ h i c
  have hr (i : ι) : ∀ᶠ c in residual HilbertParameters, Rg i c :=
    (hf i).and ((hg i).and (hh i))
  obtain ⟨c,hc,hmem⟩ := (JainFirst.dense_residual_forall (regular := Rg) hr).2.exists_mem_open
    (Metric.isOpen_ball (x := (0 : HilbertParameters)) (ε := ρ)) ⟨0,Metric.mem_ball_self hρ⟩
  refine ⟨(c,c,c),?_,hc⟩
  change dist (c,c,c) ((0 : HilbertParameters),(0 : HilbertParameters),(0 : HilbertParameters)) < ρ
  simp only [Prod.dist_eq, max_self]
  exact Metric.mem_ball.mp hmem

/-- For any finite list of proper stages, use the six supplied members
at each stage. The forward maps go from the auxiliary spheres to their
respective comparison data and from the ordinary torus to the auxiliary
torus. No comparison parameter or endpoint is chosen again. -/
theorem exists_regular_compact_parameter
    (edge : E) {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
    {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
    {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
    (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
    {δ : ℝ}
    (hSpec : CompactMemberSpectralWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)
    (hRate : CompactMemberRateWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)
    (p : HilbertParameters)
    (hEnd : EndTupleRegular G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q p δ)
    {axes : D → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters}
    (P₀ : OrdinaryStageFamily G φ axes F aL)
    (hWeight : OrdinaryStageAllStagesAdmissible G φ P₀ δ)
    {rate : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    (hw : StageWeight G φ P₀ δ) (hReg : AllStripsRegular G φ P₀ hw)
    {ι : Type} [Finite ι] (stages : ι → {s : Finset E // edge ∉ s})
    {image : ι → StripData (sphereProductForm (Dart E))}
    (RU : ∀ i, CompactContinuationFamily (E := E)
      (Q.data p (endIndex edge (stages i).val 1)) (P₀.data (stages i).val))
    (IU : ∀ i, CompactContinuationFamily (E := E)
      (P₀.data (stages i).val) (Q.data p (endIndex edge (stages i).val 1)))
    (RO : ∀ i, CompactContinuationFamily (E := E)
      (Q.data p (endIndex edge (stages i).val 0)) (image i))
    (IO : ∀ i, CompactContinuationFamily (E := E)
      (image i) (Q.data p (endIndex edge (stages i).val 0)))
    (IW : ∀ i, CompactContinuationFamily (E := E)
      (P₀.data (insert edge (stages i).val)) (Q.data p (endIndex edge (stages i).val 2)))
    (RW : ∀ i, CompactContinuationFamily (E := E)
      (Q.data p (endIndex edge (stages i).val 2)) (P₀.data (insert edge (stages i).val)))
    (bu bu' bo bo' bt bt' : ι → HilbertParameters)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ c ∈ Metric.ball (0 : Triple) ρ, ∀ i : ι,
      let s := (stages i).val
      let U₀ := nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s 1)
      let O₀ := nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s 0)
      CompactFibreRegular Vertex U₀ (RU i) (IU i) (bu i) (bu' i) δ
        G.vertexConstraint U₀.support c.1 ∧
      CompactFibreRegular Vertex O₀ (RO i) (IO i) (bo i) (bo' i) δ
        G.vertexConstraint O₀.support c.2.1 ∧
      CompactFibreRegular Vertex (nativeStageBrane (insert edge s))
        (IW i) (RW i) (bt i) (bt' i) δ G.vertexConstraint (edgeStage (insert edge s)) c.2.2 := by
  let upper := fun i k ↦ nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge
    (endIndex edge (stages i).val k)
  refine exists_compact_triple
    (fun i ↦ CompactFibreRegular Vertex (upper i 1) (RU i) (IU i) (bu i) (bu' i) δ
      G.vertexConstraint (upper i 1).support)
    (fun i ↦ CompactFibreRegular Vertex (upper i 0) (RO i) (IO i) (bo i) (bo' i) δ
      G.vertexConstraint (upper i 0).support)
    (fun i ↦ CompactFibreRegular Vertex (nativeStageBrane (insert edge (stages i).val))
      (IW i) (RW i) (bt i) (bt' i) δ G.vertexConstraint (edgeStage (insert edge (stages i).val)))
    ?_ ?_ ?_ hρ
  · intro i
    exact residual_selected_sphere G φ edge hQ hSpec hRate p _ hEnd (stages i).val 1 rfl
      (RU i) (IU i) (bu i) (bu' i)
  · intro i
    exact residual_selected_sphere G φ edge hQ hSpec hRate p _ hEnd (stages i).val 0 rfl
      (RO i) (IO i) (bo i) (bo' i)
  · intro i
    exact residual_selected_torus G φ P₀ hWeight (insert edge (stages i).val) hPacket hw hReg
      (IW i) (RW i) (bt i) (bt' i)

end JainFirst.Unconditional.RelativeParameterRegularity
