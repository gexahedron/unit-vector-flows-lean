module

public import JainFirst.Unconditional.RootedBoundaryExhaustion.SourceIndex
public import JainFirst.Unconditional.OutputRootAlignment.Main
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.PaperProperTrineFullFaces
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.PaperBaseFullFace
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.PaperStage
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.PaperTrine
public import JainFirst.Pairwise.NativeBaseStageRelativeRetainedRegistration
public import JainFirst.Unconditional.Extraction.FaceAssembly
import all JainFirst.Unconditional.Extraction.FaceAssembly

/-!
# Every given anchored unary boundary limit is its designated face

The given quotient is retained. The source index is derived pointwise
from actual admissibility, and the same-gauge output condition supplies
the original outgoing-root slot needed in the bubbled branch. Existing
rooted geometric identification gives equality in the unchanged quotient;
no raw convergence transport to a different representative is used.

This is the anchored G3-X implication at the original unary scopes. It
changes neither the old weak convergence nor any acceptance interface.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RootedBoundaryExhaustion

open Floer Floer.V4 NativeInterface.V2 Analysis
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open _root_.JainFirst.Pairwise.NativeBaseStage
open _root_.JainFirst.Pairwise.NativeBaseStageRetained
open _root_.JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov
open _root_.JainFirst.Pairwise.NativeBaseStageRelativeRetainedPacket
open _root_.JainFirst.Pairwise.NativeOrdinaryCoherentIndex
open NativeInteriorCharts Extraction OrdinaryStage SelectedWeight StageRegularity
open DesignatedDiscLimitClassification OutputRootAlignment

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section General

variable {A H M O : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [TopologicalSpace H] {I : ModelWithCorners ℝ A H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- The anchored replacement of the given-boundary implication at one
original unary pair. It asserts equality of the supplied quotient with
its assigned face, rather than existence of another convergent limit. -/
def AnchoredUnaryBoundaryExhaustion
    (D : NativeInterface.Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)
    (μ : ∀ a, DiscClass (L a) → ℤ) (hU : UnaryComponentStable D J)
    (stat : ∀ n (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))),
      Floer.V2.StationaryBubbles D J μ n X x z → FullBuilding D J)
    (a b : O) : Prop :=
  ∀ (input output : D.Generators a b) (B : NativeInterface.RelativeClass L)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b input) output)
    (lim : FullBuilding D J),
    (∀ n, u n ∈ admissible D ![a, b] (unaryInputs D a b input) output B) →
    OutputAnchoredFullConverges D J u lim → 0 < lim.out.val.edges →
    ∃ f : NativeInterface.CodimensionOneFaces D J μ ![a, b] (unaryInputs D a b input) output,
      faceMap D J μ hU stat 1 ![a, b] (unaryInputs D a b input) output f = lim

end General

section Ordinary

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε rate δ cap : ℝ}
  {F : TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL) (hw : StageWeight G φ P δ)

/-- All ordinary stages, including the protected empty stage: each
positive-edge anchored limit of the actual class-B stratum equals the
assigned face of that SAME member, packet, weight and base product. -/
theorem ordinary_anchored_given_boundary_is_face
    (hRegular : RetainedRegular G φ P hw)
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hRelative : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    (hCap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap)
    (Q : ∀ (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o),
      RetainedBaseProductChoice G φ F aL P δ i o u)
    (hQ : RetainedBaseRelativeEvidence G φ F aL P Q)
    {s : Finset E} {input output : mixedStageChord G (P.data s) s}
    {B : NativeInterface.RelativeClass (mixedStageLabels G)}
    (u : ℕ → (NativeRetainedUnaryGeometry.Stage.geometry G φ P s).Configurations
      ![none, some s]
      (unaryInputs (NativeRetainedUnaryGeometry.Stage.geometry G φ P s) none (some s) input) output)
    {lim : FullBuilding (NativeRetainedUnaryGeometry.Stage.geometry G φ P s)
      (NativeRetainedUnaryGeometry.Stage.boundaryStructure (E := E))}
    (hadm : ∀ n, u n ∈ admissible (NativeRetainedUnaryGeometry.Stage.geometry G φ P s)
      ![none, some s]
      (unaryInputs (NativeRetainedUnaryGeometry.Stage.geometry G φ P s) none (some s) input) output B)
    (h : OutputAnchoredFullConverges (NativeRetainedUnaryGeometry.Stage.geometry G φ P s)
      (NativeRetainedUnaryGeometry.Stage.boundaryStructure (E := E)) u lim)
    (hEdge : 0 < lim.out.val.edges) :
    ∃ f : NativeInterface.CodimensionOneFaces (NativeRetainedUnaryGeometry.Stage.geometry G φ P s)
      (NativeRetainedUnaryGeometry.Stage.boundaryStructure (E := E))
      (NativeRetainedUnaryGeometry.Stage.boundaryMaslov G φ) ![none, some s]
      (unaryInputs (NativeRetainedUnaryGeometry.Stage.geometry G φ P s) none (some s) input) output,
      faceMap (NativeRetainedUnaryGeometry.Stage.geometry G φ P s)
        (NativeRetainedUnaryGeometry.Stage.boundaryStructure (E := E))
        (NativeRetainedUnaryGeometry.Stage.boundaryMaslov G φ)
        (NativeRetainedUnaryGeometry.Stage.componentStable G φ P s)
        (DiscFaceBuildings.stageDiscFaceBuilding G φ P s) 1 ![none, some s]
        (unaryInputs (NativeRetainedUnaryGeometry.Stage.geometry G φ P s) none (some s) input)
        output f = lim := by
  have hFull := full_forget h
  have hRoot := full_root_output h
  have hIndex : ∀ n, retainedIndex G φ F aL P hw Q
      (NativeRetainedUnaryGeometry.Stage.toStrip G φ P s input output (u n)).val = 2 :=
    fun n ↦ ordinary_admissible_actual_index_two G φ P hw hRegular hPacket hCap hδcap Q
      (u n) (hadm n)
  by_cases hBubble : HasNativeBubbles lim
  · by_cases hs : s = ∅
    · subst s
      obtain ⟨_, f, hf⟩ := PaperStage.base_full_bubbled_limit_is_designated_disc_face G φ P
        hPacket hRelative hCap hδcap Q hFull hBubble hRoot
        (fun n ↦ by simpa only [retainedIndex_base] using hIndex n)
      exact ⟨Sum.inr f, hf.symm⟩
    · obtain ⟨_, f, hf⟩ := PaperStage.proper_full_bubbled_limit_is_designated_disc_face G φ P
        hw hRegular hs hFull hBubble hRoot
        (fun n ↦ by simpa only [retainedIndex_proper G φ F aL P hw Q hs] using hIndex n)
      exact ⟨Sum.inr f, hf.symm⟩
  · obtain ⟨f, hf, _⟩ :=
      (DesignatedBrokenPairLimits.stage_full_bubbleFree_boundary_positive_face G φ P hw hRegular
        hPacket hCap hδcap Q hQ hFull hIndex).1 ⟨hEdge, hBubble⟩
    exact ⟨Sum.inl f, hf.symm⟩

end Ordinary

section Trine

variable {ε rate δ : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
  (F : TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)

/-- The original local-S member: admissibility supplies the exact source
indices, and the same given anchored boundary quotient is its assigned
positive or stationary-disc face. No new profile or packet is selected. -/
theorem trine_anchored_given_boundary_is_face
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    (hRelative : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    {input output : HamiltonianChord (F.data aL) globalTrine globalEquators}
    {B : NativeInterface.RelativeClass (stripLabels globalTrine globalEquators)}
    (u : ℕ → (NativeRetainedUnaryGeometry.Trine.geometry F aL).Configurations ![false, true]
      (unaryInputs (NativeRetainedUnaryGeometry.Trine.geometry F aL) false true input) output)
    {lim : FullBuilding (NativeRetainedUnaryGeometry.Trine.geometry F aL)
      NativeRetainedUnaryGeometry.Trine.boundaryStructure}
    (hadm : ∀ n, u n ∈ admissible (NativeRetainedUnaryGeometry.Trine.geometry F aL) ![false, true]
      (unaryInputs (NativeRetainedUnaryGeometry.Trine.geometry F aL) false true input) output B)
    (h : OutputAnchoredFullConverges (NativeRetainedUnaryGeometry.Trine.geometry F aL)
      NativeRetainedUnaryGeometry.Trine.boundaryStructure u lim)
    (hEdge : 0 < lim.out.val.edges) :
    ∃ f : NativeInterface.CodimensionOneFaces (NativeRetainedUnaryGeometry.Trine.geometry F aL)
      NativeRetainedUnaryGeometry.Trine.boundaryStructure NativeRetainedUnaryGeometry.Trine.boundaryMaslov
      ![false, true]
      (unaryInputs (NativeRetainedUnaryGeometry.Trine.geometry F aL) false true input) output,
      faceMap (NativeRetainedUnaryGeometry.Trine.geometry F aL)
        NativeRetainedUnaryGeometry.Trine.boundaryStructure NativeRetainedUnaryGeometry.Trine.boundaryMaslov
        (NativeRetainedUnaryGeometry.Trine.componentStable F aL)
        (DiscFaceBuildings.trineDiscFaceBuilding F aL) 1 ![false, true]
        (unaryInputs (NativeRetainedUnaryGeometry.Trine.geometry F aL) false true input) output f = lim := by
  have hFull := full_forget h
  have hRoot := full_root_output h
  have hSource := fun n ↦ trine_admissible_actual_index_two F aL hPacket (u n) (hadm n)
  by_cases hBubble : HasNativeBubbles lim
  · obtain ⟨_, f, hf⟩ := PaperTrine.trine_full_bubbled_limit_is_designated_disc_face hε hπ F aL
      hPacket hRelative hFull hBubble hRoot hSource
    exact ⟨Sum.inr f, hf.symm⟩
  · obtain ⟨f, hf, _⟩ :=
      (DesignatedBrokenPairLimits.trine_full_bubbleFree_boundary_positive_face hε hπ F aL
        hPacket hFull hSource).1 ⟨hEdge, hBubble⟩
    exact ⟨Sum.inl f, hf.symm⟩

end Trine

end JainFirst.Unconditional.RootedBoundaryExhaustion
