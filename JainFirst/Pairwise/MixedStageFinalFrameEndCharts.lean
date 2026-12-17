module

public import JainFirst.Pairwise.MixedStageRoundData
public import JainFirst.Pairwise.HamiltonianImageStripWeights
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.NativeInterface.V2.Ends
import all TauCeti.Geometry.Manifold.Flow.TimeDependent
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all TauCeti.Geometry.Symplectic.Manifold.TwoForm
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Actual final-frame end charts for the same selected graph height datum

The original Hamiltonian flow moves the true vertex lower support forward
to time one and leaves the upper compact stage fixed. The native pair
nondegeneracy already supplied by the actual simultaneous height selector
gives complementary tangent images there. This constructs genuine centred
symplectic simultaneous-linear-label charts at the actual final endpoints.

The parameterized theorem extends any already selected datum and its own
nondegeneracy proof. The final existence theorem invokes the existing height
selector exactly once and returns that same height and its complete original
certificate together with the charts. No height is selected within a chart
construction, and no claim covers arbitrary degenerate unperturbed zero-H
graph intersections.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace JainFirst.Floer.V4

variable {E H M F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁}
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M} (P : StripData form) (hform : form.IsSymplectic)

include hform

omit [FiniteDimensional ℝ F₀] [IsManifold I₀ ∞ N₀] in
/-- The actual forward Hamiltonian time map preserves the given Lagrangian
embedding, with its given native source model and atlas. -/
theorem chordFlowForward_lagrangianEmbedding {i₀ : N₀ → M}
    (h₀ : hform.isNondegenerate.IsLagrangianEmbedding I₀ i₀) (t : ℝ) :
    hform.isNondegenerate.IsLagrangianEmbedding I₀ (chordFlow P 0 t ∘ i₀) := by
  let ψ : M ≃ₘ⟮I, I⟯ M := timeDependentFlowDiffeomorph
    (chordVectorField_complete P hform.isNondegenerate) (by simp)
    (chordVectorField_smooth P hform.isNondegenerate) 0 t
  have hψ : SmoothForm.mpullback ψ ψ.contMDiff form = form := by
    apply Subtype.ext
    rw [SmoothForm.coe_mpullback]
    exact chordFlow_mpullback P hform 0 t
  exact (ψ.isLagrangianEmbedding_diffeomorph_comp_iff (J := I₀) (f := i₀)
    (hσ := hform.isNondegenerate) (hσ₂ := hform.isNondegenerate) hψ).2 h₀

omit [I.Boundaryless] [FiniteDimensional ℝ F₀] [IsManifold I₀ ∞ N₀]
  [FiniteDimensional ℝ F₁] [IsManifold I₁ ∞ N₁] in
/-- At the actual final endpoint, the derivative of the moved lower
embedding is exactly the transported lower range in native nondegeneracy. -/
theorem chordFlowForward_tangent_isCompl {i₀ : N₀ → M} {i₁ : N₁ → M}
    (hnd : NativeInterface.V2.NondegeneratePair (I₀ := I₀) (I₁ := I₁)
      P hform.isNondegenerate i₀ i₁ (chordFlow P 0))
    (a : N₀) (b : N₁) (hab : chordFlow P 0 1 (i₀ a) = i₁ b) :
    IsCompl (LinearMap.range (mfderiv I₀ I (chordFlow P 0 1 ∘ i₀) a).toLinearMap)
      (LinearMap.range (mfderiv I₁ I i₁ b).toLinearMap) := by
  have hc := hnd.2.2.2 a b hab
  change IsCompl ((mfderiv I₀ I i₀ a).range.map
    (mfderiv I I (chordFlow P 0 1) (i₀ a)).toLinearMap)
    ((mfderiv I₁ I i₁ b).range.map (LinearMap.id : E →ₗ[ℝ] E)) at hc
  rw [Submodule.map_id] at hc
  have hs : ContMDiff I I ∞ (chordFlow P 0 1) :=
    (chordFlow_contMDiff P hform.isNondegenerate).comp
      ((contMDiff_const (c := ((0 : ℝ), (1 : ℝ)))).prodMk contMDiff_id)
  have hd := mfderiv_comp a ((hs (i₀ a)).mdifferentiableAt (by simp))
    ((hnd.1.isImmersion.contMDiff a).mdifferentiableAt (by simp))
  rw [hd, ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp]
  exact hc

variable {C : Type} [AddCommGroup C]
    {χ : CohomologyTwo (ModuleCat.of ℤ C) (TopCat.of M)} {L₀ L₁ : Set M}

/-- The actual inverse-time-one image brane preserves the original character
on same-ended native differences: the existing single endpoint gauge cancels.
No new coefficient lift or background character is chosen. -/
theorem chordFinalFrameStrip_sameEnds_degree_difference [SimplyConnectedSpace M]
    (β₀ : BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) L₀) (ModuleCat.of ℤ C) χ)
    (β₁ : BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) L₁) (ModuleCat.of ℤ C) χ)
    {input output : HamiltonianChord P L₀ L₁} (u v : Strip P input output) :
    PolygonClass.evaluate (X := TopCat.of M) (stripLabels (chordFinalLower P L₀) L₁)
        (chordFinalFrameBranes P hform β₀ β₁)
        ((chordFinalFrameStrip hform u).polygonClass - (chordFinalFrameStrip hform v).polygonClass) =
      PolygonClass.evaluate (X := TopCat.of M) (stripLabels L₀ L₁)
        (stripBoundaryBranes β₀ β₁) (u.polygonClass - v.polygonClass) := by
  obtain ⟨gauge, hg⟩ := exists_chordFinalFrameStrip_endpoint_gauge P hform β₀ β₁
  let old := PolygonClass.evaluate (X := TopCat.of M) (stripLabels L₀ L₁)
    (stripBoundaryBranes β₀ β₁)
  let new := PolygonClass.evaluate (X := TopCat.of M)
    (stripLabels (chordFinalLower P L₀) L₁) (chordFinalFrameBranes P hform β₀ β₁)
  have hu : new (chordFinalFrameStrip hform u).polygonClass - old u.polygonClass =
      gauge input - gauge output := hg u
  have hv : new (chordFinalFrameStrip hform v).polygonClass - old v.polygonClass =
      gauge input - gauge output := hg v
  change new (_ - _) = old (_ - _)
  rw [map_sub, map_sub]
  calc
    _ = (new (chordFinalFrameStrip hform u).polygonClass - old u.polygonClass) -
        (new (chordFinalFrameStrip hform v).polygonClass - old v.polygonClass) +
        (old u.polygonClass - old v.polygonClass) := by abel
    _ = _ := by rw [hu, hv, sub_self, zero_add]

end JainFirst.Floer.V4

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "Mₛ" => (D → UnitSphere)
local notation "nᵥ" => Module.finrank ℝ (V → Fin 3 → ℝ)
local notation "Cᵥ" => BoundaryCoordinates nᵥ

/-- Actual end-chart data on the moved vertex and the unchanged original
compact stage. The symplectic form is the original product form. -/
def MixedStageFinalFrameEndCharts (P : StripData σ) (s : Finset E)
    (g : mixedStageChord G P s) : Prop :=
  ∃ (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Cᵥ) Mₛ Cᵥ ∞)
    (Q : Submodule ℝ Cᵥ),
    g.val chordFinish ∈ ψ.source ∧ ψ (g.val chordFinish) = 0 ∧
    Disjoint (boundaryPlane nᵥ) Q ∧
    (stripEndSymplecticForm nᵥ).IsIsotropic (boundaryPlane nᵥ) ∧
    (stripEndSymplecticForm nᵥ).IsIsotropic Q ∧
    ψ.toOpenPartialHomeomorph.IsImage (chordFinalLower P G.vertexConstraint)
      (boundaryPlane nᵥ) ∧
    ψ.toOpenPartialHomeomorph.IsImage (edgeStage s) Q ∧
    (∀ y ∈ ψ.source, ∀ v w : TangentSpace Iₛ y,
      (σ).eval₂ y v w = stripEndSymplecticForm nᵥ
        (mfderiv Iₛ 𝓘(ℝ, Cᵥ) ψ y v) (mfderiv Iₛ 𝓘(ℝ, Cᵥ) ψ y w)) ∧
    ((chordFinalFrameData P hσ).complexStructure.freezeSmooth 0).chartPushforward
      ψ.toOpenPartialHomeomorph 0 = boundaryStandardComplex nᵥ

/-- Extend the same already selected physical datum using its actual native
nondegeneracy certificate. No new height or independent endpoint datum is chosen. -/
theorem mixedStageFinalFrame_endCharts_of_nondegenerate {P : StripData σ} {s : Finset E}
    (hnd : NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel s)
      P (hσ).isNondegenerate (vertexBraneParam G φ) (nativeStageParam s) (chordFlow P 0))
    (g : mixedStageChord G P s) : MixedStageFinalFrameEndCharts G P s g := by
  let c := Classical.choice (nonempty_mixedStageChordCorner G φ g)
  have hab : chordFlow P 0 1 (vertexBraneParam G φ c.lower) = nativeStageParam s c.upper := by
    rw [c.atLower, c.atUpper]
    exact chord_eq_flow P (hσ).isNondegenerate g chordFinish
  let A := chordFinalFrameData P hσ
  let J := A.complexStructure.freezeSmooth 0
  have hJapply (x : Mₛ) (v : TangentSpace Iₛ x) :
      J.toEndomorphism x v = A.complexStructure.tangentEndomorphism (0, x) v := by
    change (A.complexStructure.freezeSmooth 0).toEndomorphism x v = _
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
    exact A.complexStructure.freeze_apply 0 x v
  have hJ : (σ).Compatible J := by
    refine ⟨?_, ?_⟩
    · unfold SmoothTwoForm.Invariant
      intro x v w
      simpa only [hJapply] using A.invariant 0 x v w
    · unfold SmoothTwoForm.Tames
      intro x v hv
      simpa only [hJapply] using A.tame 0 x v hv
  have hL₀ := chordFlowForward_lagrangianEmbedding P hσ hnd.1 1
  have htrans := chordFlowForward_tangent_isCompl P hσ hnd c.lower c.upper hab
  obtain ⟨ψ, Q, hx, hzero, hdisj, hIso₀, hIso₁, hLower, hUpper, hform, hJzero⟩ :=
    exists_stripEndDarbouxChart hσ hJ hL₀ hnd.2.1 hab htrans
  have hRange : range (chordFlow P 0 1 ∘ vertexBraneParam G φ) =
      chordFinalLower P G.vertexConstraint := by
    change range (chordFlow P 0 1 ∘ vertexBraneParam G φ) =
      chordFlow P 0 1 '' G.vertexConstraint
    rw [Set.range_comp, range_vertexBraneParam G φ]
  have hEnd : (chordFlow P 0 1 ∘ vertexBraneParam G φ) c.lower =
      g.val chordFinish := hab.trans c.atUpper
  refine ⟨ψ, Q, hEnd ▸ hx, hEnd ▸ hzero, hdisj, hIso₀, hIso₁, ?_, ?_, hform, hJzero⟩
  · exact hRange ▸ hLower
  · exact range_nativeStageParam s ▸ hUpper

/-- A single use of the existing simultaneous selector produces the same
height, its full original nondegeneracy/finiteness certificate, and actual
final-frame end charts for every actual chord at every compact stage. To
extend an already fixed selector witness, use the preceding theorem directly. -/
theorem exists_mixedStageFinalFrame_selected_endCharts (reference : StripData σ) :
    ∃ a : D → Vec3, let P := sphereHeightStripData reference a
      (∀ s : Finset E, NondegeneratePair
        (I₀ := Iᵥ) (I₁ := nativeStageModel s) P (hσ).isNondegenerate
        (vertexBraneParam G φ) (nativeStageParam s) (chordFlow P 0)) ∧
      (∀ s : Finset E, Finite (mixedStageChord G P s)) ∧
      ∀ (s : Finset E) (g : mixedStageChord G P s), MixedStageFinalFrameEndCharts G P s g := by
  obtain ⟨a, hnd, hfinite⟩ := exists_mixedStage_nondegenerate_finite_chords G φ reference
  exact ⟨a, hnd, hfinite, fun s g ↦ mixedStageFinalFrame_endCharts_of_nondegenerate G φ (hnd s) g⟩

end JainFirst.Pairwise
