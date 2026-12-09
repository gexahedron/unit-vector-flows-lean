module

public import JainFirst.Unconditional.ContinuationJets.C0Smooth
public import JainFirst.Unconditional.ContinuationJets.ComponentValues
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.MovingGraphData

/-!
# Physical jets of the untranslated moving-boundary component

The original moving graph gauge is applied to the same maps and their limit.
Its compact-local uniform continuity follows from the value convergence; no
global target confinement or derivative bound is an extra premise. The
physical readout is the inverse of that very gauge, so the conclusion refers
to the original physical maps, for either direction of the moving problem.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationJets

open Floer ContinuationCentralSmallEnergy ContinuationCentralEquationPassage
  JainFirst.Pairwise JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)

/-- A fixed continuous graph transform preserves closed-strip local uniform
convergence of continuous maps. A common compact target is derived on each
compact source window, including all original sequence indices. -/
theorem continuous_graph_transform_locallyUniformly
    {M Y : Type*} [UniformSpace M] [PseudoMetricSpace Y]
    {T : R2 × M → Y} (hT : Continuous T)
    {u : ℕ → R2 → M} {v : R2 → M}
    (hu : ∀ n, ContinuousOn (u n) Floer.closedStrip) (hv : ContinuousOn v Floer.closedStrip)
    (hval : TendstoLocallyUniformlyOn u v atTop Floer.closedStrip) :
    TendstoLocallyUniformlyOn (fun n z ↦ T (z, u n z))
      (fun z ↦ T (z, v z)) atTop Floer.closedStrip := by
  apply locallyUniformOn_closedStrip_of_compact
  intro A hA hAS
  obtain ⟨K, hK, huK, hvK⟩ :=
    exists_compact_target_of_locallyUniformlyOn hA hAS hu hv hval
  have h := graph_values_on_compact hA hK (Subset.refl A) hT huK hvK (hval.mono hAS)
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hA).1 h.2.2.2

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
  {F : Type} [Fintype F]
  {E₀ H₀ N₀ E₁ H₁ N₁ : Type}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

local notation "M" => CobordismFixedBoundaryAmbient (F → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel F))
local notation "IG" => ModelWithCorners.prod IR I
local notation "form" => (nativeLiftedCollarForm.prod (sphereProductForm F))
local notation "Y" => ((ℂ × (Vec3 × Vec3)) × (F → Vec3))
local notation "ιg" => (Prod.map (id : R2 → R2) (cobordismFixedBoundary_fullAmbientInclusion F))

/-- For the original moving problem in either direction, locally uniform
physical values imply every physical chart jet on every compact closed-strip
window. The original source is untranslated and the original graph gauge is
read back exactly. -/
theorem native_moving_jets_of_locallyUniformly
    (hf : SmoothTwoForm.IsNondegenerate form) (D : ContinuationData form)
    {Klabel : Set ((UnitSphere × UnitSphere) × (F → UnitSphere))}
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hf.IsLagrangianEmbedding I₀ j₀) (hj₁ : hf.IsLagrangianEmbedding I₁ j₁)
    (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
    (hLower : range j₀ = cobordismFixedBoundaryLower W.outgoingProfile Klabel)
    {input output : C(ChordInterval, M)}
    (u : ℕ → ContinuationStrip D
      (fun s ↦ cobordismFixedBoundaryLower (movingProfile W forward s) Klabel)
      (fun _ ↦ range j₁) input output)
    {v : R2 → M} (hv : ContinuousOn v Floer.closedStrip)
    (hval : TendstoLocallyUniformlyOn (fun n ↦ stripMap (u n).map) v atTop Floer.closedStrip) :
    ∀ p (A : Set R2), IsCompact A →
      A ⊆ Floer.closedStrip ∩ v ⁻¹' (extChartAt I p).source → ∀ k,
      TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ stripMap (u n).map) Floer.closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) Floer.closedStrip) atTop A := by
  let G := physicalGraphGauge (F := F) W forward
  let w (n : ℕ) := inversePhysicalSourceGraph W forward (stripMap (u n).map)
  let wLim := inversePhysicalSourceGraph W forward v
  let P : R2 × M → M := fun q ↦ (G q).2
  have hP : ContMDiff IG I ∞ P := contMDiff_snd.comp G.contMDiff
  have he : Isometry ιg :=
    isometry_id.prodMap (CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry F)
  have he' : IsImmersion IG 𝓘(ℝ, R2 × Y) ∞ ιg :=
    source_graph_embedding_isImmersion (cobordismFixedBoundary_fullAmbientInclusion F).isImmersion
  have hw (n : ℕ) : ContMDiffOn IR IG ∞ (w n) Floer.closedStrip :=
    inversePhysicalSourceGraph_smooth W forward (u n).smooth
  have hvG : ContinuousOn wLim Floer.closedStrip :=
    G.symm.contMDiff.continuous.comp_continuousOn (continuous_id.continuousOn.prodMk hv)
  have hGraph : TendstoLocallyUniformlyOn w wLim atTop Floer.closedStrip :=
    continuous_graph_transform_locallyUniformly G.symm.contMDiff.continuous
      (fun n ↦ (u n).smooth.continuousOn) hv hval
  have hLocal : ∀ A : Set R2, IsCompact A → ∀ᶠ n in atTop,
      (∀ z ∈ openStrip ∩ A, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((continuationGaugedGraphACS W forward hf D).almostComplexStructureAt (w n z))
        (mfderiv IR IG (w n) z).toLinearMap) ∧
      (∀ z ∈ Floer.closedStrip ∩ A, z.2 = 0 →
        w n z ∈ {q : R2 | q.2 = 0} ×ˢ range j₀) ∧
      (∀ z ∈ Floer.closedStrip ∩ A, z.2 = 1 →
        w n z ∈ {q : R2 | q.2 = 1} ×ˢ range j₁) := by
    intro A _
    apply Eventually.of_forall
    intro n
    refine ⟨fun z hz ↦ inversePhysicalSourceGraph_equation W forward hf (u n) hz.1, ?_, ?_⟩
    · intro z _ hz
      rw [hLower]
      exact inversePhysicalSourceGraph_lower W forward (u n) hz
    · intro z _ hz
      exact inversePhysicalSourceGraph_upper W forward (u n) hz
  have h := graph_readout_jets_of_locallyUniformly hf (continuationGaugedGraphACS W forward hf D)
    (gaugedGraphACS_horizontal W forward hf D) (gaugedGraphACS_vertical_tame W forward hf D)
    hj₀ hj₁ hc₀ hc₁ he he' hP hw hvG hGraph hLocal
  have hRead (f : R2 → M) : P ∘ inversePhysicalSourceGraph W forward f = f := by
    funext z
    exact congrArg Prod.snd (inversePhysicalSourceGraph_recover W forward f z)
  have hW (n : ℕ) : P ∘ w n = stripMap (u n).map := hRead _
  have hWL : P ∘ wLim = v := hRead _
  simpa only [← Function.comp_assoc, hW, hWL] using h

end JainFirst.Unconditional.ContinuationJets
