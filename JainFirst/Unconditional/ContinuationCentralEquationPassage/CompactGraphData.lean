module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.FixedPhysicalGraphEnergy
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.CompactGraphTame
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.GraphProductLabels
public import JainFirst.GraphNativeStripConcentration
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.TameGraphWindow
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.GraphValues
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.GraphGradient
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.GraphEmbedding
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-! Actual graph data for the retained compact continuation problems. The
nonautonomous graph retains its original Hamiltonian, full chords and both
fixed labels. Every compact source window is permitted. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer Floer.V4 ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "R2" => (ℝ × ℝ)
local notation "Ib" => 𝓘(ℝ, R2)

section Ambient

variable (F : Type) [Fintype F]

local notation "M" => (F → UnitSphere)
local notation "I" => sphereProductModel F
local notation "Ig" => ModelWithCorners.prod Ib I

/-- Literal product of the unchanged source plane and the original compact
ambient embedding. -/
def compactNativeGraphEmbedding : R2 × M → R2 × (F → Vec3) :=
  Prod.map (id : R2 → R2) (sphereProductInclusion F)

theorem compactNativeGraphEmbedding_isometry :
    Isometry (compactNativeGraphEmbedding F) :=
  isometry_id.prodMap (sphereProductInclusion_isometry F)

theorem compactNativeGraphEmbedding_isImmersion :
    IsImmersion Ig 𝓘(ℝ, R2 × (F → Vec3)) ∞ (compactNativeGraphEmbedding F) :=
  source_graph_embedding_isImmersion (sphereProductInclusion_isImmersion F)

theorem compactNativeGraphEmbedding_contMDiff :
    ContMDiff Ig 𝓘(ℝ, R2 × (F → Vec3)) ∞ (compactNativeGraphEmbedding F) :=
  (compactNativeGraphEmbedding_isImmersion F).contMDiff

omit [Fintype F] in
theorem compactNativeGraphEmbedding_read (w : R2 → M) (z : R2) :
    compactNativeGraphEmbedding F (fixedPhysicalGraph w z) = (z, sphereProductInclusion F (w z)) := rfl

end Ambient

section Native

variable {E H M B₀ H₀ N₀ B₁ H₁ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} 
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {j₀ : N₀ → M} {j₁ : N₁ → M} {input output : C(ChordInterval, M)}

local notation "Ig" => ModelWithCorners.prod Ib I

omit [FiniteDimensional ℝ E] [TopologicalSpace N₀] [TopologicalSpace N₁] in
/-- The actual graph is smooth on the whole closed source strip. -/
theorem native_fixed_graph_smooth
    (u : ContinuationStrip D (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output) :
    ContMDiffOn Ib Ig ∞ (fixedPhysicalGraph (stripMap u.map)) closedStrip :=
  contMDiff_id.contMDiffOn.prodMk u.smooth

omit [FiniteDimensional ℝ E] [TopologicalSpace N₀] [TopologicalSpace N₁] in
/-- The native lower trace belongs to the literal product label at height zero. -/
theorem native_fixed_graph_lower
    (u : ContinuationStrip D (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output)
    {z : R2} (hz : z.2 = 0) :
    fixedPhysicalGraph (stripMap u.map) z ∈ range (Prod.map (graphBoundaryLine 0) j₀) := by
  rw [graphProductLabel_range]
  refine ⟨hz, ?_⟩
  simpa [fixedPhysicalGraph,stripMap,hz,chordParameter] using u.atLower (stripParameter z.1)

omit [FiniteDimensional ℝ E] [TopologicalSpace N₀] [TopologicalSpace N₁] in
/-- The native upper trace belongs to the literal product label at height one. -/
theorem native_fixed_graph_upper
    (u : ContinuationStrip D (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output)
    {z : R2} (hz : z.2 = 1) :
    fixedPhysicalGraph (stripMap u.map) z ∈ range (Prod.map (graphBoundaryLine 1) j₁) := by
  rw [graphProductLabel_range]
  refine ⟨hz, ?_⟩
  simpa [fixedPhysicalGraph,stripMap,hz,chordParameter] using u.atUpper (stripParameter z.1)

omit [TopologicalSpace N₀] [TopologicalSpace N₁] in
/-- The graph equation is exactly the original fixed member, with its source
dependence and Hamiltonian unchanged. -/
theorem native_fixed_graph_equation (hf : form.IsNondegenerate)
    (u : ContinuationStrip D (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output)
    {z : R2} (hz : z ∈ openStrip) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((continuationPhysicalGraphACS hf D).almostComplexStructureAt
        (fixedPhysicalGraph (stripMap u.map) z))
      (mfderiv Ib Ig (fixedPhysicalGraph (stripMap u.map)) z).toLinearMap :=
  continuation_physical_graph_equation hf u hz

omit [FiniteDimensional ℝ E] [TopologicalSpace N₀] [TopologicalSpace N₁] in
/-- A compact target confinement becomes product confinement on any supplied
source window. There is no fixed bound on its horizontal centre or radius. -/
theorem native_fixed_graph_confined
    (u : ContinuationStrip D (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output)
    {A S : Set R2} {K : Set M} (hSA : S ⊆ A) (hSs : S ⊆ closedStrip)
    (hK : MapsTo (stripMap u.map) closedStrip K) :
    MapsTo (fixedPhysicalGraph (stripMap u.map)) S (A ×ˢ K) :=
  fun _ hz ↦ ⟨hSA hz,hK (hSs hz)⟩

/-- Geometry package for every compact source window of the original fixed
continuation member. One genuinely tame open graph region contains the whole
confined graph, and its two labels are the original labels multiplied by the
literal horizontal source lines. -/
theorem native_fixed_graph_tame_window (hf : form.IsNondegenerate)
    (hj₀ : hf.IsLagrangianEmbedding I₀ j₀) (hj₁ : hf.IsLagrangianEmbedding I₁ j₁)
    (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K) :
    ∃ (C : ℝ) (hC : 0 < C) (U : Opens (R2 × M)),
      A ×ˢ K ⊆ U ∧
      (∀ p ∈ U, ∀ v : TangentSpace Ig p, v ≠ 0 →
        0 < ((graphPlaneForm C hC.ne').prod form).eval₂ p v
          (continuationPhysicalGraphACS hf D p v)) ∧
      (((graphPlane_nondegenerate C hC.ne').prod hf).IsLagrangianEmbedding
        (𝓘(ℝ).prod I₀) (Prod.map (graphBoundaryLine 0) j₀)) ∧
      (((graphPlane_nondegenerate C hC.ne').prod hf).IsLagrangianEmbedding
        (𝓘(ℝ).prod I₁) (Prod.map (graphBoundaryLine 1) j₁)) ∧
      IsClosed (range (Prod.map (graphBoundaryLine 0) j₀)) ∧
      IsClosed (range (Prod.map (graphBoundaryLine 1) j₁)) := by
  obtain ⟨C,hC,U,hU,hTame⟩ := exists_tame_open_neighborhood_of_confined_graph
    form (continuationPhysicalGraphACS hf D)
    (physicalGraph_horizontal hf D) (physicalGraph_vertical_tame hf D) (hA.prod hK)
  exact ⟨C,hC,U,hU,hTame,
    graphProductLabel_isLagrangian C hC.ne' 0 hf hj₀,
    graphProductLabel_isLagrangian C hC.ne' 1 hf hj₁,
    graphProductLabel_closed 0 hc₀,graphProductLabel_closed 1 hc₁⟩

end Native

section CompactUpgrade

variable {F : Type} [Fintype F]
  {B₀ H₀ N₀ B₁ H₁ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

local notation "M" => (F → UnitSphere)
local notation "I" => sphereProductModel F
local notation "Ig" => ModelWithCorners.prod Ib I
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM
local notation "form" => sphereProductForm F

/-- The actual native fixed compact continuation member upgrades on every
bounded open source window. Only its original embedded first derivatives
are required; all higher boundary derivatives are proved by its graph equation. -/
theorem compact_native_window_smooth_and_jets
    (hf : SmoothTwoForm.IsNondegenerate (sphereProductForm F))
    {D : ContinuationData form} {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hf.IsLagrangianEmbedding I₀ j₀) (hj₁ : hf.IsLagrangianEmbedding I₁ j₁)
    (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
    {input output : C(ChordInterval, M)}
    (u : ℕ → ContinuationStrip D (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output)
    {v : R2 → M} {A V : Set R2} {K : Set M}
    (hA : IsCompact A) (hV : IsOpen V) (hVA : closedStrip ∩ V ⊆ A)
    (hK : IsCompact K) (hConf : ∀ n, MapsTo (stripMap (u n).map) closedStrip K)
    (hvK : MapsTo v (closedStrip ∩ V) K) (hv : ContinuousOn v (closedStrip ∩ V))
    (hval : TendstoLocallyUniformlyOn (fun n ↦ stripMap (u n).map) v atTop (closedStrip ∩ V))
    (hgrad : ∀ Q : Set ℂ, IsCompact Q → Q ⊆ StripCompactness.complexStrip ∩ L ⁻¹' V →
      ∃ B, ∀ n, ∀ q ∈ L '' Q,
        ‖fderivWithin ℝ (sphereProductInclusion F ∘ stripMap (u n).map) closedStrip q‖ ≤ B) :
    ContMDiffOn IC I ∞ (v ∘ L) (StripCompactness.complexStrip ∩ L ⁻¹' V) ∧
    ∀ (p : M) (k : ℕ), TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ stripMap (u n).map ∘ L)
        StripCompactness.complexStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v ∘ L) StripCompactness.complexStrip) atTop
      ((StripCompactness.complexStrip ∩ L ⁻¹' V) ∩ (v ∘ L) ⁻¹' (extChartAt I p).source) := by
  let w (n : ℕ) := fixedPhysicalGraph (stripMap (u n).map)
  let wv := fixedPhysicalGraph v
  obtain ⟨hKG,hwK,hvG,hvGval⟩ := literal_graph_values_on_compact hA hK hVA
    (fun n ↦ (hConf n).mono_left inter_subset_left) hvK hval
  have hw (n : ℕ) : ContMDiffOn Ib Ig ∞ (w n) (closedStrip ∩ V) :=
    (native_fixed_graph_smooth (u n)).mono inter_subset_left
  have hvGcont : ContinuousOn wv (closedStrip ∩ V) := continuous_id.continuousOn.prodMk hv
  have hEq (n : ℕ) (z : R2) (hz : z ∈ openStrip ∩ V) :=
    native_fixed_graph_equation hf (u n) hz.1
  have htr₀ (n : ℕ) (z : R2) (_ : z ∈ closedStrip ∩ V) (hz : z.2 = 0) :
      w n z ∈ {q : R2 | q.2 = 0} ×ˢ range j₀ := by
    rw [← graphProductLabel_range]
    exact native_fixed_graph_lower (u n) hz
  have htr₁ (n : ℕ) (z : R2) (_ : z ∈ closedStrip ∩ V) (hz : z.2 = 1) :
      w n z ∈ {q : R2 | q.2 = 1} ×ˢ range j₁ := by
    rw [← graphProductLabel_range]
    exact native_fixed_graph_upper (u n) hz
  have hg (Q : Set ℂ) (hQ : IsCompact Q)
      (hQS : Q ⊆ StripCompactness.complexStrip ∩ L ⁻¹' V) :
      ∃ B, ∀ n, ∀ z ∈ Q, ‖fderivWithin ℝ
        (compactNativeGraphEmbedding F ∘ w n ∘ L) StripCompactness.complexStrip z‖ ≤ B := by
    obtain ⟨B,hB⟩ := embedded_graph_compact_gradient
      (sphereProductInclusion_contMDiff F |>.of_le (by simp))
      (G := id) contDiff_id hK u hConf hQ (fun z hz ↦ (hQS hz).1) (hgrad Q hQ hQS)
    exact ⟨B,hB⟩
  have hh := tame_graph_window_smooth_readback hf (continuationPhysicalGraphACS hf D)
    (physicalGraph_horizontal hf D) (physicalGraph_vertical_tame hf D)
    hj₀ hj₁ hc₀ hc₁ (compactNativeGraphEmbedding_isometry F)
    (compactNativeGraphEmbedding_isImmersion F) (P := Prod.snd) contMDiff_snd
    hV hKG hwK hvG hw hvGcont hvGval hEq htr₀ htr₁ hg
  exact hh

end CompactUpgrade


end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.compactNativeGraphEmbedding_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.compactNativeGraphEmbedding_isometry

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.compactNativeGraphEmbedding_isImmersion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.compactNativeGraphEmbedding_isImmersion

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.native_fixed_graph_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.native_fixed_graph_smooth

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.native_fixed_graph_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.native_fixed_graph_lower

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.native_fixed_graph_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.native_fixed_graph_upper

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.native_fixed_graph_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.native_fixed_graph_equation

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.native_fixed_graph_confined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.native_fixed_graph_confined

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.native_fixed_graph_tame_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.native_fixed_graph_tame_window

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_native_window_smooth_and_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_native_window_smooth_and_jets
