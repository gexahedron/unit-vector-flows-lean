module

public import JainFirst.Unconditional.ContinuationBubbles.CompactSelectedWindows
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.FixedPhysicalGraphEnergy
import all JainFirst.StripCompactnessRescaling
import all JainFirst.Floer.Strip

/-! Exact local analytic input on the original compact selected strips:
the central comparison uses its own Hamiltonian, and both escaped levels
use the literal transverse Hamiltonian from the original end collar.
The mass of the shifted complex source is the original physical mass. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable ContinuationEndWindowPassage
  ContinuationCentralEquationPassage ContinuationCentralSmallEnergy StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7200000
set_option maxRecDepth 4096

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "I" => sphereProductModel (Dart E)
local notation "Ω" => (sphereProductForm (Dart E))
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)
local notation "ι" => sphereProductInclusion (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IG" => ModelWithCorners.prod IR I
local notation "L" => Complex.equivRealProdCLM

variable {D : Floer.ContinuationData (sphereProductForm (Dart E))} {L₀ L₁ : Set (Dart E → UnitSphere)}
  {input output : C(ChordInterval, Dart E → UnitSphere)}

theorem compact_bubble_native_embedding :
    IsSmoothEmbedding I 𝓘(ℝ, Dart E → Vec3) ∞ ι :=
  ⟨sphereProductInclusion_isImmersion (Dart E),(sphereProductInclusion_isometry (Dart E)).isEmbedding⟩

/-- Original selected graphs, in each family's actual horizontal
coordinates; the second component is not selected anew. -/
def compactSelectedPhysicalGraph
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (n : ℕ) : ℂ → R2 × X :=
  fixedPhysicalGraph (selectedBubbleWindowMap u σ a n) ∘ L

theorem compact_bubble_window_smooth
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (n : ℕ) :
    ContMDiffOn IR I ∞ (selectedBubbleWindowMap u σ a n) closedStrip :=
  (u (σ n)).compactStripShift_smooth (a n)

theorem compact_bubble_window_graph_smooth
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (n : ℕ) :
    ContMDiffOn IC IG ∞ (compactSelectedPhysicalGraph u σ a n) complexStrip := by
  have hL : ContMDiff IC IR ∞ L := Complex.equivRealProdCLM.contDiff.contMDiff
  unfold compactSelectedPhysicalGraph fixedPhysicalGraph
  exact (contMDiff_id.contMDiffOn.prodMk (compact_bubble_window_smooth u σ a n)).comp
    hL.contMDiffOn (fun _ hz ↦ hz)

theorem compact_bubble_window_trace
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (n : ℕ) (z : ℂ) (upper : Bool)
    (hz : z.im = if upper then 1 else 0) :
    (compactSelectedPhysicalGraph u σ a n z).2 ∈ (if upper then L₁ else L₀) := by
  cases upper
  · change selectedBubbleWindowMap u σ a n (L z) ∈ L₀
    exact shifted_at_lower (u (σ n)) (A := univ) («L» := L₀) (fun _ _ ↦ rfl) (a n)
      (z := L z) hz (mem_univ _)
  · change selectedBubbleWindowMap u σ a n (L z) ∈ L₁
    exact shifted_at_upper (u (σ n)) (A := univ) («L» := L₁) (fun _ _ ↦ rfl) (a n)
      (z := L z) hz (mem_univ _)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_bubble_native_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_bubble_native_embedding

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_bubble_window_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_bubble_window_smooth

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_bubble_window_graph_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_bubble_window_graph_smooth

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_bubble_window_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_bubble_window_trace
