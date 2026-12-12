module

public import JainFirst.Unconditional.MovingHomotopyLevels.Physical
public import JainFirst.Unconditional.MovingHomotopyLevels.Profile
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff
import all JainFirst.StripCompactnessRescaling

/-! Read every member and both boundary curves on expanding windows. Outside concentration the same selected sequence converges smoothly at all orders. -/

@[expose] public noncomputable section

open MeasureTheory Bundle Filter Function Manifold Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.MovingHomotopyLevels

open _root_.JainFirst.Pairwise hiding closedStrip
open ContinuationHomotopySmallEnergy Floer Floer.V4 Pairwise.GraphTrace
  Pairwise.NativeCylindricalSelectedComparison Pairwise.NativeRelativeContinuation
  ContinuationCentralSmallEnergy ContinuationChordEnds ContinuationCentralEquationPassage
  CompactHomotopyEquationPassage StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  {F : Type} [Fintype F]

local notation "R2" => (ℝ × ℝ)
local notation "M" => CobordismFixedBoundaryAmbient (F → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel F))
local notation "IR" => 𝓘(ℝ, R2)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM
local notation "IG" => (ModelWithCorners.prod 𝓘(ℝ, R2) I)
local notation "IP" => (ModelWithCorners.prod 𝓘(ℝ, R2) IG)
local notation "X" => (R2 × (R2 × M))
local notation "Y" => ((ℂ × (Vec3 × Vec3)) × (F → Vec3))
local notation "ι" => cobordismFixedBoundary_fullAmbientInclusion F
local notation "ιg" => Prod.map (id : R2 → R2) (cobordismFixedBoundary_fullAmbientInclusion F)
local notation "ιp" => Prod.map (id : R2 → R2) ιg
local notation "form" => (nativeLiftedCollarForm.prod (sphereProductForm F))

variable (κ : ℝ × R2 → ℝ) (hκ : ContDiff ℝ ∞ κ)

open Extraction.SmallEnergy ContinuationEndWindowPassage

set_option synthInstance.maxHeartbeats 240000

/-- On each bounded window the true datum is read in a smooth family.
The first equality of lower labels is needed only at the lower edge. -/
def Reading (L₀ : Set M) (D : ℕ → ContinuationData form) (low : ℕ → ChordInterval → Set M)
    (s : ℕ → ℝ) (D' : ContinuationData form) (L' : ℝ → Set M) : Prop :=
  ∃ (H : SmoothFamily form) (κ : ℝ × R2 → ℝ) (a : ℕ → ℝ) (a₀ : ℝ),
    ContDiff ℝ ∞ κ ∧ (∀ b (z : R2), z.2 = 1 → κ (b,z) = 0) ∧ Tendsto a atTop (𝓝 a₀) ∧
    (∀ A : Set R2, IsCompact A → ∀ᶠ n in atTop, ∀ z ∈ A,
      AgreesAt (D n) (H.data (a n)) (z+(s n,0)) z ∧
      (z.2 = 0 → low n (stripParameter (z.1+s n)) = planarGaugeMotion W (κ (a n,z)) '' L₀)) ∧
    D' = H.data a₀ ∧ ∀ z : R2, z.2 = 0 → L' z.1 = planarGaugeMotion W (κ (a₀,z)) '' L₀

variable {D : ℕ → ContinuationData (nativeLiftedCollarForm.prod (sphereProductForm F))}
  {low : ℕ → ChordInterval → Set (CobordismFixedBoundaryAmbient (F → UnitSphere))}
  {x y : ℕ → C(ChordInterval,CobordismFixedBoundaryAmbient (F → UnitSphere))}

theorem Reading.keep {L₀ : Set M} {s : ℕ → ℝ}
    {D' : ContinuationData form} {L' : ℝ → Set M}
    (h : Reading W L₀ D low s D' L') {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    Reading W L₀ (D ∘ σ) (low ∘ σ) (s ∘ σ) D' L' := by
  obtain ⟨H,κ,a,a₀,hκ,hclock,ha,hA,hD,hL⟩ := h
  exact ⟨H,κ,a ∘ σ,a₀,hκ,hclock,ha.comp hσ.tendsto_atTop,
    fun A hc ↦ hσ.tendsto_atTop.eventually (hA A hc),hD,hL⟩

variable {E₁ H₁ N₁ E₀ H₀ N₀ : Type}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

theorem passage
    (hf : (form).IsNondegenerate)
    {j₀ : N₀ → M} {j₁ : N₁ → M} (hj₀ : hf.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hf.IsLagrangianEmbedding I₁ j₁) (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
    (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ range j₁) (x n) (y n))
    {K : Set M} (hK : IsCompact K) (hwK : ∀ n, MapsTo (stripMap (u n).map) closedStrip K)
    {s : ℕ → ℝ} {D' : ContinuationData form} {L' : ℝ → Set M}
    (hRdg : Reading W (range j₀) D low s D' L')
    {δ C B : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hB : ∀ n, (u n).energy ≤ B)
    (hEstimate : ∀ n : ℕ, ∀ {z : R2} {r : ℝ}, z ∈ closedStrip → 0 < r → r ≤ 1 / 4 →
      r ^ 2 + ∫ q in relativeBall z r, continuationDensity (D n) (u n).map q < δ →
      r ^ 2 * ‖fderivWithin ℝ (ι ∘ stripMap (u n).map) closedStrip z‖ ^ 2 ≤
        C * (r ^ 2 + ∫ q in relativeBall z r, continuationDensity (D n) (u n).map q)) :
    ∃ (σ : ℕ → ℕ) (Z : Finset R2) (v : R2 → M), StrictMono σ ∧
      Profile u K (δ/2) B σ (s ∘ σ) D' L' Z v := by
  obtain ⟨H,κ,a,a₀,hκ,hclock,ha,hA,rfl,hL⟩ := hRdg
  obtain ⟨σ,Z,v,hσ,hZ,hvK,hv,hgrad⟩ := MovingHomotopyLevels.native_values
    (D := D) (low := low) (high := fun _ _ ↦ range j₁) (x := x) (y := y)
    (CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry F)
    ((ι).contMDiff.of_le (by simp)) u hK hwK s hδ hC hB hEstimate
  let w := maps u σ (s ∘ σ)
  have hc : ∀ n, MapsTo (w n) closedStrip K := by
    intro n z hz
    dsimp only [w,maps,comp_apply]
    rw [stripMap_compactStripShift]
    exact hwK (σ n) (show (z.1 + s (σ n),z.2) ∈ closedStrip from hz)
  have h := moving_limit W κ hκ hf H hj₀ hj₁ hc₀ hc₁ (ha.comp hσ.tendsto_atTop) Z
    (w := w) (fun n ↦ (u (σ n)).compactStripShift_smooth _) hv hK hc hvK
    (fun A hAc ↦ (hσ.tendsto_atTop.eventually (hA A hAc)).mono (fun n hn z hz ↦
      shifted_continuation_equation_of_agrees (u (σ n)) (s (σ n)) hz.1 (hn z hz.2).1))
    (fun A hAc ↦ (hσ.tendsto_atTop.eventually (hA A hAc)).mono (fun n hn z hz h0 ↦
      shifted_continuation_lower_of_agrees (u (σ n)) (s (σ n))
        (lower' := fun _ ↦ planarGaugeMotion W (κ (a (σ n),z)) '' range j₀)
        h0 ((hn z hz).2 h0)))
    (fun n z h1 ↦ shifted_continuation_upper_of_agrees (u (σ n)) (s (σ n))
      (upper' := fun _ ↦ range j₁) h1 rfl) hclock hgrad
  refine ⟨σ,Z,v,hσ,hZ,hvK,hv,h.1,h.2.1,?_,h.2.2.2⟩
  intro z hz h0
  rw [hL z h0]
  exact h.2.2.1 z hz h0

end JainFirst.Unconditional.MovingHomotopyLevels
