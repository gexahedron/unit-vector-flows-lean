module

public import JainFirst.Unconditional.MovingHomotopyLevels.Upgrade
public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Coefficients
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff
import all JainFirst.StripCompactnessRescaling

/-! Undo the actual gauge as a smooth function of the full lifted graph. This recovers every original chart derivative, including derivatives at both edges. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold Metric Set TauCeti Topology TopologicalSpace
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

variable {E₁ H₁ N₁ E₀ H₀ N₀ : Type}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

include hκ in
theorem ungauged_jets
    (hf : (form).IsNondegenerate) (D : SmoothFamily form)
    {j₀ : N₀ → M} {j₁ : N₁ → M} (hj₀ : hf.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hf.IsLagrangianEmbedding I₁ j₁) (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
    {a : ℕ → ℝ} {a₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀))
    {w : ℕ → R2 → M} {v : R2 → M} (Z : Finset R2)
    (hw : ∀ n, ContMDiffOn IR I ∞ (w n) closedStrip)
    (hval : TendstoLocallyUniformlyOn w v atTop (closedStrip ∩ (Z : Set R2)ᶜ))
    {K : Set M} (hK : IsCompact K) (hwK : ∀ n, MapsTo (w n) closedStrip K)
    (hvK : MapsTo v (closedStrip ∩ (Z : Set R2)ᶜ) K)
    (hEq : ∀ A : Set R2, IsCompact A → ∀ᶠ n in atTop, ∀ z ∈ openStrip ∩ A,
      ContinuationEquationAt (D.data (a n)) (w n) z)
    (htr₀ : ∀ A : Set R2, IsCompact A → ∀ᶠ n in atTop, ∀ z ∈ A, z.2 = 0 →
      w n z ∈ planarGaugeMotion W (κ (a n,z)) '' range j₀)
    (htr₁ : ∀ n (z : R2), z.2 = 1 → w n z ∈ range j₁)
    (hclock : ∀ b (z : R2), z.2 = 1 → κ (b,z) = 0)
    (hgrad : ∀ Q, IsCompact Q → Q ⊆ closedStrip ∩ (Z : Set R2)ᶜ → ∃ C, ∀ n, ∀ z ∈ Q,
      ‖fderivWithin ℝ (ι ∘ w n) closedStrip z‖ ≤ C) :
    let u := fun n ↦ lifted (a n) 0 (w n)
    let g := lifted a₀ 0 v
    let V := (Z : Set R2)ᶜ
    ContMDiffOn IC IP ∞ (g ∘ L) (complexStrip ∩ L ⁻¹' V) ∧
    ∀ (p : X) (k : ℕ), TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt IP p ∘ u n ∘ L) complexStrip)
      (iteratedFDerivWithin ℝ k (extChartAt IP p ∘ g ∘ L) complexStrip) atTop
      ((complexStrip ∩ L ⁻¹' V) ∩ (g ∘ L) ⁻¹' (extChartAt IP p).source) := by
  intro u g V
  let t (n : ℕ) := straight W κ hκ (a n) (w n)
  let f := straight W κ hκ a₀ v
  have hV : IsOpen V := Z.finite_toSet.isClosed.isOpen_compl
  have hu (n : ℕ) : ContMDiffOn IR IP ∞ (t n) closedStrip :=
    straight_smooth W κ hκ _ (hw n)
  have hv : ContinuousOn v (closedStrip ∩ V) := hval.continuousOn
    (Eventually.of_forall fun n ↦ (hw n).continuousOn.mono inter_subset_left).frequently
  have hc : TendstoLocallyUniformlyOn t f atTop (closedStrip ∩ V) :=
    straight_values W κ hκ ha hv hval
  obtain ⟨hg,hj⟩ :=
    straight_jets W κ hκ hf D hj₀ hj₁ hc₀ hc₁ ha Z hw hval hK hwK hvK hEq htr₀ htr₁ hclock hgrad
  have hP := undo_smooth (F := F) W κ hκ
  have hcv : MapsTo L (complexStrip ∩ L ⁻¹' V) (closedStrip ∩ V) :=
    fun _ hz ↦ ⟨hz.1,hz.2⟩
  have hL : ContMDiff IC IR ∞ L := Complex.equivRealProdCLM.contDiff.contMDiff
  have huc (n : ℕ) : ContMDiffOn IC IP ∞ (t n ∘ L) (complexStrip ∩ L ⁻¹' V) :=
    (hu n).comp hL.contMDiffOn (fun _ hz ↦ (hcv hz).1)
  have h1 : ContMDiffOn IC IP ∞ (undo W κ hκ ∘ f ∘ L) (complexStrip ∩ L ⁻¹' V) :=
    hP.comp_contMDiffOn hg
  have h2 := closed_graph_jets_readback hP (hV.preimage Complex.equivRealProdCLM.continuous)
    huc hg (hc.comp L hcv hL.continuous.continuousOn) hj
  have hf' : undo W κ hκ ∘ f ∘ L = g ∘ L :=
    congrArg (fun r ↦ r ∘ L) (undo_straight W κ hκ a₀ v)
  have ht (n : ℕ) : undo W κ hκ ∘ t n ∘ L = u n ∘ L :=
    congrArg (fun r ↦ r ∘ L) (undo_straight W κ hκ (a n) (w n))
  rw [hf'] at h1
  refine ⟨h1,fun p k ↦ ?_⟩
  have h := h2 p k
  change TendstoLocallyUniformlyOn
    (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt IP p ∘ (undo W κ hκ ∘ t n ∘ L)) complexStrip)
    (iteratedFDerivWithin ℝ k (extChartAt IP p ∘ (undo W κ hκ ∘ f ∘ L)) complexStrip) atTop
    ((complexStrip ∩ L ⁻¹' V) ∩ (undo W κ hκ ∘ f ∘ L) ⁻¹' (extChartAt IP p).source) at h
  simp_rw [ht,hf'] at h
  exact h

end JainFirst.Unconditional.MovingHomotopyLevels
