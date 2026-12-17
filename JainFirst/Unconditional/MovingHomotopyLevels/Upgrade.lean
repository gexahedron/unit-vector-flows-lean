module

public import JainFirst.Unconditional.MovingHomotopyLevels.Gradient
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.MovingGraphData
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff
import all JainFirst.StripCompactnessRescaling

/-! All derivatives on a compact window. The lower label is straightened only on windows where the member actually agrees, and the upper clock vanishes. -/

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

theorem straight_jets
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
    let u := fun n ↦ straight W κ hκ (a n) (w n)
    let g := straight W κ hκ a₀ v
    let V := (Z : Set R2)ᶜ
    ContMDiffOn IC IP ∞ (g ∘ L) (complexStrip ∩ L ⁻¹' V) ∧
    ∀ (p : X) (k : ℕ), TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt IP p ∘ u n ∘ L) complexStrip)
      (iteratedFDerivWithin ℝ k (extChartAt IP p ∘ g ∘ L) complexStrip) atTop
      ((complexStrip ∩ L ⁻¹' V) ∩ (g ∘ L) ⁻¹' (extChartAt IP p).source) := by
  intro u g V
  have hu (n : ℕ) : ContMDiffOn IR IP ∞ (u n) closedStrip :=
    straight_smooth W κ hκ _ (hw n)
  have hv : ContinuousOn v (closedStrip ∩ V) := hval.continuousOn
    (Eventually.of_forall fun n ↦ (hw n).continuousOn.mono inter_subset_left).frequently
  have hc : TendstoLocallyUniformlyOn u g atTop (closedStrip ∩ V) :=
    straight_values W κ hκ ha hv hval
  have hg : ContinuousOn g (closedStrip ∩ V) := hc.continuousOn
    (Eventually.of_forall fun n ↦ (hu n).continuousOn.mono inter_subset_left).frequently
  apply continuation_bounded_windows_glue (w := u) (v := g) Z
  intro S A hS hSV hA hSA
  let B := insert a₀ (range a)
  let T := (graphBoundaryLine 0 '' B) ×ˢ parameterGraphCarrier W κ hκ B A K
  have hT : IsCompact T :=
    (ha.isCompact_insert_range.image (continuous_id.prodMk continuous_const)).prod
      (parameterGraphCarrier_isCompact W κ hκ ha.isCompact_insert_range hA hK)
  have hsub : closedStrip ∩ S ⊆ closedStrip ∩ V := fun _ hz ↦ ⟨hz.1,hSV hz.2⟩
  have hwT (n : ℕ) : MapsTo (u n) (closedStrip ∩ S) T := fun z hz ↦
    ⟨⟨a n,mem_insert_of_mem _ (mem_range_self n),rfl⟩,
      parameterStraightenedGraph_mem_carrier W κ hκ
        (mem_insert_of_mem _ (mem_range_self n)) (hSA hz.2) (hwK n hz.1)⟩
  have hvT : MapsTo g (closedStrip ∩ S) T := fun z hz ↦
    ⟨⟨a₀,mem_insert _ _,rfl⟩,
      parameterStraightenedGraph_mem_carrier W κ hκ (mem_insert _ _) (hSA hz.2) (hvK (hsub hz))⟩
  have he : Isometry ιp :=
    isometry_id.prodMap (isometry_id.prodMap
      (CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry F))
  have he' : IsImmersion IP 𝓘(ℝ,R2 × (R2 × Y)) ∞ ιp :=
    source_graph_embedding_isImmersion (source_graph_embedding_isImmersion
      (cobordismFixedBoundary_fullAmbientInclusion F).isImmersion)
  refine family_window_jets hf (gaugedGraphFamily W κ hκ hf D) ?_ ?_ hj₀ hj₁ hc₀ hc₁ he he'
    hS hT hwT hvT (fun n ↦ (hu n).mono inter_subset_left) (hg.mono hsub)
    (hc.mono hsub) ?_ ?_ ?_ ?_
  · intro p b
    rw [gaugedGraphFamily_apply]
    exact parameterGaugedStructure_horizontal W κ hκ hf D _ _ _
  · intro p b hb
    rw [gaugedGraphFamily_apply]
    exact parameterGaugedStructure_vertical_tame W κ hκ hf D _ _ _ hb
  · filter_upwards [hEq A hA] with n hn z hz
    have hzn : closedStrip ∈ 𝓝 z :=
      mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz.1)
        (fun _ hw' ↦ Ioo_subset_Icc_self hw')
    exact straight_equation W κ hκ hf D (a n)
      (((hw n).contMDiffAt hzn).mdifferentiableAt (by simp)) (hn z ⟨hz.1,hSA hz.2⟩)
  · filter_upwards [htr₀ A hA] with n hn z hz h0
    exact ⟨rfl,parameterStraightenedGraph_lower W κ hκ (a n) (w n) h0 (hn z (hSA hz.2) h0)⟩
  · exact Eventually.of_forall fun n z _ h1 ↦
      ⟨rfl,parameterStraightenedGraph_upper W κ hκ (a n) (w n) h1 (hclock _ _ h1) (htr₁ n z h1)⟩
  intro Q hQ hQS
  apply straight_gradient W κ hκ ha hw hK hwK hQ (fun _ hz ↦ (hQS hz).1)
  apply hgrad _ (hQ.image Complex.equivRealProdCLM.continuous)
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨(hQS hz).1,hSV (hQS hz).2⟩

end JainFirst.Unconditional.MovingHomotopyLevels
