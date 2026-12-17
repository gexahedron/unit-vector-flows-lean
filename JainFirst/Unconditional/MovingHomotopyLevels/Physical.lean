module

public import JainFirst.Unconditional.MovingHomotopyLevels.Readback
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff
import all JainFirst.StripCompactnessRescaling

/-! The limiting equation and both physical boundary traces in the original coordinates. -/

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
theorem moving_limit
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
    let V := (Z : Set R2)ᶜ
    SmoothJets I w v V ∧
    (∀ z ∈ openStrip ∩ V, ContinuationEquationAt (D.data a₀) v z) ∧
    (∀ z ∈ closedStrip ∩ V, z.2 = 0 → v z ∈ planarGaugeMotion W (κ (a₀,z)) '' range j₀) ∧
    (∀ z ∈ closedStrip ∩ V, z.2 = 1 → v z ∈ range j₁) := by
  intro V
  have hV : IsOpen V := Z.finite_toSet.isClosed.isOpen_compl
  let u := fun n ↦ lifted (a n) 0 (w n)
  let g := lifted a₀ 0 v
  let J := frozenFamilyStructure (physicalGraphFamily hf D)
  have hu (n : ℕ) : ContMDiffOn IR IP ∞ (u n) closedStrip := lifted_smooth _ _ (hw n)
  have hc : TendstoLocallyUniformlyOn u g atTop (closedStrip ∩ V) := lifted_values ha tendsto_const_nhds hval
  have hD (r : ℝ) : (sourceShiftSmoothFamily D 0).data r = D.data r := by
    apply data_eq_of_agreesAt
    intro z
    simpa only [Prod.mk_zero_zero,add_zero] using shifted_agrees D 0 r z
  obtain ⟨hg,hj⟩ := ungauged_jets W κ hκ hf D hj₀ hj₁ hc₀ hc₁ ha Z hw hval hK hwK hvK
    hEq htr₀ htr₁ hclock hgrad
  have hjr : SmoothJets IP u g V := real_jets hg hj
  have hgraph : ∀ z ∈ openStrip ∩ V, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J.almostComplexStructureAt (g z)) (mfderiv IR IP g z).toLinearMap := by
    refine graph_limit_equation J hV hu hc hjr ?_
    intro z hz
    filter_upwards [hEq {z} isCompact_singleton] with n hn
    have hzn : closedStrip ∈ 𝓝 z :=
      mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz.1)
        (fun _ hw' ↦ Ioo_subset_Icc_self hw')
    exact (lifted_equation_iff hf D (a n) 0
      (((hw n).contMDiffAt hzn).mdifferentiableAt (by simp))).2 (by rw [hD]; exact hn z ⟨hz.1,mem_singleton _⟩)
  let P : X → M := Prod.snd ∘ Prod.snd
  have hP : ContMDiff IP I ∞ P := contMDiff_snd.comp contMDiff_snd
  have hcv : MapsTo L (complexStrip ∩ L ⁻¹' V) (closedStrip ∩ V) :=
    fun _ hz ↦ ⟨hz.1,hz.2⟩
  have hL : ContMDiff IC IR ∞ L := Complex.equivRealProdCLM.contDiff.contMDiff
  have huc (n : ℕ) : ContMDiffOn IC IP ∞ (u n ∘ L) (complexStrip ∩ L ⁻¹' V) :=
    (hu n).comp hL.contMDiffOn (fun _ hz ↦ (hcv hz).1)
  have hs : SmoothJets I w v V := by
    refine real_jets (hP.comp_contMDiffOn hg) ?_
    exact closed_graph_jets_readback hP (hV.preimage Complex.equivRealProdCLM.continuous)
      huc hg (hc.comp L hcv hL.continuous.continuousOn) hj
  refine ⟨hs,?_,?_,?_⟩
  · intro z hz
    have hzn : closedStrip ∈ 𝓝 z :=
      mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz.1)
        (fun _ hw' ↦ Ioo_subset_Icc_self hw')
    have hd := (hs.1.contMDiffAt (inter_mem hzn (hV.mem_nhds hz.2))).mdifferentiableAt (by simp)
    rw [← hD a₀]
    exact (lifted_equation_iff hf D a₀ 0 hd).1 (hgraph z hz)
  · intro z hz h0
    have hv : ContinuousOn v (closedStrip ∩ V) := hval.continuousOn
      (Eventually.of_forall fun n ↦ (hw n).continuousOn.mono inter_subset_left).frequently
    have hgv := (straight_values W κ hκ ha hv hval).tendsto_at hz
    have hmem : (straight W κ hκ a₀ v z).2.2 ∈ range j₀ := by
      apply hc₀.mem_of_tendsto ((continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hgv)
      filter_upwards [htr₀ {z} isCompact_singleton] with n hn
      exact (parameterStraightenedGraph_lower W κ hκ (a n) (w n) h0
        (hn z (mem_singleton _) h0)).2
    exact ⟨_,hmem,congrArg Prod.snd (parameterStraightenedGraph_recover W κ hκ a₀ v z)⟩
  intro z hz h1
  exact hc₁.mem_of_tendsto (hval.tendsto_at hz) (Eventually.of_forall fun n ↦ htr₁ n z h1)

end JainFirst.Unconditional.MovingHomotopyLevels
