module

public import JainFirst.StripBubble4Regularity
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import JainFirst.StripCompactnessRescaling

/-! Locally smooth continuation graph limits assemble without a new subsequence
or a translation of the original closed source strip. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer StripCompactness

set_option autoImplicit false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

local notation "IC" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM

/-- Verify a smooth limit and convergence of its actual chart jets on
separate open neighbourhoods. Every neighbourhood uses the same sequence. -/
theorem continuation_jet_windows_glue {w : ℕ → ℂ → M} {v : ℂ → M}
    {V : Set ℂ} (_hV : IsOpen V)
    (hLocal : ∀ z ∈ complexStrip ∩ V, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ U ⊆ V ∧
      ContMDiffOn IC I ∞ v (complexStrip ∩ U) ∧
      ∀ (p : M) (k : ℕ), TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ w n) complexStrip)
        (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) complexStrip) atTop
        ((complexStrip ∩ U) ∩ v ⁻¹' (extChartAt I p).source)) :
    ContMDiffOn IC I ∞ v (complexStrip ∩ V) ∧
    ∀ (p : M) (k : ℕ), TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ w n) complexStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) complexStrip) atTop
      ((complexStrip ∩ V) ∩ v ⁻¹' (extChartAt I p).source) := by
  have hs : ContMDiffOn IC I ∞ v (complexStrip ∩ V) := by
    intro z hz
    obtain ⟨U,hU,hzU,_,hs,_⟩ := hLocal z hz
    exact (hs z ⟨hz.1,hzU⟩).mono_of_mem_nhdsWithin
      (inter_mem (mem_of_superset self_mem_nhdsWithin (fun _ hz' ↦ hz'.1))
        (nhdsWithin_le_nhds (hU.mem_nhds hzU)))
  refine ⟨hs, fun p k ↦ tendstoLocallyUniformlyOn_of_forall_exists_nhds fun z hz ↦ ?_⟩
  let χ := extChartAt I p
  obtain ⟨U,hU,hzU,_,hu,hj⟩ := hLocal z hz.1
  have hn := (hu.continuousOn z ⟨hz.1.1,hzU⟩).preimage_mem_nhdsWithin
    ((isOpen_extChartAt_source p).mem_nhds hz.2)
  rw [nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (hU.mem_nhds hzU))] at hn
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem hn
    (nhdsWithin_le_nhds (hU.mem_nhds hzU)))
  let Q := complexStrip ∩ closedBall z (r / 2)
  have hc : IsCompact Q := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_complexStrip.inter isClosed_closedBall) inter_subset_right
  have hQ : Q ⊆ (complexStrip ∩ U) ∩ v ⁻¹' χ.source := by
    intro y hy
    have h := hball ⟨closedBall_subset_ball (half_lt_self hr) hy.2,hy.1⟩
    exact ⟨⟨hy.1,h.2⟩,h.1⟩
  refine ⟨Q, inter_mem (mem_of_superset self_mem_nhdsWithin (fun _ h ↦ h.1.1))
    (nhdsWithin_le_nhds (closedBall_mem_nhds z (half_pos hr))), ?_⟩
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hc).1 ((hj p k).mono hQ)

/-- An open punctured real source admits arbitrarily small windows inside
compact square-balls. This is the source cover for graph-tame localization. -/
theorem exists_compact_window_in_punctured_source (Z : Finset (ℝ × ℝ))
    {z : ℂ} (hz : L z ∉ (Z : Set (ℝ × ℝ))) :
    ∃ (V A : Set (ℝ × ℝ)), IsOpen V ∧ L z ∈ V ∧ V ⊆ (↑Z : Set (ℝ × ℝ))ᶜ ∧
      IsCompact A ∧ V ⊆ A := by
  have hO : IsOpen (↑Z : Set (ℝ × ℝ))ᶜ := Z.finite_toSet.isClosed.isOpen_compl
  obtain ⟨r,hr,hrZ⟩ := Metric.isOpen_iff.1 hO (L z) hz
  exact ⟨ball (L z) r,closedBall (L z) r,isOpen_ball,mem_ball_self hr,hrZ,
    isCompact_closedBall _ _,ball_subset_closedBall⟩

/-- Per-window estimates on arbitrary compact source neighbourhoods give the
closed punctured-strip estimate with no uniform bound over all source points. -/
theorem continuation_bounded_windows_glue {w : ℕ → (ℝ × ℝ) → M} {v : (ℝ × ℝ) → M}
    (Z : Finset (ℝ × ℝ))
    (hWindow : ∀ (V A : Set (ℝ × ℝ)), IsOpen V → V ⊆ (↑Z : Set (ℝ × ℝ))ᶜ →
      IsCompact A → V ⊆ A →
      ContMDiffOn IC I ∞ (v ∘ L) (complexStrip ∩ L ⁻¹' V) ∧
      ∀ (p : M) (k : ℕ), TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ w n ∘ L) complexStrip)
        (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v ∘ L) complexStrip) atTop
        ((complexStrip ∩ L ⁻¹' V) ∩ (v ∘ L) ⁻¹' (extChartAt I p).source)) :
    ContMDiffOn IC I ∞ (v ∘ L) (complexStrip ∩ L ⁻¹' (↑Z : Set (ℝ × ℝ))ᶜ) ∧
    ∀ (p : M) (k : ℕ), TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ w n ∘ L) complexStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v ∘ L) complexStrip) atTop
      ((complexStrip ∩ L ⁻¹' (↑Z : Set (ℝ × ℝ))ᶜ) ∩
        (v ∘ L) ⁻¹' (extChartAt I p).source) := by
  apply continuation_jet_windows_glue
    (Z.finite_toSet.isClosed.isOpen_compl.preimage Complex.equivRealProdCLM.continuous)
  intro z hz
  obtain ⟨V,A,hV,hzV,hVZ,hA,hVA⟩ := exists_compact_window_in_punctured_source Z hz.2
  obtain ⟨hs,hj⟩ := hWindow V A hV hVZ hA hVA
  exact ⟨L ⁻¹' V,hV.preimage Complex.equivRealProdCLM.continuous,hzV,preimage_mono hVZ,hs,hj⟩

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_jet_windows_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_jet_windows_glue

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.exists_compact_window_in_punctured_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.exists_compact_window_in_punctured_source


/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_bounded_windows_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_bounded_windows_glue
