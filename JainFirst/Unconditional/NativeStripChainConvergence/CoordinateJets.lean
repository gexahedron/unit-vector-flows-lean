module

public import JainFirst.Unconditional.Extraction.LevelChartConvergence
public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.CompactJets
public import JainFirst.Floer.BrokenStrips
import all JainFirst.Unconditional.Extraction.LevelChartConvergence

/-! The fixed linear equivalence between the real and complex closed-strip
coordinates preserves compact value convergence and all chart jets. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeStripChainConvergence

open JainFirst.Floer JainFirst.StripCompactness JainFirst.Unconditional.Extraction

set_option autoImplicit false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]

/-- Passing to the prescribed complex strip coordinate preserves every
derivative in the closed strip, including its boundary. -/
theorem stripJetConverges_of_realStripJets
    {F : ℕ → (ℝ × ℝ) → M} {F₀ : (ℝ × ℝ) → M}
    (hval : TendstoLocallyUniformlyOn F F₀ atTop closedStrip)
    (hjets : ∀ x (s : Set (ℝ × ℝ)), IsCompact s →
      s ⊆ closedStrip ∩ F₀ ⁻¹' (extChartAt I x).source → ∀ k,
      TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I x ∘ F n) closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt I x ∘ F₀) closedStrip) atTop s) :
    StripJetConverges (I := I) (fun n ↦ F n ∘ Complex.equivRealProdCLM) (F₀ ∘ Complex.equivRealProdCLM) := by
  let e := Complex.equivRealProdCLM
  have he : e ⁻¹' closedStrip = complexStrip := rfl
  have hdiff : UniqueDiffOn ℝ closedStrip := by
    exact JainFirst.Unconditional.CylindricalRegularity.Conjugacy.uniqueDiffOn_closedStrip
  constructor
  · intro K hK hS
    have hc : IsCompact (e '' K) := hK.image e.continuous
    have hm : e '' K ⊆ closedStrip := by
      rintro _ ⟨z,hz,rfl⟩
      change z ∈ e ⁻¹' closedStrip
      rw [he]
      exact hS hz
    have hku := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hc).1 (hval.mono hm)
    exact (hku.comp e).mono (fun z hz ↦ mem_image_of_mem e hz)
  · intro K hK hS x hx k
    have hc : IsCompact (e '' K) := hK.image e.continuous
    have hm : e '' K ⊆ closedStrip ∩ F₀ ⁻¹' (extChartAt I x).source := by
      rintro _ ⟨z,hz,rfl⟩
      refine ⟨?_,hx z hz⟩
      change z ∈ e ⁻¹' closedStrip
      rw [he]
      exact hS hz
    let lin := ContinuousLinearEquiv.continuousMultilinearMapCongrLeft E (fun _ : Fin k ↦ e)
    have hu := ((hjets x (e '' K) hc hm k).comp e).mono
      (show K ⊆ e ⁻¹' (e '' K) from fun z hz ↦ mem_image_of_mem e hz)
    have hcomp := lin.toContinuousLinearMap.uniformContinuous.comp_tendstoUniformlyOn hu
    have hder (G : (ℝ × ℝ) → M) {z : ℂ} (hz : z ∈ complexStrip) :
        iteratedFDerivWithin ℝ k (extChartAt I x ∘ (G ∘ e)) complexStrip z =
          lin (iteratedFDerivWithin ℝ k (extChartAt I x ∘ G) closedStrip (e z)) := by
      have hz' : e z ∈ closedStrip := by
        change z ∈ e ⁻¹' closedStrip
        rwa [he]
      rw [← he, ← Function.comp_assoc, e.iteratedFDerivWithin_comp_right _ hdiff hz' k]
      rfl
    exact (hcomp.congr (Eventually.of_forall fun n z hz ↦ (hder (F n) (hS hz)).symm)).congr_right
      (fun z hz ↦ (hder F₀ (hS hz)).symm)

end JainFirst.Unconditional.NativeStripChainConvergence

/-- info: 'JainFirst.Unconditional.NativeStripChainConvergence.stripJetConverges_of_realStripJets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripChainConvergence.stripJetConverges_of_realStripJets
