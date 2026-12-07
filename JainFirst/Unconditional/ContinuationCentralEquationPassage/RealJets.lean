module

public import JainFirst.Unconditional.Extraction.LevelChartConvergence
public import JainFirst.Floer.ContinuationCore
import all JainFirst.StripCompactnessRescaling

/-! All canonical jets on a complex strip window read back to the
unchanged real source. The transport is exactly the fixed linear
real/complex coordinate equivalence, including both boundary lines. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer StripCompactness

set_option autoImplicit false

/-- A fixed linear source equivalence transports locally uniform convergence
of a canonical within derivative, without choosing a new subsequence. -/
theorem tendstoLocallyUniformlyOn_iteratedFDerivWithin_comp_linearEquiv
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (a : E ≃L[ℝ] F) {A : Set E} {W T : Set F} {f : ℕ → F → G} {g : F → G}
    (hT : UniqueDiffOn ℝ T) (hAW : MapsTo a A W) (hWT : W ⊆ T) (k : ℕ)
    (h : TendstoLocallyUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ k (f n) T)
      (iteratedFDerivWithin ℝ k g T) atTop W) :
    TendstoLocallyUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ k (f n ∘ a) (a ⁻¹' T))
      (iteratedFDerivWithin ℝ k (g ∘ a) (a ⁻¹' T)) atTop A := by
  let Lk := ContinuousMultilinearMap.compContinuousLinearMapL (F := G)
    (fun _ : Fin k ↦ a.toContinuousLinearMap)
  have hc := Lk.uniformContinuous.comp_tendstoLocallyUniformlyOn
    (h.comp a hAW a.continuous.continuousOn)
  refine (hc.congr (fun n _ hz ↦ ?_)).congr_right (fun _ hz ↦ ?_)
  · exact (a.iteratedFDerivWithin_comp_right (f n) hT (hWT (hAW hz)) k).symm
  · exact (a.iteratedFDerivWithin_comp_right g hT (hWT (hAW hz)) k).symm

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM

/-- Exact conversion of a complex-source derivative of a given chart reading
to its real-source derivative on the same closed relative strip window. -/
theorem real_strip_jets_of_complex
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℕ → R2 → G} {g : R2 → G} {W : Set R2} (hW : W ⊆ closedStrip) (k : ℕ)
    (h : TendstoLocallyUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ k (f n ∘ L) complexStrip)
      (iteratedFDerivWithin ℝ k (g ∘ L) complexStrip) atTop (L ⁻¹' W)) :
    TendstoLocallyUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ k (f n) closedStrip)
      (iteratedFDerivWithin ℝ k g closedStrip) atTop W := by
  let a := Complex.equivRealProdCLM.symm
  have hPre : a ⁻¹' complexStrip = closedStrip := by
    ext z
    simp only [mem_preimage, complexStrip, mem_ofPred_eq, closedStrip, a,
      Complex.equivRealProdCLM_symm_apply_im]
  have hAW : MapsTo a W (L ⁻¹' W) := fun z hz ↦ by
    simpa only [mem_preimage, a, ContinuousLinearEquiv.apply_symm_apply] using hz
  have hWT : L ⁻¹' W ⊆ complexStrip := by
    intro z hz
    exact hW hz
  have hc := tendstoLocallyUniformlyOn_iteratedFDerivWithin_comp_linearEquiv
    a Extraction.uniqueDiffOn_complexStrip hAW hWT k h
  have hcomp (q : R2 → G) : (q ∘ L) ∘ a = q := by
    funext z
    simp only [comp_apply, a, ContinuousLinearEquiv.apply_symm_apply]
  simpa only [hPre, hcomp] using hc

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- The actual native continuation maps converge in every canonical real-source
chart derivative, given the complex-strip chart jets on the same sequence. -/
theorem continuation_real_jets_of_complex
    (u : ℕ → ContinuationStrip D lower upper input output)
    {v : R2 → M} {V : Set R2}
    (h : ∀ (p : M) (k : ℕ), TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ stripMap (u n).map ∘ L) complexStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v ∘ L) complexStrip) atTop
      ((complexStrip ∩ L ⁻¹' V) ∩ (v ∘ L) ⁻¹' (extChartAt I p).source)) :
    ∀ (p : M) (k : ℕ), TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ stripMap (u n).map) closedStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) closedStrip) atTop
      ((closedStrip ∩ V) ∩ v ⁻¹' (extChartAt I p).source) := by
  intro p k
  let W := (closedStrip ∩ V) ∩ v ⁻¹' (extChartAt I p).source
  have hW : W ⊆ closedStrip := fun _ hz ↦ hz.1.1
  have hPre : L ⁻¹' W = (complexStrip ∩ L ⁻¹' V) ∩ (v ∘ L) ⁻¹' (extChartAt I p).source := rfl
  exact real_strip_jets_of_complex hW k (hPre.symm ▸ h p k)

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.real_strip_jets_of_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.real_strip_jets_of_complex

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_real_jets_of_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_real_jets_of_complex
