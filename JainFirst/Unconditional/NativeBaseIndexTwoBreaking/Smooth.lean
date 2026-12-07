module

public import JainFirst.Unconditional.EquationPassage.Interfaces
public import JainFirst.Floer.BrokenStrips
import all JainFirst.Floer.CompactStripShift
import TauCeti.Analysis.Complex.ReImTopology

/-!
# Read the retained principal limit in the original real strip coordinates

The ordered-level construction already proves convergence of every complex
chart derivative on the closed strip. This module transports those exact
jets through the fixed real/complex linear equivalence. The source sequence,
translations, limit map and both closed boundary lines are unchanged.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeBaseIndexTwoBreaking

open Floer StripCompactness EquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- The literal clauses of `StripConvergesWithoutBubbles`, with the
translations supplied rather than hidden under an existential. This
lets the ordered-level consumer retain its original centre sequences. -/
def ConvergesWithShifts
    {Em Hm M : Type} [NormedAddCommGroup Em] [NormedSpace ℝ Em]
    [TopologicalSpace Hm] {I : ModelWithCorners ℝ Em Hm}
    [MetricSpace M] [ChartedSpace Hm M] [IsManifold I ∞ M]
    {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
    {input output : HamiltonianChord D L₀ L₁}
    (u : ℕ → Strip D input output) (b : BrokenStrip input output)
    (shift : Fin b.length → ℕ → ℝ) : Prop :=
  (∀ i j, i < j → Tendsto (fun n ↦ shift j n - shift i n) atTop atTop) ∧
    (∀ i, let f := fun n (z : ℝ × ℝ) ↦ stripMap (u n).map (z.1 + shift i n, z.2)
      let g := stripMap (b.level i).map
      TendstoLocallyUniformlyOn f g atTop closedStrip ∧
      ∀ x (K : Set (ℝ × ℝ)), IsCompact K →
        K ⊆ closedStrip ∩ g ⁻¹' (extChartAt I x).source → ∀ k,
        TendstoUniformlyOn
          (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I x ∘ f n) closedStrip)
          (iteratedFDerivWithin ℝ k (extChartAt I x ∘ g) closedStrip) atTop K) ∧
    Tendsto (fun n ↦ (u n).energy) atTop (𝓝 b.energy) ∧
    (∀ᶠ n in atTop, (u n).polygonClass = b.polygonClass)

/-- Forget only the name of the translations. All convergence clauses
remain the original ones. -/
theorem ConvergesWithShifts.convergesWithoutBubbles
    {Em Hm M : Type} [NormedAddCommGroup Em] [NormedSpace ℝ Em]
    [TopologicalSpace Hm] {I : ModelWithCorners ℝ Em Hm}
    [MetricSpace M] [ChartedSpace Hm M] [IsManifold I ∞ M]
    {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
    {input output : HamiltonianChord D L₀ L₁}
    {u : ℕ → Strip D input output} {b : BrokenStrip input output}
    {shift : Fin b.length → ℕ → ℝ} (h : ConvergesWithShifts u b shift) :
    StripConvergesWithoutBubbles u b := ⟨shift, h⟩

private theorem complexStrip_uniqueDiffOn : UniqueDiffOn ℝ complexStrip := by
  have heq : complexStrip = Complex.equivRealProdCLM ⁻¹'
      ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) := by
    ext z
    simp [complexStrip]
  rw [heq]
  exact Complex.equivRealProdCLM.uniqueDiffOn_preimage_iff.2
    (uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one)

private theorem uniform_jets_comp_equiv
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : E ≃L[ℝ] F) {K : Set E} {T : Set F} {f : ℕ → F → G} {g : F → G}
    (hT : UniqueDiffOn ℝ T) (hK : K ⊆ e ⁻¹' T) (k : ℕ)
    (h : TendstoUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ k (f n) T)
      (iteratedFDerivWithin ℝ k g T) atTop (e '' K)) :
    TendstoUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ k (f n ∘ e) (e ⁻¹' T))
      (iteratedFDerivWithin ℝ k (g ∘ e) (e ⁻¹' T)) atTop K := by
  let A := ContinuousMultilinearMap.compContinuousLinearMapL (F := G)
    (fun _ : Fin k ↦ e.toContinuousLinearMap)
  have hp := (h.comp e).mono (show K ⊆ e ⁻¹' (e '' K) from subset_preimage_image _ _)
  have hA := A.uniformContinuous.comp_tendstoUniformlyOn hp
  refine (hA.congr (.of_forall fun n z hz ↦ ?_)).congr_right (fun z hz ↦ ?_)
  · exact (e.iteratedFDerivWithin_comp_right (f n) hT (hK hz) k).symm
  · exact (e.iteratedFDerivWithin_comp_right g hT (hK hz) k).symm

/-- Empty-concentration principal convergence gives exactly the value and
all-order chart clauses of `StripConvergesWithoutBubbles`, using the
original shifts. The filled limit may have different complete chord ends. -/
theorem principalLimit_smooth_convergence
    {Em Hm M : Type} [NormedAddCommGroup Em] [NormedSpace ℝ Em]
    [TopologicalSpace Hm] {I : ModelWithCorners ℝ Em Hm}
    [MetricSpace M] [ChartedSpace Hm M] [IsManifold I ∞ M]
    {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
    {input output input' output' : HamiltonianChord D L₀ L₁}
    (u : ℕ → Strip D input output) (c : ℕ → ℝ) (v : Strip D input' output')
    (hPrincipal : PrincipalLimit D L₀ L₁
      (fun n ↦ (u n).longitudinalShift (c n)) ∅ v.complexMap) :
    let f := fun n (z : ℝ × ℝ) ↦ stripMap (u n).map (z.1 + c n, z.2)
    let g := stripMap v.map
    TendstoLocallyUniformlyOn f g atTop Floer.closedStrip ∧
      ∀ x (K : Set (ℝ × ℝ)), IsCompact K →
        K ⊆ Floer.closedStrip ∩ g ⁻¹' (extChartAt I x).source → ∀ k,
        TendstoUniformlyOn
          (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I x ∘ f n) Floer.closedStrip)
          (iteratedFDerivWithin ℝ k (extChartAt I x ∘ g) Floer.closedStrip) atTop K := by
  dsimp only
  let e := Complex.equivRealProdCLM.symm
  have hPre : e ⁻¹' complexStrip = Floer.closedStrip := by
    ext z
    simp only [mem_preimage, complexStrip, mem_ofPred_eq, Floer.closedStrip, e,
      Complex.equivRealProdCLM_symm_apply_im]
  have hMaps : MapsTo e Floer.closedStrip complexStrip := by
    intro z hz
    have h : z ∈ e ⁻¹' complexStrip := hPre.symm ▸ hz
    exact h
  have hMap (n : ℕ) : ((u n).longitudinalShift (c n)).complexMap ∘ e =
      (fun z : ℝ × ℝ ↦ stripMap (u n).map (z.1 + c n, z.2)) := by
    funext z
    simp only [Strip.complexMap, Function.comp_def, e,
      ContinuousLinearEquiv.apply_symm_apply, Strip.longitudinalShift_map,
      stripMap_compactStripShift]
  have hLim : v.complexMap ∘ e = stripMap v.map := by
    funext z
    simp only [Strip.complexMap, Function.comp_def, e, ContinuousLinearEquiv.apply_symm_apply]
  have hValues : TendstoLocallyUniformlyOn
      (fun n ↦ ((u n).longitudinalShift (c n)).complexMap) v.complexMap
      atTop complexStrip := by
    simpa only [Finset.coe_empty, sdiff_empty] using hPrincipal.1
  constructor
  · have hReal := hValues.comp e hMaps e.continuous.continuousOn
    simpa only [hMap, hLim] using hReal
  intro x K hK hSub k
  have hComplexK : e '' K ⊆ complexStrip ∩ v.complexMap ⁻¹' (extChartAt I x).source := by
    rintro z ⟨y, hy, rfl⟩
    refine ⟨hMaps (hSub hy).1, ?_⟩
    change (v.complexMap ∘ e) y ∈ (extChartAt I x).source
    rw [hLim]
    exact (hSub hy).2
  have hComplexJets : TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k
        (extChartAt I x ∘ ((u n).longitudinalShift (c n)).complexMap) complexStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I x ∘ v.complexMap) complexStrip)
      atTop (complexStrip ∩ v.complexMap ⁻¹' (extChartAt I x).source) := by
    simpa only [Finset.coe_empty, sdiff_empty] using hPrincipal.2.2.2.2.2 x k
  have hJet := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (hK.image e.continuous)).1 (hComplexJets.mono hComplexK)
  have hReal := uniform_jets_comp_equiv e complexStrip_uniqueDiffOn
    (fun _ hz ↦ hMaps (hSub hz).1) k hJet
  simpa only [hPre, Function.comp_assoc, hMap, hLim] using hReal

end JainFirst.Unconditional.NativeBaseIndexTwoBreaking
