module

public import JainFirst.Unconditional.NativeStripConvergence.Main
public import JainFirst.Unconditional.Extraction.StripChainExtraction
import all JainFirst.NativeInterface.V2.UnaryConfigurationStripConversion
import all JainFirst.StripCompactnessRescaling

/-! Read a given one-component FullConverges witness in the original
physical strip coordinates, retaining the full energy and class on the
unchanged original sequence. -/

@[expose] public noncomputable section

open Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeInteriorLimitIdentity

open Floer Floer.UnaryStrip NativeInterface.V2 StripCompactness
  JainFirst.Unconditional.Extraction JainFirst.Unconditional.NativeStripConvergence

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option maxRecDepth 4096

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {a b : O}

private def toComplex (z : ℝ × ℝ) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * Complex.I

private theorem toComplex_re (z : ℝ × ℝ) : (toComplex z).re = z.1 := by simp [toComplex]
private theorem toComplex_im (z : ℝ × ℝ) : (toComplex z).im = z.2 := by simp [toComplex]
private theorem continuous_toComplex : Continuous toComplex := by unfold toComplex; fun_prop

/-- A literal one-level limit supplies one original real translation
sequence and actual compact-body convergence, together with the full
source energy and class. This does not replace whole-strip tails by a
compact-body conclusion. -/
theorem oneLevelFullConverges_native_body_energy_class
    (hTP : TwoPointCharts I M) (hU : UnaryComponentStable D J)
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a,b] d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
    {input output : D.Generators a b}
    (u : ℕ → D.Configurations ![a,b] (unaryInputs D a b input) output)
    (v : D.Configurations ![a,b] (unaryInputs D a b input) output)
    (hend : a ≠ b ∨ output.val ≠ input.val)
    (h : FullConverges D J ![a,b] (unaryInputs D a b input) output u
      (Quotient.mk _ (stripChainBuilding D J hU (N := 0) ![output,input] (singleLevel v)))) :
    let w := fun n ↦ (unaryConfigurationStrip D a b input output hData (u n)).val
    let z := (unaryConfigurationStrip D a b input output hData v).val
    ∃ c : ℕ → ℝ,
      (∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ closedStrip →
        TendstoUniformlyOn (fun n p ↦ stripMap (w n).map (p + (c n,0)))
          (stripMap z.map) atTop K) ∧
      Tendsto (fun n ↦ (w n).energy) atTop (𝓝 z.energy) ∧
      (∀ᶠ n in atTop, D.configurationClass ![a,b] (unaryInputs D a b input) output (u n) =
        D.configurationClass ![a,b] (unaryInputs D a b input) output v) := by
  dsimp only
  obtain ⟨c,_,hBody,hEnergy,hClass⟩ :=
    exists_centres_of_fullConverges hTP hU (N := 0) ![output,input] (singleLevel v) u hend h
  refine ⟨c 0,?_,?_,?_⟩
  · intro K hK hKS
    have hKC : toComplex '' K ⊆ complexStrip := by
      rintro _ ⟨p,hp,rfl⟩
      simpa only [complexStrip, mem_ofPred_eq, toComplex_im] using
        (hKS hp : p.2 ∈ Icc (0 : ℝ) 1)
    have H := ((hBody 0 _ (hK.image continuous_toComplex) hKC).comp toComplex).mono
      (subset_preimage_image toComplex K)
    refine (H.congr (Eventually.of_forall fun n p hp ↦ ?_)).congr_right fun p hp ↦ ?_
    · have hp' : p + (c 0 n,0) ∈ closedStrip := by
        change (p + (c 0 n,0)).2 ∈ Icc (0 : ℝ) 1
        simpa using hKS hp
      rw [(unaryConfigurationStrip_readback D a b input output hData (u n)).2.2.2 hp',
        Function.comp_apply, Function.comp_apply, levelStripMap, toComplex_re, toComplex_im]
      congr 2
      ext <;> simp
    · change levelStripMap v.val.2.solution.toFun v.val.1 0 (toComplex p) = _
      rw [(unaryConfigurationStrip_readback D a b input output hData v).2.2.2 (hKS hp),
        Function.comp_apply, levelStripMap, toComplex_re, toComplex_im, add_zero]
  · rw [Fin.sum_univ_one] at hEnergy
    have hLimit := (unaryConfigurationStrip_readback D a b input output hData v).2.1
    rw [hLimit]
    exact hEnergy.congr fun n ↦
      ((unaryConfigurationStrip_readback D a b input output hData (u n)).2.1).symm
  · rw [Fin.sum_univ_one] at hClass
    exact hClass

end JainFirst.Unconditional.NativeInteriorLimitIdentity

/-- info: 'JainFirst.Unconditional.NativeInteriorLimitIdentity.oneLevelFullConverges_native_body_energy_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorLimitIdentity.oneLevelFullConverges_native_body_energy_class
