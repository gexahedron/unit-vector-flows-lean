module

public import JainFirst.Unconditional.Extraction.StripChainConvergence
public import JainFirst.Unconditional.Extraction.LevelChartConvergence

/-!
# Gate 3, G3-E1b + E1d: native convergence to a strip chain from strip-coordinate jets

`parametrizedConverges_stripChain_of_stripJet` replaces the all-chart input of
`parametrizedConverges_stripChain` by smooth convergence of each level in translated strip
coordinates (`StripJetConverges`), the form produced by the strip profile and jet theorems.
`fullConverges_stripChain_of_stripJet` is the same statement for the quotient carrier
`FullConverges`. Intermediate results: the remaining inputs are the strip-coordinate jets of
each level (`hjet`), energy convergence (`henergy`) and the eventual class (`hclass`), plus the
named fact `UnaryStripData D a b` and the G3-F1 input `UnaryComponentStable D J`.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology JainFirst.Floer
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction

open JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {a b : O}

/-- **Native convergence to a chain of broken strips from strip-coordinate jets.** -/
theorem parametrizedConverges_stripChain_of_stripJet (hP : UnaryStripData D a b)
    (hU : UnaryComponentStable D J) {N : ℕ} (y : Fin (N + 2) → D.Generators a b)
    (v : ChainLevels D y)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b (y (Fin.last (N + 1)))) (y 0))
    (c : Fin (N + 1) → ℕ → ℝ)
    (hsep : ∀ e : Fin N, Tendsto (fun m ↦ c e.succ m - c e.castSucc m) atTop atTop)
    (hjet : ∀ i, StripJetConverges (I := I)
      (fun m ↦ levelStripMap (u m).val.2.solution.toFun (u m).val.1 (c i m))
      (levelStripMap (v i).val.2.solution.toFun (v i).val.1 0))
    (henergy : Tendsto (fun m ↦ (u m).val.2.solution.energy) atTop
      (𝓝 (∑ i, (v i).val.2.solution.energy)))
    (hclass : ∀ᶠ m in atTop,
      D.configurationClass ![a, b] (unaryInputs D a b (y (Fin.last (N + 1)))) (y 0) (u m) =
        ∑ i, D.configurationClass ![a, b] (unaryInputs D a b (y i.succ)) (y i.castSucc) (v i)) :
    ParametrizedConverges D J ![a, b] (unaryInputs D a b (y (Fin.last (N + 1)))) (y 0) u
      (stripChainBuilding D J hU y v) :=
  parametrizedConverges_stripChain hP hU y v u c hsep
    (fun i ↦ allChartMapConverges_of_stripJet (fun m ↦ (u m).val.2.solution.toFun)
      (fun m ↦ (u m).val.1) (c i) (v i).val.2.solution.toFun (v i).val.1
      (fun m ↦ (u m).val.2.solution.smooth) (v i).val.2.solution.smooth (hjet i))
    henergy hclass

/-- The same, for the quotient carrier. -/
theorem fullConverges_stripChain_of_stripJet (hP : UnaryStripData D a b)
    (hU : UnaryComponentStable D J) {N : ℕ} (y : Fin (N + 2) → D.Generators a b)
    (v : ChainLevels D y)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b (y (Fin.last (N + 1)))) (y 0))
    (c : Fin (N + 1) → ℕ → ℝ)
    (hsep : ∀ e : Fin N, Tendsto (fun m ↦ c e.succ m - c e.castSucc m) atTop atTop)
    (hjet : ∀ i, StripJetConverges (I := I)
      (fun m ↦ levelStripMap (u m).val.2.solution.toFun (u m).val.1 (c i m))
      (levelStripMap (v i).val.2.solution.toFun (v i).val.1 0))
    (henergy : Tendsto (fun m ↦ (u m).val.2.solution.energy) atTop
      (𝓝 (∑ i, (v i).val.2.solution.energy)))
    (hclass : ∀ᶠ m in atTop,
      D.configurationClass ![a, b] (unaryInputs D a b (y (Fin.last (N + 1)))) (y 0) (u m) =
        ∑ i, D.configurationClass ![a, b] (unaryInputs D a b (y i.succ)) (y i.castSucc) (v i)) :
    FullConverges D J ![a, b] (unaryInputs D a b (y (Fin.last (N + 1)))) (y 0) u
      (Quotient.mk _ (stripChainBuilding D J hU y v)) :=
  ⟨_, rfl, parametrizedConverges_stripChain_of_stripJet hP hU y v u c hsep hjet henergy hclass⟩

/-- The one-level chain of a single unary configuration. -/
def singleLevel {input output : D.Generators a b}
    (w : D.Configurations ![a, b] (unaryInputs D a b input) output) :
    ChainLevels D (N := 0) ![output, input] :=
  fun i ↦ Fin.cases (motive := fun i : Fin 1 ↦
    D.Configurations ![a, b] (unaryInputs D a b ((![output, input] : Fin 2 → D.Generators a b)
      i.succ)) ((![output, input] : Fin 2 → D.Generators a b) i.castSucc)) w
    (fun j ↦ j.elim0) i

/-- **Positive control.** A constant sequence converges natively to the one-level chain building
of its configuration; all inputs of `parametrizedConverges_stripChain_of_stripJet` are met. -/
theorem parametrizedConverges_const_stripChain (hP : UnaryStripData D a b)
    (hU : UnaryComponentStable D J) {input output : D.Generators a b}
    (w : D.Configurations ![a, b] (unaryInputs D a b input) output) :
    ParametrizedConverges D J ![a, b] (unaryInputs D a b input) output (fun _ ↦ w)
      (stripChainBuilding D J hU (N := 0) ![output, input] (singleLevel w)) := by
  refine parametrizedConverges_stripChain_of_stripJet hP hU ![output, input] (singleLevel w)
    (fun _ ↦ w) (fun _ _ ↦ 0) (fun e ↦ e.elim0) (fun i ↦ ?_) ?_ ?_
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    refine ⟨fun K _ _ ↦ tendstoUniformlyOn_of_eqOn fun _ _ _ ↦ rfl,
      fun K _ _ y _ k ↦ tendstoUniformlyOn_of_eqOn fun _ _ _ ↦ rfl⟩
  · rw [Fin.sum_univ_one]
    exact tendsto_const_nhds
  · refine Eventually.of_forall fun _ ↦ ?_
    rw [Fin.sum_univ_one]
    rfl

end JainFirst.Unconditional.Extraction
