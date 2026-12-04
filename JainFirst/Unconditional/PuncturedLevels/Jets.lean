module

public import JainFirst.Unconditional.PuncturedLevels.Interfaces

/-!
# A. Punctured strip jets from a principal limit

* `iteratedFDerivWithin_window_congr`: at a point of the window `complexStrip \ Z` (`Z` finite, hence
  closed), derivatives within the closed strip only depend on the maps on the window.
* `stripJetConvergesOff_empty_iff`, `StripJetConverges.off`, `StripJetConvergesOff.mono`: comparison
  with `Extraction.StripJetConverges` (the case `Z = ∅`).
* `principalJetBridge`: `PrincipalJetBridge` (the punctured version of
  `EquationPassage.stripJetConverges_of_principalLimit`, `EquationPassage/ConsumerFit.lean:78`); the
  maps need only agree with the strips and with the limit on the window.
-/

@[expose] public noncomputable section

open Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.PuncturedLevels

open JainFirst.Floer JainFirst.StripCompactness JainFirst.Unconditional.Extraction
  JainFirst.Unconditional.EquationPassage JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The complement of a finite set of points is open. -/
theorem isOpen_compl_finset (Z : Finset ℂ) : IsOpen ((Z : Set ℂ)ᶜ) :=
  Z.finite_toSet.isClosed.isOpen_compl

/-- At a point of the window, derivatives within the closed strip only see the window. -/
theorem iteratedFDerivWithin_window_congr {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Z : Finset ℂ} {f g : ℂ → F} (h : EqOn f g (complexStrip \ (Z : Set ℂ))) {z : ℂ}
    (hz : z ∈ complexStrip \ (Z : Set ℂ)) (k : ℕ) :
    iteratedFDerivWithin ℝ k f complexStrip z = iteratedFDerivWithin ℝ k g complexStrip z := by
  have hEq : EqOn f g (complexStrip ∩ (Z : Set ℂ)ᶜ) := fun q hq ↦ h ⟨hq.1, hq.2⟩
  have hzu : z ∈ (Z : Set ℂ)ᶜ := hz.2
  calc iteratedFDerivWithin ℝ k f complexStrip z
      = iteratedFDerivWithin ℝ k f (complexStrip ∩ (Z : Set ℂ)ᶜ) z :=
        (iteratedFDerivWithin_inter_open (isOpen_compl_finset Z) hzu).symm
    _ = iteratedFDerivWithin ℝ k g (complexStrip ∩ (Z : Set ℂ)ᶜ) z :=
        iteratedFDerivWithin_congr hEq ⟨hz.1, hzu⟩ k
    _ = iteratedFDerivWithin ℝ k g complexStrip z :=
        iteratedFDerivWithin_inter_open (isOpen_compl_finset Z) hzu

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- With no excluded point the punctured jets are the jets on the whole closed strip. -/
theorem stripJetConvergesOff_empty_iff {F : ℕ → ℂ → M} {F₀ : ℂ → M} :
    StripJetConvergesOff (I := I) ∅ F F₀ ↔ StripJetConverges (I := I) F F₀ := by
  simp only [StripJetConvergesOff, StripJetConverges, Finset.coe_empty, sdiff_empty]

omit [IsManifold I ∞ M] in
/-- Jets on the whole closed strip give the punctured jets for every `Z`. -/
theorem StripJetConverges.off {F : ℕ → ℂ → M} {F₀ : ℂ → M}
    (h : StripJetConverges (I := I) F F₀) (Z : Finset ℂ) :
    StripJetConvergesOff (I := I) Z F F₀ :=
  ⟨fun K hK hKS ↦ h.1 K hK (hKS.trans sdiff_subset),
    fun K hK hKS ↦ h.2 K hK (hKS.trans sdiff_subset)⟩

omit [IsManifold I ∞ M] in
/-- Punctured jets are monotone in the excluded set. -/
theorem StripJetConvergesOff.mono {Z Z' : Finset ℂ} {F : ℕ → ℂ → M} {F₀ : ℂ → M}
    (h : StripJetConvergesOff (I := I) Z F F₀) (hZ : Z ⊆ Z') :
    StripJetConvergesOff (I := I) Z' F F₀ := by
  have hsub : complexStrip \ (Z' : Set ℂ) ⊆ complexStrip \ (Z : Set ℂ) :=
    sdiff_subset_sdiff_right (Finset.coe_subset.2 hZ)
  exact ⟨fun K hK hKS ↦ h.1 K hK (hKS.trans hsub), fun K hK hKS ↦ h.2 K hK (hKS.trans hsub)⟩

/-- **A (bridge).** A principal limit on the window `complexStrip \ Z` gives the punctured strip jets
of any maps equal on the window to the translated strips and to the limit. -/
theorem principalJetBridge : PrincipalJetBridge (M := M) I := by
  intro form A L₀ L₁ x y w Z v F F₀ h hF hF₀
  refine ⟨fun K hK hKS ↦ ?_, fun K hK hKS p hp k ↦ ?_⟩
  · have h2 := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 (h.1.mono hKS)
    exact (h2.congr (Eventually.of_forall fun m z hz ↦ (hF m (hKS hz)).symm)).congr_right
      fun z hz ↦ (hF₀ (hKS hz)).symm
  · have hKsub : K ⊆ (complexStrip \ (Z : Set ℂ)) ∩ v ⁻¹' (extChartAt I p).source :=
      fun z hz ↦ ⟨hKS hz, by rw [mem_preimage, ← hF₀ (hKS hz)]; exact hp z hz⟩
    have h2 := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
      ((h.2.2.2.2.2 p k).mono hKsub)
    refine (h2.congr (Eventually.of_forall fun m z hz ↦ ?_)).congr_right fun z hz ↦ ?_
    · exact iteratedFDerivWithin_window_congr
        (fun q hq ↦ congrArg (extChartAt I p) (hF m hq).symm) (hKS hz) k
    · exact iteratedFDerivWithin_window_congr
        (fun q hq ↦ congrArg (extChartAt I p) (hF₀ hq).symm) (hKS hz) k

end JainFirst.Unconditional.PuncturedLevels
