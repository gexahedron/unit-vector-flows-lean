module

public import JainFirst.DiscSobolev
public import TauCeti.Analysis.Sobolev.GraphStep.Density
public import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
public import TauCeti.Analysis.Sobolev.Wkp.StarConvex
import all TauCeti.Analysis.Sobolev.GraphStep.Basic
import all TauCeti.Analysis.Sobolev.Wkp.Basic

/-! Smooth approximation on the actual disc weak-derivative graph. -/

public noncomputable section

open Complex Function MeasureTheory Metric Module Set TauCeti
open scoped ContDiff Distributions ENNReal NNReal

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 170000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Smooth representatives with topological support in `U`. Taking `U = univ` gives
unrestricted smooth representatives. -/
def smoothRepresentedSubmodule (U : Set ℂ) : Submodule ℝ (DiscW1p E p) where
  carrier := {u | ∃ f : ℂ → E, ContDiff ℝ ∞ f ∧ tsupport f ⊆ U ∧ valueL u =ᵐ[discMeasure] f}
  add_mem' := by
    rintro u v ⟨f, hf, hfU, hu⟩ ⟨g, hg, hgU, hv⟩
    refine ⟨f + g, hf.add hg, (tsupport_add f g).trans (union_subset hfU hgU), ?_⟩
    rw [map_add]
    filter_upwards [Lp.coeFn_add (valueL u) (valueL v), hu, hv] with z hz huz hvz
    rw [hz, Pi.add_apply, huz, hvz, Pi.add_apply]
  zero_mem' := ⟨0, contDiff_const, by simp, by simpa only [map_zero] using Lp.coeFn_zero E p discMeasure⟩
  smul_mem' := by
    rintro c u ⟨f, hf, hfU, hu⟩
    refine ⟨c • f, hf.const_smul c, (tsupport_smul_subset_right _ _).trans hfU, ?_⟩
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul c (valueL u), hu] with z hz huz
    rw [hz, Pi.smul_apply, huz, Pi.smul_apply]

theorem mem_smoothRepresentedSubmodule {U : Set ℂ} {u : DiscW1p E p} :
    u ∈ smoothRepresentedSubmodule U ↔
      ∃ f : ℂ → E, ContDiff ℝ ∞ f ∧ tsupport f ⊆ U ∧ valueL u =ᵐ[discMeasure] f := by
  unfold smoothRepresentedSubmodule
  rfl

private abbrev scalarPart (ℓ : E →L[ℝ] ℝ) :
    DiscW1p E p →L[ℝ] W1p volume disc p :=
  WeakDerivStep.toW1pL (.id ℝ (DiscLp E p)) ℓ

private theorem scalarPart_value_ae (ℓ : E →L[ℝ] ℝ) (u : DiscW1p E p) :
    W1p.value (scalarPart ℓ u) =ᵐ[discMeasure] fun z ↦ ℓ (valueL u z) := by
  rw [WeakDerivStep.value_toW1pL, ContinuousLinearMap.id_apply, ← WeakDerivStep.prevL_apply]
  exact ℓ.coeFn_compLpL (valueL u)

private abbrev vectorPart (b : E) : W1p volume disc p →L[ℝ] DiscW1p E p :=
  WeakDerivStep.smulRightW1pL b

private theorem vectorPart_value_ae (b : E) (u : W1p volume disc p) :
    valueL (vectorPart b u) =ᵐ[discMeasure] fun z ↦ W1p.value u z • b := by
  unfold valueL
  rw [WeakDerivStep.prevL_apply, WeakDerivStep.prev_smulRightW1pL]
  exact (ContinuousLinearMap.toSpanSingleton ℝ b).coeFn_compLpL (W1p.value u)

variable [FiniteDimensional ℝ E]

/-- Globally smooth finite-dimensional fields are dense in the full ordinary graph norm on
the open disc. -/
theorem dense_smoothRepresentedSubmodule (hp : p ≠ ⊤) :
    Dense (smoothRepresentedSubmodule (E := E) (p := p) univ : Set (DiscW1p E p)) := by
  classical
  let S := smoothRepresentedSubmodule (E := E) (p := p) univ
  have hd : Dense {u : W1p volume disc p | ∃ f : ℂ → ℝ,
      ContDiff ℝ ∞ f ∧ W1p.value u =ᵐ[discMeasure] f} := by
    have hD := Wkp.dense_contDiff_representatives_of_convex
      (mu := (volume : Measure ℂ)) (Omega := disc) hp 1 (convex_ball (0 : ℂ) 1)
    let P : Wkp volume disc p 1 →L[ℝ] W1p volume disc p := Wkp.firstOrderL 0
    have hP (v : Wkp volume disc p 1) : P v = v := by
      change Wkp.firstOrder 0 v = v
      exact Wkp.firstOrder_zero v
    intro u
    rw [← hP u]
    refine map_mem_closure P.continuous (hD u) ?_
    rintro v ⟨f, hf, hv⟩
    exact ⟨f, hf, by simpa only [hP, Wkp.value_one] using hv⟩
  have hc (b : E) (u : W1p volume disc p) : vectorPart b u ∈ closure (S : Set _) := by
    refine map_mem_closure (vectorPart b).continuous (hd u) ?_
    rintro v ⟨f, hf, hfv⟩
    exact mem_smoothRepresentedSubmodule.mpr ⟨fun z ↦ f z • b, hf.smul contDiff_const,
      subset_univ _, (vectorPart_value_ae b v).trans (hfv.mono fun z hz ↦ by simp only [hz])⟩
  intro u
  rw [← WeakDerivStep.sum_smulRightW1pL_toW1pL (Module.finBasis ℝ E) u]
  exact S.topologicalClosure.sum_mem fun i _ ↦ hc _ _

/-- A continuous vector Sobolev field with zero boundary trace lies in the graph closure of
smooth fields whose supports lie inside the open disc. -/
theorem mem_closure_smoothRepresentedSubmodule_interior (hp : p ≠ ⊤)
    (u : DiscW1p E p) {f : ℂ → E} (hf : ContinuousOn f (closedBall 0 1))
    (hu : valueL u =ᵐ[discMeasure] f) (h0 : ∀ z ∈ sphere (0 : ℂ) 1, f z = 0) :
    u ∈ closure (smoothRepresentedSubmodule (E := E) (p := p) disc : Set (DiscW1p E p)) := by
  classical
  let S := smoothRepresentedSubmodule (E := E) (p := p) disc
  have hc (b : E) (ℓ : E →L[ℝ] ℝ) : vectorPart b (scalarPart ℓ u) ∈ closure (S : Set _) := by
    have hW : scalarPart ℓ u ∈ w1p0Submodule volume disc p := by
      apply W1p.mem_w1p0Submodule_of_continuousOn_closure hp isBounded_ball
        (g := fun z ↦ ℓ (f z))
      · rw [show closure (disc : Set ℂ) = closedBall (0 : ℂ) 1 from closure_ball 0 one_ne_zero]
        exact ℓ.continuous.comp_continuousOn hf
      · intro z hz
        have hs : z ∈ sphere (0 : ℂ) 1 := by
          rwa [show frontier (disc : Set ℂ) = sphere (0 : ℂ) 1 from frontier_ball 0 one_ne_zero] at hz
        rw [h0 z hs, map_zero]
      · exact (scalarPart_value_ae ℓ u).trans (hu.mono fun z hz ↦ congrArg ℓ hz)
    have hmem : scalarPart ℓ u ∈ closure (range (W1p.ofTestFunctionₗ volume disc p)) := by
      rw [← coe_w1p0Submodule]
      exact hW
    refine map_mem_closure (vectorPart b).continuous hmem ?_
    rintro _ ⟨φ, rfl⟩
    refine mem_smoothRepresentedSubmodule.mpr ⟨fun z ↦ φ z • b, φ.contDiff.smul contDiff_const, ?_, ?_⟩
    · apply Subset.trans _ φ.tsupport_subset
      apply closure_mono
      intro z hz
      exact fun h ↦ hz (by change φ z • b = 0; rw [h, zero_smul])
    · simpa only [valueL, WeakDerivStep.prevL_apply] using
        (WeakDerivStep.prev_smulRightW1pL_ofTestFunctionₗ_ae_eq (mu := volume) (p := p) b φ)
  rw [← WeakDerivStep.sum_smulRightW1pL_toW1pL (Module.finBasis ℝ E) u]
  exact S.topologicalClosure.sum_mem fun i _ ↦ hc _ _

end JainFirst.DiscSobolev
