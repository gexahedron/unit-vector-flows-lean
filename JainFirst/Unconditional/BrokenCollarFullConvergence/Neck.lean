module

public import JainFirst.Unconditional.BrokenCollarFullConvergence.Generic
public import JainFirst.Pairwise.NativeCoherentBrokenCollar
import all JainFirst.Floer.StripTopologyCore

/-!
# Broken-collar full convergence: the collar parameter and the attachment transports

Blueprint action `collar-coverage--broken-collar-full-convergence`.

* `tendsto_reciprocalNeck`: on a collar `Ioo 0 (1 / N)` the reciprocal neck `1 / t` of a parameter
  sequence tending to zero tends to infinity (`reciprocalNeckHomeomorph`, the parametrization of the
  published collars).
* `stripPoint_eq_of_map_eq`: nonstationary strips with the same map have the same point of the
  translation quotient.
* The transports `nonstationaryTransport` along the attachment equalities `A = D.pairData l₀ l₁`,
  `L₀ = L l₀`, `L₁ = L l₁` keep the map, the energy and the class addition.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology JainFirst.Floer
open JainFirst.NativeInterface.V2 JainFirst.Unconditional.NativeStripConvergence
open JainFirst.Analysis.NativeCoherentBrokenCollar
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.BrokenCollarFullConvergence

set_option autoImplicit false

/-- **Collar parameter to neck.** If the parameters `t m` of a collar `Ioo 0 (1 / N)` tend to zero,
the reciprocal necks `1 / t m` tend to infinity. -/
theorem tendsto_reciprocalNeck {N : ℝ} (hN : 0 < N) (ts : ℕ → Ioo (0 : ℝ) (1 / N))
    (hts : Tendsto (fun m ↦ (ts m : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ((reciprocalNeckHomeomorph hN (ts m) : Ioi N) : ℝ)) atTop atTop := by
  have h' : Tendsto (fun m ↦ (ts m : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hts, Eventually.of_forall fun m ↦ (ts m).property.1⟩
  simpa only [reciprocalNeckHomeomorph_apply, one_div, Function.comp_def] using
    tendsto_inv_nhdsGT_zero.comp h'

section Transport

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A A' : StripData form} {L₀ L₀' L₁ L₁' : Set M}

/-- Nonstationary strips with the same map define the same point of the translation quotient. -/
theorem stripPoint_eq_of_map_eq {i o : HamiltonianChord A L₀ L₁}
    {u v : {w : Strip A i o // w.Nonstationary}} (h : u.val.map = v.val.map) :
    stripPoint A i o u = stripPoint A i o v := by
  unfold NativeInterface.V2.stripPoint
  exact Quotient.sound ⟨0, fun s t ↦ by rw [add_zero, h]⟩

/-- The attachment transport keeps the compactified map. -/
theorem nonstationaryTransport_map (hA : A = A') (h₀ : L₀ = L₀') (h₁ : L₁ = L₁')
    {x y : HamiltonianChord A L₀ L₁} (u : {w : Strip A x y // w.Nonstationary}) :
    (nonstationaryTransport hA h₀ h₁ u).val.map = u.val.map := by
  subst hA h₀ h₁
  rfl

/-- The attachment transport keeps the energy. -/
theorem nonstationaryTransport_energy (hA : A = A') (h₀ : L₀ = L₀') (h₁ : L₁ = L₁')
    {x y : HamiltonianChord A L₀ L₁} (u : {w : Strip A x y // w.Nonstationary}) :
    (nonstationaryTransport hA h₀ h₁ u).val.energy = u.val.energy := by
  subst hA h₀ h₁
  rfl

/-- The attachment transport keeps an addition of classes. -/
theorem nonstationaryTransport_polygonClass_add (hA : A = A') (h₀ : L₀ = L₀') (h₁ : L₁ = L₁')
    {i m o : HamiltonianChord A L₀ L₁} (w : {v : Strip A i o // v.Nonstationary})
    (uL : {v : Strip A m o // v.Nonstationary}) (uR : {v : Strip A i m // v.Nonstationary})
    (h : w.val.polygonClass = uL.val.polygonClass + uR.val.polygonClass) :
    (nonstationaryTransport hA h₀ h₁ w).val.polygonClass =
      (nonstationaryTransport hA h₀ h₁ uL).val.polygonClass +
        (nonstationaryTransport hA h₀ h₁ uR).val.polygonClass := by
  subst hA h₀ h₁
  exact h

end Transport

end JainFirst.Unconditional.BrokenCollarFullConvergence
