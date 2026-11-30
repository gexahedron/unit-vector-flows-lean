module

public import TauCeti.Analysis.Complex.Wirtinger.RealBoundaryReflection

public import JainFirst.BoundaryBootstrapOdd
import TauCeti.Analysis.Sobolev.Local.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Local integrability and first derivatives of twisted reflections

Selected measure and Sobolev reflection lemmas from Tau Ceti's real-boundary theory.
-/

public noncomputable section

open Complex MeasureTheory TopologicalSpace Set Filter Topology
open scoped ContDiff Distributions ComplexConjugate

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F]

section LocallyIntegrable

variable [NormedSpace ℝ F] {p : ENNReal}

/-- The twisted reflection of a map locally `Lᵖ` up to the real axis is locally `Lᵖ` on the
conjugation-invariant set `U`. -/
theorem MemLpLoc.twistedReflection {U : Set ℂ} (hU : MapsTo (starRingEnd ℂ) U U)
    (L : F →L[ℝ] F) {f : ℂ → F} (hf : MemLpLoc p (U ∩ {z | 0 ≤ z.im}) f) :
    MemLpLoc p U (TauCeti.twistedReflection L f) :=
  (hf.ite_conj hU L).congr_ae (ae_restrict_of_ae (ite_conj_ae_eq_twistedReflection L f))

/-- **Sobolev regularity of the reflection.** For `1 ≤ p`, a map continuous and `W^{1,p}` up to
the real axis on `Ω ∩ {0 ≤ im}`, whose values on the axis are fixed by a continuous linear map `L`,
has a reflection twisted by `L`, equal to `f` on `0 ≤ im` and to `L (f (conj z))` below, in
`W^{1,p}_loc(Ω)`. -/
theorem MemWkpLoc.ite_conj (hp : 1 ≤ p) {Ω : Opens ℂ} (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    (L : F →L[ℝ] F) {f : ℂ → F} (hf : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) 1 f)
    (hfc : ContinuousOn f ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (hL : ∀ x : ℝ, (x : ℂ) ∈ Ω → L (f x) = f x) :
    MemWkpLoc p Ω 1 (fun z ↦ if 0 ≤ z.im then f z else L (f (conj z))) := by
  obtain ⟨hfp, D, hD, hDp⟩ := memWkpLoc_succ_iff.1 hf
  rw [memWkpLoc_zero_iff] at hDp
  set L' := (ContinuousLinearMap.compL ℝ ℂ F F L).comp
    ((ContinuousLinearMap.compL ℝ ℂ ℂ F).flip (conjCLE : ℂ →L[ℝ] ℂ))
  refine memWkpLoc_succ_iff_of_isOpen.2 ⟨hfp.ite_conj hΩ L, twistedReflection L' D,
    hD.ite_conj (fun _ hz _ ↦ hΩ hz) L hfc hL (hDp.mono_exponent hp),
    memWkpLoc_zero_iff.2 (hDp.twistedReflection hΩ L')⟩


end LocallyIntegrable

end TauCeti
