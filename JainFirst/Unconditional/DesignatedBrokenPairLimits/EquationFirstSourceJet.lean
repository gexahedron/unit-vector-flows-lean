module

public import JainFirst.Unconditional.Extraction.LevelChartConvergence
import all JainFirst.NativeInterface.V2.Boundary

/-! Read the literal first equation jet at a fixed target point, in a
real source direction. No background map or arbitrary chart law is used. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits

open Floer JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem fderiv_const_target_slice {g : ℂ × E → ℝ} {z : ℂ} {y : E}
    (h : DifferentiableAt ℝ g (z,y)) (a : ℂ) :
    fderiv ℝ (fun w ↦ g (w,y)) z a = fderiv ℝ g (z,y) (a,0) := by
  have hι := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const y z)
  have hd := h.hasFDerivAt.comp z hι
  exact congrArg (fun D : ℂ →L[ℝ] ℝ ↦ D a) hd.fderiv

/-- A genuine first jet of the native equation converges at fixed x in
either complex coordinate direction. The fixed-target specialization
retains the same native gauge and the same particular component. -/
theorem native_equation_first_source_derivative
    {src : ℕ → ℂ → ℂ → M → ℝ}
    {srcJ : ℕ → ℂ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x}
    {tgt : ℂ → ℂ → M → ℝ}
    {tgtJ : ℂ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x}
    {r : ℕ → SphereAutomorphism} {locus : Set ℂ}
    (h : EquationConverges src srcJ tgt tgtJ r locus)
    {z : ℂ} (hz : locus ∈ 𝓝 z) (x : M) {v : ℂ} (hv : v ∈ ({1,Complex.I} : Set ℂ))
    (w : ℂ)
    (hs : ∀ᶠ n in atTop, DifferentiableAt ℝ
      (fun q : ℂ × E ↦ src n (affineRead (r n) q.1) (fderiv ℝ (affineRead (r n)) q.1 v)
        ((extChartAt I x).symm q.2)) (z,extChartAt I x x))
    (ht : DifferentiableAt ℝ (fun q : ℂ × E ↦ tgt q.1 v ((extChartAt I x).symm q.2))
      (z,extChartAt I x x)) :
    Tendsto (fun n ↦ fderiv ℝ (fun q ↦
      src n (affineRead (r n) q) (fderiv ℝ (affineRead (r n)) q v) x) z w)
      atTop (𝓝 (fderiv ℝ (fun q ↦ tgt q v x) z w)) := by
  let χ := extChartAt I x
  let q : ℂ × E := (z,χ x)
  let S := locus ×ˢ χ.target
  let f (n : ℕ) (p : ℂ × E) := src n (affineRead (r n) p.1)
    (fderiv ℝ (affineRead (r n)) p.1 v) (χ.symm p.2)
  let g (p : ℂ × E) := tgt p.1 v (χ.symm p.2)
  have hχx := mem_extChartAt_source (I := I) x
  have hy := χ.map_source hχx
  have hx : χ.symm (χ x) = x := χ.left_inv hχx
  have hq : q ∈ S := ⟨mem_of_mem_nhds hz,hy⟩
  have hN : S ∈ 𝓝 q := by
    exact prod_mem_nhds hz ((isOpen_extChartAt_target x).mem_nhds hy)
  have hJet := (h x {q} isCompact_singleton (singleton_subset_iff.mpr hq) 1).1 v hv
  have hJet' : Tendsto (fun n ↦ iteratedFDerivWithin ℝ 1 (f n) S q) atTop
      (𝓝 (iteratedFDerivWithin ℝ 1 g S q)) := hJet.tendsto_at (mem_singleton _)
  let C := continuousMultilinearCurryFin1 ℝ (ℂ × E) ℝ
  let Ev := ContinuousLinearMap.apply ℝ ℝ ((w,0) : ℂ × E)
  have hEval := ((Ev.continuous.comp C.continuous).tendsto _).comp hJet'
  have hU : UniqueDiffWithinAt ℝ S q := uniqueDiffWithinAt_of_mem_nhds hN
  have hValue (k : ℂ × E → ℝ) : Ev (C (iteratedFDerivWithin ℝ 1 k S q)) =
      fderiv ℝ k q (w,0) := by
    simp only [Ev,C,ContinuousLinearMap.apply_apply,continuousMultilinearCurryFin1_apply,
      iteratedFDerivWithin_one_apply hU,Fin.snoc_zero,
      fderivWithin_of_mem_nhds hN]
  have hConv : Tendsto (fun n ↦ fderiv ℝ (f n) q (w,0)) atTop
      (𝓝 (fderiv ℝ g q (w,0))) := by
    change Tendsto (fun n ↦ Ev (C (iteratedFDerivWithin ℝ 1 (f n) S q))) atTop
      (𝓝 (Ev (C (iteratedFDerivWithin ℝ 1 g S q)))) at hEval
    simpa only [hValue] using hEval
  have hTgt := fderiv_const_target_slice ht w
  change fderiv ℝ (fun z ↦ tgt z v (χ.symm (χ x))) z w = _ at hTgt
  rw [hx] at hTgt
  rw [hTgt]
  refine hConv.congr' ?_
  filter_upwards [hs] with n hn
  have he := fderiv_const_target_slice hn w
  change fderiv ℝ (fun q ↦ src n (affineRead (r n) q)
    (fderiv ℝ (affineRead (r n)) q v) (χ.symm (χ x))) z w = _ at he
  rw [hx] at he
  exact he.symm

end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.native_equation_first_source_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.native_equation_first_source_derivative
