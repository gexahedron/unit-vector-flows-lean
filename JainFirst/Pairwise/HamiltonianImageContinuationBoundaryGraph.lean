module

public import JainFirst.Pairwise.HamiltonianImageContinuationBoundaryAffine
public import TauCeti.Geometry.Symplectic.Floer.Graph
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# An autonomous chart graph for genuine continuation boundary maps

The graph retains the original source point as a target coordinate.
Consequently the true length-and-time-dependent continuation structure and
Hamiltonian give one autonomous graph endomorphism. The exact graph equation
also holds on the closed edge. On vertical vectors the graph endomorphism
reads the original structure frozen at the original attaching source point.
-/

@[expose] public noncomputable section

open Complex ContinuousLinearMap Filter Function Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

open JainFirst.Unconditional.Extraction.SmallEnergy
  (upperHalf uniqueDiffOn_upperHalf hasFDerivAt_affine)

local notation "R2" => ℝ × ℝ
local notation "P" => 𝓘(ℝ, R2)
local notation "r2" => Complex.equivRealProdCLM

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {form : SmoothTwoForm 𝓘(ℝ, E) M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "Iₑ" => 𝓘(ℝ, E)
local notation "G" => WithLp 2 (ℂ × E)
local notation "Jchart" => TauCeti.Floer.almostComplexInChartAt Iₑ
local notation "Xchart" => form.hamiltonianVectorFieldInChartAt
local notation "H" => (fun w x ↦ D.hamiltonian (w, x))

variable [FiniteDimensional ℝ E]

/-- The actual autonomous Gromov structure in the chart retaining the true
source point as its first target coordinate. -/
def ContinuationData.chartGraphEnd (D : ContinuationData form) (a : M) : G → G →L[ℝ] G :=
  TauCeti.Floer.graphStructure
    (fun q : ℂ × E ↦ Jchart a D.targetStructure (r2 q.1, q.2))
    (fun q : ℂ × E ↦ Complex.imCLM.smulRight
      (Xchart a (fun w x ↦ D.hamiltonian (w, x)) (r2 q.1, q.2)))

/-- The rescaled graph takes its horizontal coordinate from the original
source, not the rescaled window. -/
def ContinuationStrip.boundaryParam_chartGraph (u : ContinuationStrip D lower upper input output)
    (a : M) (side : Bool) (s ε : ℝ) (z : R2) : G :=
  let w := continuationBoundaryParam side s ε z
  WithLp.toLp 2 ((r2).symm w, extChartAt Iₑ a (stripMap u.map w))

theorem ContinuationData.chartGraphEnd_vertical (D : ContinuationData form) (a : M)
    (q : G) (v : E) :
    D.chartGraphEnd a q (WithLp.toLp 2 ((0 : ℂ), v)) =
      WithLp.toLp 2 ((0 : ℂ), Jchart a D.targetStructure (r2 q.fst, q.snd) v) := by
  simp [ContinuationData.chartGraphEnd]

/-- The graph endomorphism is smooth on the open selected target chart. -/
theorem ContinuationData.contDiffOn_chartGraphEnd (D : ContinuationData form)
    (hω : form.IsNondegenerate) (a : M) :
    ContDiffOn ℝ ∞ (D.chartGraphEnd a)
      (WithLp.ofLp ⁻¹' (univ ×ˢ (chartAt E a).target)) := by
  let T : Set (R2 × E) := univ ×ˢ (chartAt E a).target
  let b : ℂ × E → R2 × E := fun q ↦ (r2 q.1, q.2)
  have hb : ContDiff ℝ ∞ b := ((r2).contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hJ : ContDiffOn ℝ ∞ (Jchart a D.targetStructure) T :=
    JainFirst.UREG.contDiffOn_almostComplexInChartAt D.complexStructure a
  have hX : ContDiffOn ℝ ∞
      (Xchart a (fun w x ↦ D.hamiltonian (w, x))) T :=
    JainFirst.UREG.contDiffOn_hamiltonianVectorFieldInChartAt form hω (by simp)
      (D.hamiltonian.contMDiff.of_le (by simp)) a
  let L : E →L[ℝ] (ℂ →L[ℝ] E) := ContinuousLinearMap.smulRightL ℝ ℂ E Complex.imCLM
  exact TauCeti.Floer.contDiffOn_graphStructure
    (hJ.comp hb.contDiffOn (mapsTo_preimage b T))
    (L.contDiff.comp_contDiffOn (hX.comp hb.contDiffOn (mapsTo_preimage b T)))

/-- The autonomous chart graph squares to minus one on the actual chart. -/
theorem ContinuationData.chartGraphEnd_square (D : ContinuationData form)
    (a : M) {q : G} (hq : q.snd ∈ (extChartAt Iₑ a).target) (v : G) :
    D.chartGraphEnd a q (D.chartGraphEnd a q v) = -v :=
  TauCeti.Floer.graphStructure_graphStructure
    (TauCeti.Floer.almostComplexInChartAt_apply_apply hq (r2 q.fst)) v

omit [FiniteDimensional ℝ E] in
/-- The exact derivative product for the graph on a closed half-plane
window. The source component is the same signed linear dilation as the
original strip coordinate. -/
theorem ContinuationStrip.boundaryParam_chartGraph_derivativeWithin
    (u : ContinuationStrip D lower upper input output)
    (a : M) (side : Bool) (s ε : ℝ) {Ω : Set R2} (hΩ : IsOpen Ω)
    (hstrip : MapsTo (continuationBoundaryParam side s ε) (upperHalf ∩ Ω) closedStrip)
    (hchart : MapsTo (stripMap u.map ∘ continuationBoundaryParam side s ε)
      (upperHalf ∩ Ω) (extChartAt Iₑ a).source) {z : R2} (hz : z ∈ upperHalf ∩ Ω) :
    let A := continuationBoundaryParam side s ε
    let e := continuationBoundaryScale side ε
    let f := extChartAt Iₑ a ∘ stripMap u.map ∘ A
    fderivWithin ℝ (u.boundaryParam_chartGraph a side s ε) upperHalf z =
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ E).symm.toContinuousLinearMap.comp
        (((r2).symm.toContinuousLinearMap.comp (e • ContinuousLinearMap.id ℝ R2)).prod
          (fderivWithin ℝ f upperHalf z)) := by
  let A := continuationBoundaryParam side s ε
  let e := continuationBoundaryScale side ε
  let f := extChartAt Iₑ a ∘ stripMap u.map ∘ A
  let RA := (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ E).symm
  have hsmA : ContDiff ℝ ∞ A := by
    change ContDiff ℝ ∞ (fun w : R2 ↦ continuationBoundaryCenter side s + e • w)
    fun_prop
  have hsm : ContMDiffOn P Iₑ ∞ (stripMap u.map ∘ A) (upperHalf ∩ Ω) :=
    u.smooth.comp hsmA.contMDiff.contMDiffOn hstrip
  have hf : ContDiffOn ℝ ∞ f (upperHalf ∩ Ω) :=
    ((contMDiffOn_extChartAt (x := a)).comp hsm
      (fun z hz ↦ by rw [← extChartAt_source Iₑ]; exact hchart hz)).contDiffOn
  have hfd : DifferentiableWithinAt ℝ f upperHalf z :=
    (differentiableWithinAt_inter (hΩ.mem_nhds hz.2)).1 (hf.differentiableOn (by simp) _ hz)
  have heA : HasFDerivAt A (e • ContinuousLinearMap.id ℝ R2) z :=
    hasFDerivAt_affine _ _ _
  have hb : HasFDerivAt ((r2).symm ∘ A)
      ((r2).symm.toContinuousLinearMap.comp (e • ContinuousLinearMap.id ℝ R2)) z :=
    (r2).symm.hasFDerivAt.comp z heA
  have hp := hb.hasFDerivWithinAt.prodMk hfd.hasFDerivWithinAt
  have hdf : HasFDerivWithinAt (u.boundaryParam_chartGraph a side s ε)
      (RA.toContinuousLinearMap.comp
        (((r2).symm.toContinuousLinearMap.comp (e • ContinuousLinearMap.id ℝ R2)).prod
          (fderivWithin ℝ f upperHalf z))) upperHalf z :=
    RA.hasFDerivAt.comp_hasFDerivWithinAt z hp
  exact hdf.fderivWithin (uniqueDiffOn_upperHalf z hz.1)

/-- On each signed closed half-plane window, the actual continuation chart
graph solves the unperturbed equation for the single autonomous graph
structure. The Hamiltonian has been encoded in the graph endomorphism;
it has not been removed from the original strip. -/
theorem ContinuationStrip.boundaryParam_chartGraph_equationWithin
    (hω : form.IsNondegenerate) (u : ContinuationStrip D lower upper input output)
    (a : M) (side : Bool) (s ε : ℝ) {Ω : Set R2} (hΩ : IsOpen Ω)
    (hstrip : MapsTo (continuationBoundaryParam side s ε) (upperHalf ∩ Ω) closedStrip)
    (hchart : MapsTo (stripMap u.map ∘ continuationBoundaryParam side s ε)
      (upperHalf ∩ Ω) (extChartAt Iₑ a).source) {z : R2} (hz : z ∈ upperHalf ∩ Ω) :
    let g := u.boundaryParam_chartGraph a side s ε
    let L := fderivWithin ℝ g upperHalf z
    L (0, 1) = D.chartGraphEnd a (g z) (L (1, 0)) := by
  let A := continuationBoundaryParam side s ε
  let e := continuationBoundaryScale side ε
  let f := extChartAt Iₑ a ∘ stripMap u.map ∘ A
  let g := u.boundaryParam_chartGraph a side s ε
  have hg (d : R2) : fderivWithin ℝ g upperHalf z d =
      WithLp.toLp 2 ((r2).symm (e • d), fderivWithin ℝ f upperHalf z d) := by
    have h := DFunLike.congr_fun
      (u.boundaryParam_chartGraph_derivativeWithin a side s ε hΩ hstrip hchart hz) d
    simpa [f, A, e, g] using h
  have hs : (r2).symm ((1, 0) : R2) = 1 := by
    apply (r2).injective
    simp [Complex.equivRealProdCLM_apply]
  have ht : (r2).symm ((0, 1) : R2) = Complex.I := by
    apply (r2).injective
    simp [Complex.equivRealProdCLM_apply]
  have hEq := u.boundaryParam_chart_equationWithin hω a side s ε hΩ hstrip hchart hz
  change fderivWithin ℝ g upperHalf z (0, 1) =
    D.chartGraphEnd a (g z) (fderivWithin ℝ g upperHalf z (1, 0))
  rw [hg (0, 1), hg (1, 0), map_smul, map_smul, hs, ht]
  rw [ContinuationData.chartGraphEnd, TauCeti.Floer.graphStructure_apply]
  rw [WithLp.ext_iff, Prod.ext_iff]
  constructor
  · simp [mul_comm]
  · simpa [g, A, e, f, Function.comp_def, ContinuationStrip.boundaryParam_chartGraph, mul_comm]
      using hEq

end JainFirst.Floer
