module

public import JainFirst.Pairwise.NativePlanarBarrier
public import JainFirst.Floer.StripCore
public import Mathlib.Analysis.Complex.Conformal
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import all Mathlib.Analysis.Complex.Basic
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripDomain

/-!
# The actual Floer equation gives holomorphic planar projection

The assumptions concern the geometric perturbation data: the projection
intertwines the almost complex structures and kills the Hamiltonian field.
Complex differentiability of the projected strip is proved from the native
`Floer.Strip.equation` and its native smoothness field.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped Topology Manifold ContDiff

namespace JainFirst.Pairwise.NativePlanarProjection

open Floer NativePlanarBarrier

/-- The two-real-variable Cauchy--Riemann equation implies ordinary complex
differentiability after the standard real-coordinate identification. -/
theorem differentiableAt_complex_of_real_CR
    {g : ℝ × ℝ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℝ g (z.re, z.im))
    (hCR : fderiv ℝ g (z.re, z.im) (1, 0) +
      Complex.I * fderiv ℝ g (z.re, z.im) (0, 1) = 0) :
    DifferentiableAt ℂ (fun w : ℂ ↦ g (w.re, w.im)) z := by
  let e := Complex.equivRealProdCLM
  have hd := hg.hasFDerivAt.comp z e.hasFDerivAt
  apply differentiableAt_complex_iff_differentiableAt_real.mpr
  refine ⟨hd.differentiableAt, ?_⟩
  change fderiv ℝ (g ∘ e) z Complex.I = Complex.I • fderiv ℝ (g ∘ e) z 1
  rw [hd.fderiv]
  change fderiv ℝ g (z.re, z.im) (0, 1) =
    Complex.I * fderiv ℝ g (z.re, z.im) (1, 0)
  have hh := congrArg (fun w : ℂ ↦ Complex.I * w) hCR
  simp only [mul_add, ← mul_assoc, Complex.I_mul_I, neg_one_mul, mul_zero] at hh
  linear_combination -hh

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- Project the actual compactified strip by a native smooth complex-valued map. -/
def projectedMap (π : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (u : Strip D input output) :
    C(ChordInterval × ChordInterval, ℂ) :=
  (⟨π, π.property.continuous⟩ : C(M, ℂ)).comp u.map

private theorem strip_mdifferentiable (u : Strip D input output)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z := by
  have ho : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  exact ((u.smooth.mono (show openStrip ⊆ closedStrip from
    fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩)).mdifferentiableOn
    (by simp) z hz).mdifferentiableAt (ho.mem_nhds hz)

/-- Native Cauchy--Riemann transport at an actual interior strip point. -/
theorem projectedMap_differentiableAt
    (π : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (u : Strip D input output)
    {z : ℂ} (hz : z.im ∈ Ioo (0 : ℝ) 1)
    (hJ : ∀ v : TangentSpace I (stripMap u.map (z.re, z.im)),
      mvfderiv I π (stripMap u.map (z.re, z.im))
        (D.complexStructure.tangentEndomorphism (z.im, stripMap u.map (z.re, z.im)) v) =
      Complex.I * mvfderiv I π (stripMap u.map (z.re, z.im)) v)
    (hX : mvfderiv I π (stripMap u.map (z.re, z.im))
      (form.hamiltonianVectorField (fun x ↦ D.hamiltonian (z.im, x))
        (stripMap u.map (z.re, z.im))) = 0) :
    DifferentiableAt ℂ (complexStripMap (projectedMap π u)) z := by
  have hu := strip_mdifferentiable u (z := (z.re, z.im)) hz
  have hp : MDifferentiableAt I 𝓘(ℝ, ℂ) π (stripMap u.map (z.re, z.im)) :=
    π.property.mdifferentiableAt (by simp)
  have hg := hp.comp (z.re, z.im) hu
  have hg' : DifferentiableAt ℝ (π ∘ stripMap u.map) (z.re, z.im) :=
    mdifferentiableAt_iff_differentiableAt.mp hg
  apply differentiableAt_complex_of_real_CR hg'
  have he := congrArg (mvfderiv I π (stripMap u.map (z.re, z.im)))
    (u.equation (z.re, z.im) hz)
  rw [map_add, map_zero, hJ, stripTimeDerivative, map_sub, hX, sub_zero] at he
  have hc := mvfderiv_comp (z.re, z.im) hp hu
  rw [mvfderiv_eq_fderiv] at hc
  change fderiv ℝ (π ∘ stripMap u.map) (z.re, z.im) = _ at hc
  rw [hc]
  exact he

/-- On an open planar region where the perturbation data are split, the
actual projected Floer strip is holomorphic. No projected-equation field
or analyticity certificate is assumed. -/
theorem projectedMap_analyticAt
    (π : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (u : Strip D input output)
    {U : Set ℂ} (hU : IsOpen U)
    (hJ : ∀ (t : ℝ) (x : M), π x ∈ U → ∀ v : TangentSpace I x,
      mvfderiv I π x (D.complexStructure.tangentEndomorphism (t, x) v) =
        Complex.I * mvfderiv I π x v)
    (hX : ∀ (t : ℝ) (x : M), π x ∈ U →
      mvfderiv I π x (form.hamiltonianVectorField (fun y ↦ D.hamiltonian (t, y)) x) = 0)
    {z : ℂ} (hz : z.im ∈ Ioo (0 : ℝ) 1)
    (hzU : complexStripMap (projectedMap π u) z ∈ U) :
    AnalyticAt ℂ (complexStripMap (projectedMap π u)) z := by
  let O := Complex.im ⁻¹' Ioo (0 : ℝ) 1 ∩ complexStripMap (projectedMap π u) ⁻¹' U
  have ho : IsOpen O := (isOpen_Ioo.preimage Complex.continuous_im).inter
    (hU.preimage (continuous_complexStripMap (projectedMap π u)))
  have hd : DifferentiableOn ℂ (complexStripMap (projectedMap π u)) O := by
    intro w hw
    exact (projectedMap_differentiableAt π u hw.1
      (hJ w.im (stripMap u.map (w.re, w.im)) hw.2)
      (hX w.im (stripMap u.map (w.re, w.im)) hw.2)).differentiableWithinAt
  exact hd.analyticAt (ho.mem_nhds ⟨hz, hzU⟩)

/-- The native planar projection is literally first projection for a
product target. This identifies the map used by the confinement proof. -/
theorem projectedMap_fst
    {E' H' M' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    {formProduct : SmoothTwoForm ((𝓘(ℝ, ℂ)).prod I') (ℂ × M')}
    {P : StripData formProduct} {A B : Set (ℂ × M')}
    {a b : HamiltonianChord P A B} (u : Strip P a b)
    (p : ChordInterval × ChordInterval) :
    projectedMap (⟨Prod.fst, contMDiff_fst⟩ :
      C^∞⟮(𝓘(ℝ, ℂ)).prod I', ℂ × M'; 𝓘(ℝ, ℂ), ℂ⟯) u p = (u.map p).1 := rfl

end JainFirst.Pairwise.NativePlanarProjection
