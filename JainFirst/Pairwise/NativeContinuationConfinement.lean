module

public import JainFirst.Floer.ContinuationCore
public import JainFirst.Pairwise.NativeFloerConfinement
public import JainFirst.Pairwise.NativePlanarRigidity
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain

/-!
# Uniform confinement for actual moving-boundary continuation strips

The native domain-dependent Floer equation gives holomorphic projection
where the perturbation data split. The same compact rectangle confines all
solutions whenever it bounds the geometric boundary tracks and end maps.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped Topology Manifold ContDiff

namespace JainFirst.Pairwise.NativeContinuationConfinement

open Floer NativePlanarBarrier NativePlanarProjection NativeFloerConfinement

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- Project the actual compactified continuation map by a native smooth map. -/
def projectedMap (π : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯)
    (u : ContinuationStrip D lower upper input output) : C(ChordInterval × ChordInterval, ℂ) :=
  (⟨π, π.property.continuous⟩ : C(M, ℂ)).comp u.map

private theorem strip_mdifferentiable (u : ContinuationStrip D lower upper input output)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z := by
  have ho : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  exact ((u.smooth.mono (show openStrip ⊆ closedStrip from
    fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩)).mdifferentiableOn
    (by simp) z hz).mdifferentiableAt (ho.mem_nhds hz)

/-- Native Cauchy--Riemann projection for length-dependent continuation data. -/
theorem projectedMap_differentiableAt
    (π : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (u : ContinuationStrip D lower upper input output)
    {z : ℂ} (hz : z.im ∈ Ioo (0 : ℝ) 1)
    (hJ : ∀ v : TangentSpace I (stripMap u.map (z.re, z.im)),
      mvfderiv I π (stripMap u.map (z.re, z.im))
        (D.complexStructure.tangentEndomorphism ((z.re, z.im), stripMap u.map (z.re, z.im)) v) =
      Complex.I * mvfderiv I π (stripMap u.map (z.re, z.im)) v)
    (hX : mvfderiv I π (stripMap u.map (z.re, z.im))
      (form.hamiltonianVectorField (fun x ↦ D.hamiltonian ((z.re, z.im), x))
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
  rw [map_add, map_zero, hJ, continuationTimeDerivative, map_sub, hX, sub_zero] at he
  have hcomp := mvfderiv_comp (z.re, z.im) hp hu
  rw [mvfderiv_eq_fderiv] at hcomp
  change fderiv ℝ (π ∘ stripMap u.map) (z.re, z.im) = _ at hcomp
  rw [hcomp]
  exact he

/-- Analyticity on an open target region follows from the actual continuation
equation, including its length-dependent Hamiltonian and complex structure. -/
theorem projectedMap_analyticAt
    (π : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (u : ContinuationStrip D lower upper input output)
    {W : Set ℂ} (hW : IsOpen W)
    (hJ : ∀ (z : ℝ × ℝ) (x : M), π x ∈ W → ∀ v : TangentSpace I x,
      mvfderiv I π x (D.complexStructure.tangentEndomorphism (z, x) v) =
        Complex.I * mvfderiv I π x v)
    (hX : ∀ (z : ℝ × ℝ) (x : M), π x ∈ W →
      mvfderiv I π x (form.hamiltonianVectorField (fun y ↦ D.hamiltonian (z, y)) x) = 0)
    {z : ℂ} (hz : z.im ∈ Ioo (0 : ℝ) 1)
    (hzW : complexStripMap (projectedMap π u) z ∈ W) :
    AnalyticAt ℂ (complexStripMap (projectedMap π u)) z := by
  let O := Complex.im ⁻¹' Ioo (0 : ℝ) 1 ∩ complexStripMap (projectedMap π u) ⁻¹' W
  have ho : IsOpen O := (isOpen_Ioo.preimage Complex.continuous_im).inter
    (hW.preimage (continuous_complexStripMap (projectedMap π u)))
  have hd : DifferentiableOn ℂ (complexStripMap (projectedMap π u)) O := by
    intro w hw
    exact (projectedMap_differentiableAt π u hw.1
      (hJ (w.re, w.im) (stripMap u.map (w.re, w.im)) hw.2)
      (hX (w.re, w.im) (stripMap u.map (w.re, w.im)) hw.2)).differentiableWithinAt
  exact hd.analyticAt (ho.mem_nhds ⟨hz, hzW⟩)

/-- One compact rectangle confines all actual native continuation solutions
for boundary tracks with the stated common horizontal ends. The rectangle
is determined before choosing the solution. -/
theorem native_continuation_mem_window
    (π : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (u : ContinuationStrip D lower upper input output)
    (R B : ℝ) (F : Finset ℝ)
    (hinput : ∀ t, π (input t) ∈ window R B)
    (houtput : ∀ t, π (output t) ∈ window R B)
    (hlower : ∀ s x, x ∈ lower s → |(π x).im| ≤ B ∧
      (R < |(π x).re| → (π x).im ∈ F))
    (hupper : ∀ s x, x ∈ upper s → |(π x).im| ≤ B ∧
      (R < |(π x).re| → (π x).im ∈ F))
    (hJ : ∀ (z : ℝ × ℝ) (x : M), π x ∉ window R B → ∀ v : TangentSpace I x,
      mvfderiv I π x (D.complexStructure.tangentEndomorphism (z, x) v) =
        Complex.I * mvfderiv I π x v)
    (hX : ∀ (z : ℝ × ℝ) (x : M), π x ∉ window R B →
      mvfderiv I π x (form.hamiltonianVectorField (fun y ↦ D.hamiltonian (z, y)) x) = 0) :
    ∀ p, π (u.map p) ∈ window R B := by
  apply compactified_mem_window (projectedMap π u) R B F
  · intro t
    change π (u.map (chordStart, t)) ∈ window R B
    rw [u.atOutput]
    exact houtput t
  · intro t
    change π (u.map (chordFinish, t)) ∈ window R B
    rw [u.atInput]
    exact hinput t
  · exact fun s ↦ hlower s _ (u.atLower s)
  · exact fun s ↦ hupper s _ (u.atUpper s)
  · intro z hz hzW
    exact projectedMap_analyticAt π u (isCompact_window R B).isClosed.isOpen_compl
      hJ hX hz hzW

/-- The same native continuation equation has diagonal-fibre rigidity;
the target need only be split near the distinguished fibre. -/
theorem native_continuation_constant_projection
    (π : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (u : ContinuationStrip D lower upper input output)
    {c : ℂ} {W : Set ℂ} (hW : IsOpen W) (hc : c ∈ W)
    (hb : ∀ a, π (u.map (a, chordStart)) = c)
    (hJ : ∀ (z : ℝ × ℝ) (x : M), π x ∈ W → ∀ v : TangentSpace I x,
      mvfderiv I π x (D.complexStructure.tangentEndomorphism (z, x) v) =
        Complex.I * mvfderiv I π x v)
    (hX : ∀ (z : ℝ × ℝ) (x : M), π x ∈ W →
      mvfderiv I π x (form.hamiltonianVectorField (fun y ↦ D.hamiltonian (z, y)) x) = 0) :
    ∀ p, π (u.map p) = c := by
  exact NativePlanarRigidity.compactified_eq_of_constant_boundary
    (projectedMap π u) hW hc hb
    (fun z hz hzW ↦ projectedMap_analyticAt π u hW hJ hX hz hzW)

/-- The continuation projection restricts to the already formalized ordinary
strip projection on length-independent data. -/
@[simp] theorem projectedMap_toContinuation
    {D' : StripData form} {L₀ L₁ : Set M} {a b : HamiltonianChord D' L₀ L₁}
    (π : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (u : Strip D' a b) :
    projectedMap π u.toContinuation = NativePlanarProjection.projectedMap π u := rfl

end JainFirst.Pairwise.NativeContinuationConfinement
