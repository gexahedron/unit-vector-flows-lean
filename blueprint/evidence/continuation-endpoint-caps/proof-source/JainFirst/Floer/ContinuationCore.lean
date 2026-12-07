module

public import JainFirst.Floer.StripCore
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripDomain
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Native moving-boundary continuation strips

These are actual maps solving the domain-dependent Hamiltonian Floer equation.
The boundary tracks are indexed by the compactified horizontal coordinate,
so their two limiting values and the asymptotic maps are retained explicitly.
No existence, compactification, or continuation-count theorem is assumed.
-/

@[expose] public noncomputable section

open Set MeasureTheory TauCeti
open scoped Topology Manifold ContDiff

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Jointly smooth continuation data with both length and time dependence. -/
structure ContinuationData (form : SmoothTwoForm I M) where
  hamiltonian : C^∞⟮𝓘(ℝ, ℝ × ℝ).prod I, (ℝ × ℝ) × M; 𝓘(ℝ), ℝ⟯
  complexStructure : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ⊤
  tame : ∀ (z : ℝ × ℝ) (x : M) (v : TangentSpace I x), v ≠ 0 →
    0 < form.eval₂ x v (complexStructure.tangentEndomorphism (z, x) v)
  invariant : ∀ (z : ℝ × ℝ) (x : M) (v w : TangentSpace I x),
    form.eval₂ x (complexStructure.tangentEndomorphism (z, x) v)
      (complexStructure.tangentEndomorphism (z, x) w) = form.eval₂ x v w

variable {form : SmoothTwoForm I M}

set_option backward.isDefEq.respectTransparency false in
/-- Ordinary strip data are the length-independent continuation data. -/
def ContinuationData.ofStripData (D : StripData form) : ContinuationData form where
  hamiltonian := ⟨fun q ↦ D.hamiltonian (q.1.2, q.2),
    D.hamiltonian.property.comp
      (((contDiff_snd.contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞
        (Prod.snd : ℝ × ℝ → ℝ)).comp contMDiff_fst).prodMk contMDiff_snd)⟩
  complexStructure := D.complexStructure.comp ⟨Prod.snd, contDiff_snd.contMDiff⟩
  tame z x v := by
    simpa only [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.comp,
      ContMDiffAlmostComplexStructureFamily.ofContMDiff,
      ContMDiffSection.coeFn_mk, ContMDiffMap.coeFn_mk] using D.tame z.2 x v
  invariant z x v w := by
    simpa only [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.comp,
      ContMDiffAlmostComplexStructureFamily.ofContMDiff,
      ContMDiffSection.coeFn_mk, ContMDiffMap.coeFn_mk] using D.invariant z.2 x v w

/-- The native perturbed time derivative for domain-dependent data. -/
def continuationTimeDerivative (D : ContinuationData form)
    (u : C(ChordInterval × ChordInterval, M)) (z : ℝ × ℝ) :
    TangentSpace I (stripMap u z) :=
  mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u) z (0, 1) -
    form.hamiltonianVectorField (fun x ↦ D.hamiltonian (z, x)) (stripMap u z)

/-- The geometric energy density for continuation strips. -/
def continuationDensity (D : ContinuationData form)
    (u : C(ChordInterval × ChordInterval, M)) (z : ℝ × ℝ) : ℝ :=
  form.eval₂ (stripMap u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u) z (1, 0))
    (continuationTimeDerivative D u z)

/-- A finite-energy solution of the native continuation equation with
moving boundary conditions and its actual continuous asymptotic maps. -/
structure ContinuationStrip (D : ContinuationData form)
    (lower upper : ChordInterval → Set M) (input output : C(ChordInterval, M)) where
  map : C(ChordInterval × ChordInterval, M)
  atOutput : ∀ t, map (chordStart, t) = output t
  atInput : ∀ t, map (chordFinish, t) = input t
  atLower : ∀ s, map (s, chordStart) ∈ lower s
  atUpper : ∀ s, map (s, chordFinish) ∈ upper s
  smooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (stripMap map) closedStrip
  equation : ∀ z ∈ openStrip,
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap map) z (1, 0) +
      D.complexStructure.tangentEndomorphism (z, stripMap map z)
        (continuationTimeDerivative D map z) = 0
  finiteEnergy : IntegrableOn (continuationDensity D map) openStrip

set_option backward.isDefEq.respectTransparency false in
/-- The native ordinary strip embeds without changing any map, end,
boundary condition, derivative, or energy density. -/
def Strip.toContinuation {D : StripData form} {L₀ L₁ : Set M}
    {input output : HamiltonianChord D L₀ L₁} (u : Strip D input output) :
    ContinuationStrip (ContinuationData.ofStripData D) (fun _ ↦ L₀) (fun _ ↦ L₁)
      input.val output.val where
  map := u.map
  atOutput := u.atOutput
  atInput := u.atInput
  atLower := u.atLower
  atUpper := u.atUpper
  smooth := u.smooth
  equation z hz := by
    simpa only [ContinuationData.ofStripData, continuationTimeDerivative, stripTimeDerivative,
      ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.comp,
      ContMDiffAlmostComplexStructureFamily.ofContMDiff,
      ContMDiffSection.coeFn_mk, ContMDiffMap.coeFn_mk] using u.equation z hz
  finiteEnergy := u.finiteEnergy

@[simp] theorem Strip.toContinuation_map {D : StripData form} {L₀ L₁ : Set M}
    {input output : HamiltonianChord D L₀ L₁} (u : Strip D input output) :
    u.toContinuation.map = u.map := rfl

end JainFirst.Floer
