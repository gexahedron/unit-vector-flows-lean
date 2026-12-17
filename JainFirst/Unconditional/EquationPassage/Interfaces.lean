module

public import JainFirst.Unconditional.OrdinaryStage.Interfaces
public import JainFirst.StripBubble2Native
public import JainFirst.Floer.StripLongitudinalShift

/-!
# Passage of the equation to the principal limits: statements (no proofs)

Blueprint action `equation-convergence` ("Pass the equation to required principal limits"). Its inputs are
`small-energy` (`ordinaryStageFamily_exists_smallEnergy_strip`), the class `OrdinaryStageFamily` of
`ordinary-stage-data`, and `equation-convergence--physical-data` (used in the consumer fit only).

**The windows.** A principal level of an ordinary low-dimensional limit is read through the longitudinal
translations `w m = (u m).longitudinalShift (c m)` of the original strips `u m` of one fixed stage datum
`P.data s` (same chords, same two branes `G.vertexConstraint`, `edgeStage s`). Its window is the closed
strip minus a finite exceptional set `Z` (the points where energy concentrates; `Z = ∅` for a level without
bubbles). The hypothesis `WindowEnergySmall δ w Z` says that energy does not concentrate on the window at
the level `δ`: every point off `Z` has a disc whose energy is eventually below `δ`.

**The conclusion.** `PrincipalLimit A L₀ L₁ w Z v` says that `v` is a principal limit of `w` on that
window: the translated maps converge to `v` locally uniformly; `v` is smooth up to both boundary lines; it
satisfies the actual Hamiltonian–perturbed Cauchy–Riemann equation of `A` (same Hamiltonian, same
time-dependent structure, written exactly as `Floer.Strip.equation`) at every interior point; its two
boundary lines lie on `L₀` and `L₁`; and every chart derivative of the translated maps converges locally
uniformly to that of `v`. No ends, finite energy or behaviour at `Z` of the limit are claimed.

**The action** (`PrincipalEquationPassage`): for every member `P` there is one threshold `δ > 0` such that, for every
stage, pair of chords, sequence of strips, centres and finite `Z` with `WindowEnergySmall δ`, (a) every
locally uniform limit of the *same* translated sequence is a principal limit, and (b) some subsequence has a
principal limit (Arzelà–Ascoli). The extraction of the centres, of the sets `Z` and of a common subsequence
for all levels belongs to `ordered-levels`; ends, energy and the points of `Z` to the compactification
actions (see `research/agents/weight_actions/eqconv/STATE.md`).
-/

@[expose] public noncomputable section

open Filter Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.EquationPassage

open JainFirst.Floer JainFirst.Pairwise JainFirst.StripCompactness JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false

/-! ## Any fixed strip datum -/

section General

variable {Em Hm M : Type} [NormedAddCommGroup Em] [NormedSpace ℝ Em] [TopologicalSpace Hm]
  {I : ModelWithCorners ℝ Em Hm} [MetricSpace M] [ChartedSpace Hm M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M} {x y : HamiltonianChord A L₀ L₁}

/-- No energy concentration at the level `δ` on the window `complexStrip \ Z`: every point of the
window has a disc on which the energy of the strips is eventually below `δ`. -/
def WindowEnergySmall (δ : ℝ) (w : ℕ → Strip A x y) (Z : Finset ℂ) : Prop :=
  ∀ z ∈ complexStrip \ (Z : Set ℂ), ∃ r > 0, ∀ᶠ m in atTop,
    ∫ ζ in ball z r ∩ complexStrip, (w m).complexDensity ζ < δ

/-- A map of the complex source read in the real strip coordinates `(s, t)`. -/
def realRead (v : ℂ → M) : ℝ × ℝ → M := v ∘ Complex.equivRealProdCLM.symm

/-- The actual Floer equation of `A` for a map `v` of the complex source at the real strip point `z`,
written exactly as `Floer.Strip.equation` (real coordinates `z = (s, t)`, `F = realRead v`). -/
def FloerEquationAt (A : StripData form) (v : ℂ → M) (z : ℝ × ℝ) : Prop :=
  mfderiv 𝓘(ℝ, ℝ × ℝ) I (realRead v) z (1, 0) +
    A.complexStructure.tangentEndomorphism (z.2, realRead v z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (realRead v) z (0, 1) -
        form.hamiltonianVectorField (fun q ↦ A.hamiltonian (z.2, q)) (realRead v z)) = 0

variable (A L₀ L₁) in
/-- `v` is a principal limit of the strips `w` on the window `complexStrip \ Z`: locally uniform
convergence, smoothness up to both boundary lines, the actual Floer equation of `A` at every interior
point, the two boundary conditions, and locally uniform convergence of every chart derivative. -/
def PrincipalLimit (w : ℕ → Strip A x y) (Z : Finset ℂ) (v : ℂ → M) : Prop :=
  TendstoLocallyUniformlyOn (fun m ↦ (w m).complexMap) v atTop (complexStrip \ (Z : Set ℂ)) ∧
  ContMDiffOn 𝓘(ℝ, ℂ) I ∞ v (complexStrip \ (Z : Set ℂ)) ∧
  (∀ z ∈ Floer.openStrip, Complex.equivRealProdCLM.symm z ∉ (Z : Set ℂ) →
    FloerEquationAt A v z) ∧
  (∀ z ∈ complexStrip \ (Z : Set ℂ), z.im = 0 → v z ∈ L₀) ∧
  (∀ z ∈ complexStrip \ (Z : Set ℂ), z.im = 1 → v z ∈ L₁) ∧
  ∀ (p : M) (k : ℕ), TendstoLocallyUniformlyOn
    (fun m ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ (w m).complexMap) complexStrip)
    (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) complexStrip) atTop
    ((complexStrip \ (Z : Set ℂ)) ∩ v ⁻¹' (extChartAt I p).source)

variable (A L₀ L₁) in
/-- Equation passage for one strip datum with threshold `δ`: on a window without concentration at
level `δ`, (a) every locally uniform limit of the same sequence is a principal limit, and (b) some
subsequence has a principal limit. -/
def EquationPassageAt (δ : ℝ) : Prop :=
  ∀ (x y : HamiltonianChord A L₀ L₁) (w : ℕ → Strip A x y) (Z : Finset ℂ),
    WindowEnergySmall δ w Z →
      (∀ v : ℂ → M, TendstoLocallyUniformlyOn (fun m ↦ (w m).complexMap) v atTop
          (complexStrip \ (Z : Set ℂ)) → PrincipalLimit A L₀ L₁ w Z v) ∧
      ∃ (σ : ℕ → ℕ) (v : ℂ → M), StrictMono σ ∧ PrincipalLimit A L₀ L₁ (w ∘ σ) Z v

end General

/-! ## Every member of the class of ordinary-stage families -/

section Members

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : Dart E → Vec3) {ε : ℝ}
  (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : JainFirst.Analysis.HilbertParameters)

/-- **Action `equation-convergence`.** For every member `P` of the class there is one threshold
`δ > 0` such that for every stage `s`, every pair of chords, every sequence `u` of original strips of
`P.data s`, every sequence of centres `c` and every finite exceptional set `Z`: if the translated strips
`(u m).longitudinalShift (c m)` have no energy concentration at level `δ` off `Z`, then (a) every locally
uniform limit of the same translated sequence on `complexStrip \ Z` is a principal limit (smooth, the
actual Floer equation of `P.data s`, boundary on `G.vertexConstraint` and `edgeStage s`, all jets), and
(b) some subsequence has a principal limit. -/
def PrincipalEquationPassage : Prop :=
  ∀ P : OrdinaryStageFamily G φ a F aL, ∃ δ > 0, ∀ (s : Finset E)
    (x y : HamiltonianChord (P.data s) G.vertexConstraint (edgeStage s))
    (u : ℕ → Strip (P.data s) x y) (c : ℕ → ℝ) (Z : Finset ℂ),
    WindowEnergySmall δ (fun m ↦ (u m).longitudinalShift (c m)) Z →
      (∀ v : ℂ → Dart E → UnitSphere,
          TendstoLocallyUniformlyOn (fun m ↦ ((u m).longitudinalShift (c m)).complexMap) v atTop
            (complexStrip \ (Z : Set ℂ)) →
        PrincipalLimit (P.data s) G.vertexConstraint (edgeStage s)
          (fun m ↦ (u m).longitudinalShift (c m)) Z v) ∧
      ∃ (σ : ℕ → ℕ) (v : ℂ → Dart E → UnitSphere), StrictMono σ ∧
        PrincipalLimit (P.data s) G.vertexConstraint (edgeStage s)
          (fun m ↦ (u (σ m)).longitudinalShift (c (σ m))) Z v

end Members

end JainFirst.Unconditional.EquationPassage
