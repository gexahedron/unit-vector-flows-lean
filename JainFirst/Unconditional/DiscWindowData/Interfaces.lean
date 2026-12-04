module

public import JainFirst.Unconditional.OrdinaryStage.Interfaces
public import JainFirst.NativeInterface.V2.Boundary
public import JainFirst.Floer.UnaryStripPerturbations
public import JainFirst.Unconditional.Extraction.StripGauge

/-!
# Physical data on minimal-disc windows: statements (no proofs)

Blueprint action `equation-convergence--disc-window-data`. Its inputs are the class
`OrdinaryStageFamily G φ a F aL` of the node `ordinary-stage-data` and its proved boundary values
`roundBoundaryData` (`ordinary-stage-data--round-boundary-data`).

**The disc windows.** At the disc vertex of a minimal-disc limit (a stationary strip carrying a
Maslov-two disc, `FaceRealization`, `.inr` branch), the clause `EquationConverges` of
`NativeInterface.V2.ParametrizedConverges` compares the unary data of the sequence, pulled back by
the vertex gauges, with the data of the disc component: one-form `0` and structure the label
structure (`BuildingComponent.oneForm`, `BuildingComponent.structure`). The gauges zoom into a
boundary point of the strip. The unary datum of a strip datum `A` on a domain `d` has one-form
`d(unaryTime d) · H(unaryTime d, ·)` and structure `J(unaryTime d, ·)`, so everything is governed
by the pulled-back strip time `τ_m = unaryTime (dseq m) ∘ affineRead (r m)` (`pulledTime`).

**Statements.**
* `TimeCollapses dseq r locus t₀`: the hypothesis of the general statement. It concerns only the
  gauges and the scalar function `τ_m`: near every compact subset `K` of the locus the gauges
  eventually send the locus into the punctured discs of `dseq m`, and `τ_m → t₀` with every
  within derivative, uniformly on `K`.
* `DiscWindowDataConverges A` (any manifold, any strip datum `A`): under `TimeCollapses`, the
  pulled-back one-forms converge to `0` and the pulled-back structures to the structure of `A` at
  the time `t₀`, in the shape `EquationConverges`.
* `MemberDiscWindowDataConverges`: for every member and stage and `t₀ ∈ {0, 1}`, the target
  structure is the round structure `potentialProductStructure (Dart E)`: the `.disc` target of the
  graph application.
* `BoundaryWindowsCollapse`: the explicit boundary rescaling gauges
  `boundaryWindowGauge d σ (2t₀ - 1) ε` (in the upper half-plane coordinate of `d`, the map
  `ζ ↦ (2t₀ - 1) + εζ` after the strip translation `σ`, with the disc read through `cayleyGL`)
  satisfy `TimeCollapses` for every locus in `closedDisc \ {1}` (`1 = cayleyGL • ∞` is the node
  flag), for any domains, translations and scales `ε m → 0⁺`.
* `MemberBoundaryWindowDataConverges`: the unconditional member statement along these gauges.
-/

@[expose] public noncomputable section

open Filter Set TauCeti Topology
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.Unconditional.DiscWindowData

open JainFirst.Floer JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Extraction JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false

/-- The strip time of the domain `d`, pulled back by the affine read of the sphere automorphism
`r` (the reparametrization of `EquationConverges`). -/
def pulledTime (d : PolygonDomain 1) (r : SphereAutomorphism) (z : ℂ) : ℝ :=
  UnaryStrip.unaryTime d (affineRead r z)

/-- **Time collapse** of the gauges `r` on the domains `dseq` to the time `t₀`, on `locus`. For
every compact `K ⊆ locus`:
* there is an open `U ⊇ K` such that eventually `r m` sends `locus ∩ U` into the punctured disc of
  `dseq m` (finite points: the affine read is the actual value there);
* the pulled-back times converge to the constant `t₀` together with all their within derivatives
  on `locus`, uniformly on `K`.
Only the gauges and the scalar time enter; no Floer datum. -/
def TimeCollapses (dseq : ℕ → PolygonDomain 1) (r : ℕ → SphereAutomorphism) (locus : Set ℂ)
    (t₀ : ℝ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ locus →
    (∃ U : Set ℂ, IsOpen U ∧ K ⊆ U ∧ ∀ᶠ m in atTop, ∀ z ∈ locus ∩ U,
        r m (z : OnePoint ℂ) ∈ (fun w : ℂ ↦ (w : OnePoint ℂ)) '' (dseq m).surface) ∧
    ∀ k : ℕ, TendstoUniformlyOn
      (fun m ↦ iteratedFDerivWithin ℝ k (pulledTime (dseq m) (r m)) locus)
      (iteratedFDerivWithin ℝ k (fun _ : ℂ ↦ t₀) locus) atTop K

/-! ## Any fixed strip datum -/

section General

variable {Em Hm M : Type} [NormedAddCommGroup Em] [NormedSpace ℝ Em] [TopologicalSpace Hm]
  {I : ModelWithCorners ℝ Em Hm} [MetricSpace M] [ChartedSpace Hm M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- **General statement (A).** For a fixed strip datum `A`: along any gauges whose pulled-back
strip time collapses to `t₀` on a locus with unique derivatives, the pulled-back unary one-forms
of `A` converge to `0` and the pulled-back unary structures converge to the structure of `A` at
the time `t₀`, with every chart derivative, uniformly on compacts (`EquationConverges`). -/
def DiscWindowDataConverges (A : StripData form) : Prop :=
  ∀ (dseq : ℕ → PolygonDomain 1) (r : ℕ → SphereAutomorphism) (locus : Set ℂ) (t₀ : ℝ),
    UniqueDiffOn ℝ locus → TimeCollapses dseq r locus t₀ →
    EquationConverges (I := I)
      (fun m ↦ NativeInterface.oneForm (UnaryStrip.polygonData A (dseq m)))
      (fun m w ↦ ((UnaryStrip.polygonData A (dseq m)).complexStructure w).toEndomorphism)
      (fun _ _ _ ↦ 0)
      (fun _ y ↦ A.complexStructure.tangentEndomorphism (t₀, y))
      r locus

end General

/-! ## Explicit boundary rescaling windows -/

/-- The affine map `ζ ↦ c + ε ζ` as a Möbius matrix (`ε ≠ 0`; the identity for `ε = 0`, which is
never used). -/
def rescaleGL (c : ℂ) (ε : ℝ) : GL (Fin 2) ℂ :=
  if hε : ε = 0 then 1 else
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![(ε : ℂ), c; 0, 1] (by
      simpa [Matrix.det_fin_two_of] using hε)

/-- The boundary rescaling window: read the closed disc in the upper half-plane by `cayleyGL⁻¹`
(the node flag `1 = cayleyGL • ∞` goes to `∞`), rescale `ζ ↦ c + ε ζ` at the boundary point `c`,
translate by `σ` in the strip coordinate, and map to the domain `d` by its upper half-plane chart. -/
def boundaryWindowGL (d : PolygonDomain 1) (σ : ℝ) (c : ℂ) (ε : ℝ) : GL (Fin 2) ℂ :=
  upperGL d * shiftGL σ * rescaleGL c ε * cayleyGL⁻¹

/-- The boundary rescaling window as a sphere automorphism. -/
def boundaryWindowGauge (d : PolygonDomain 1) (σ : ℝ) (c : ℂ) (ε : ℝ) : SphereAutomorphism :=
  Diffeomorph.constSmul 𝓘(ℂ) ∞ (boundaryWindowGL d σ c ε)

/-- **Non-vacuity (C).** For any domains `dseq m`, translations `σ m` and scales `ε m → 0⁺`, the
boundary windows at `2t₀ - 1` (`-1 ↔ t₀ = 0`, `1 ↔ t₀ = 1`) collapse the strip time to `t₀` on
every locus in `closedDisc \ {1}` with unique derivatives. -/
def BoundaryWindowsCollapse : Prop :=
  ∀ (dseq : ℕ → PolygonDomain 1) (σ ε : ℕ → ℝ) (t₀ : ℝ) (locus : Set ℂ), (t₀ = 0 ∨ t₀ = 1) →
    (∀ m, 0 < ε m) → Tendsto ε atTop (𝓝 0) → locus ⊆ closedDisc \ {1} →
    UniqueDiffOn ℝ locus →
    TimeCollapses dseq (fun m ↦ boundaryWindowGauge (dseq m) (σ m) ((2 * t₀ - 1 : ℝ) : ℂ) (ε m))
      locus t₀

/-! ## Every member of the class of ordinary-stage families -/

section Members

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : Dart E → Vec3) {ε : ℝ}
  (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : JainFirst.Analysis.HilbertParameters)

/-- **Action `equation-convergence--disc-window-data` (B).** For every member `P` of the class,
every stage `s`, every boundary time `t₀ ∈ {0, 1}` and all gauges collapsing the strip time to
`t₀` on a locus with unique derivatives: the pulled-back unary one-forms of `P.data s` converge to
`0` and the pulled-back structures converge to the round structure `J₀`, with every chart
derivative, uniformly on compacts. -/
def MemberDiscWindowDataConverges : Prop :=
  ∀ (P : OrdinaryStageFamily G φ a F aL) (s : Finset E) (dseq : ℕ → PolygonDomain 1)
    (r : ℕ → SphereAutomorphism) (locus : Set ℂ) (t₀ : ℝ), (t₀ = 0 ∨ t₀ = 1) →
    UniqueDiffOn ℝ locus → TimeCollapses dseq r locus t₀ →
    EquationConverges (I := sphereProductModel (Dart E))
      (fun m ↦ NativeInterface.oneForm (UnaryStrip.polygonData (P.data s) (dseq m)))
      (fun m w ↦ ((UnaryStrip.polygonData (P.data s) (dseq m)).complexStructure w).toEndomorphism)
      (fun _ _ _ ↦ 0)
      (fun _ y ↦ (V4.potentialProductStructure (Dart E)).toEndomorphism y)
      r locus

/-- **Unconditional member statement along the boundary windows (C).** -/
def MemberBoundaryWindowDataConverges : Prop :=
  ∀ (P : OrdinaryStageFamily G φ a F aL) (s : Finset E) (dseq : ℕ → PolygonDomain 1)
    (σ εs : ℕ → ℝ) (t₀ : ℝ) (locus : Set ℂ), (t₀ = 0 ∨ t₀ = 1) →
    (∀ m, 0 < εs m) → Tendsto εs atTop (𝓝 0) → locus ⊆ closedDisc \ {1} →
    UniqueDiffOn ℝ locus →
    EquationConverges (I := sphereProductModel (Dart E))
      (fun m ↦ NativeInterface.oneForm (UnaryStrip.polygonData (P.data s) (dseq m)))
      (fun m w ↦ ((UnaryStrip.polygonData (P.data s) (dseq m)).complexStructure w).toEndomorphism)
      (fun _ _ _ ↦ 0)
      (fun _ y ↦ (V4.potentialProductStructure (Dart E)).toEndomorphism y)
      (fun m ↦ boundaryWindowGauge (dseq m) (σ m) ((2 * t₀ - 1 : ℝ) : ℂ) (εs m)) locus

end Members

end JainFirst.Unconditional.DiscWindowData
