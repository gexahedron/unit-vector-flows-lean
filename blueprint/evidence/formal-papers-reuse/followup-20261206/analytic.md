# Interior analytic reuse follow-up — 6 December

Status: SOURCE-ONLY upstream comparison; the additive native-energy draft passed its
authorized strict Lean check. Recursive Std3 audit and canonical publication remain with
the parent. No canonical source, dependency, blueprint, Git, or owner file was changed.
Nothing here closes an open blueprint action. Exact file hashes and upstream
import closures are in `analytic-provenance.json`; action-by-action dispositions are in
`analytic-action-coverage.json`.

The follow-up did find a useful missing consumer: **local original-energy convergence
for the already selected C¹ continuation chart limit**. It also found that the two
removal/capping microlemmas and the C¹ strengthening needed before this consumer already
have exact native counterparts. The connected-bubble result is genuinely stronger in a
different direction (same-node incidence); it must not be conflated with a sharp mass
bound or with attachment of an already selected bubble.

## The useful additive draft

Intended canonical module:
`JainFirst.Pairwise.HamiltonianImageContinuationChartEnergy`.
Draft: `JainFirst.Pairwise.HamiltonianImageContinuationChartEnergy.lean` in this directory.

Public statements:

1. `tendstoLocallyUniformlyOn_continuationDensity_of_chartC1`.
   For **fixed actual** `D`, original lower/upper tracks and full input/output paths, let
   `u n : ContinuationStrip D lower upper input output`. On an open interior patch Ω, all
   maps lie in the same actual chart at a. Given the same C¹ coordinate limit v and local
   uniform convergence of the coordinate maps and their derivatives, the ORIGINAL
   `continuationDensity D (u n).map` converges locally uniformly to
   `form.floerEnergyDensity 0 D.hamiltonian ((extChartAt _ a).symm ∘ v)`.
2. `tendsto_setIntegral_continuationDensity_of_chartC1`.
   Under those same hypotheses, the integrals of these original densities converge on
   every compact `K ⊆ Ω` to the integral of that exact inverse-chart map's intrinsic
   density.

The true producer is
`JainFirst/Pairwise/HamiltonianImageContinuationChartC1.lean:106`,
`exists_continuationChart_C1_subseq_off_finset`. Apply the draft with `u := fun n ↦ u (φ n)`,
`Ω := Ω \ Z`, and **that same v**. The map-to-chart premises restrict from the producer's
original chart-confinement premise, and `hvchart` is its `MapsTo v C` followed by the
original `C ⊆ chart.target`. The draft asks for no energy convergence, energy equality,
additional subsequence, new map, CR-limit certificate, or changed datum. Nondegeneracy
of the same form is already a producer premise. It is not a weak Euclidean norm proxy:
the Hamiltonian time vector field remains explicitly subtracted in the chart jet
formula, whose equality to the physical intrinsic density is proved for any
differentiable map. The original continuation density equals that intrinsic density by
`Floer/ContinuationEnergy.lean:127`.

The original labels and endpoints remain in the type of the input strips. The output
is only an interior inverse-chart map and its density; this theorem does **not** show
that the limit extends to those boundaries or endpoints.

The local use is fixed-K continuation compactness (index-zero and index-one fibres):
mass on a compact subset of the regular locus is the mass of its retained central
component. It supplies no concentration mass, no neck limit, no energy at infinity,
no extraction across charts, no boundary compactness, and no global energy equality.
The state/parameter still belongs to the continuation owner.

Why this is not already the named local area theorem:

* `StableExtraction2Area.lean:156`,
  `tendsto_setIntegral_areaDensity_of_embedded_C1`, concerns **unperturbed**
  `boundaryAreaDensity` on a complex source, using a global smooth embedding. It does
  not read the literal continuation Hamiltonian term on the selected atlas chart.
* TauCeti `Floer/Action.lean:709`,
  `SymplecticForm.tendsto_integral_floerEnergyDensity_of_tendstoUniformlyOn`, is an
  action-difference argument on a periodic rectangle, with both boundary loops tending
  to the same loop and energy tending to zero. Those are different source data.
* TauCeti `Floer/Compactness/Manifold.lean:713` gives C¹ convergence and a global **upper
  bound** for the limit in a supplied symplectic chart. The existing actual ChartC1
  producer uses an arbitrary atlas chart and does not export the compact local energy
  equality above.

No PaperLib implementation is copied. The search lead is acknowledged in the file;
the proof uses native chart transport, continuous two-form coefficients, the existing
same-D C¹ theorem, and compact integration. The borrowed native proof pattern is
attributed in the module header. The five direct imports are recorded in the manifest.

## Exact comparison of the supplied microlemmas

### Derivative and energy convergence

Upstream `CurveRegularity.lean:1234`,
`TauCeti.tendsto_setIntegral_norm_fderiv_sub_sq_zero_of_tendstoLocallyUniformlyOn`, has a
real benefit beyond bare C⁰ convergence: for finite-dimensional V, fixed **continuous**
`J : V → V →L[ℝ] V` with `J² = -1`, C² maps `u n` and C² limit v solving that same
equation, it proves `∫K ‖Du n − Dv‖² → 0`. It does **not** assume sequence derivative
bounds. At :1333 the corresponding theorem gives convergence of integrals of a
**constant** bilinear form `B(Du n 1, Du n I)`. Both are valid interior tools; a missing
global compactification does not invalidate either microlemma.

For this actual continuation consumer, the stronger native route is already complete:

* TauCeti `Floer/DerivativeConvergence.lean:267`,
  `TauCeti.Floer.tendstoLocallyUniformlyOn_fderiv_of_floer`, handles smooth maps,
  **source-dependent J(z,x) and one-form X(z,x)**, C¹ coefficients, compact-local
  derivative bounds, and pointwise convergence. It **derives** C¹ regularity of v,
  locally uniform full derivative convergence, and the same equation.
* `HamiltonianImageContinuationChartC1.lean:35` reads this theorem on ℝ² for any
  finite-dimensional normed target; :106 applies it to the actual D, original chart,
  original Hamiltonian, and exactly the subsequence/limit chosen by ChartCompactness.
  The needed derivative bounds were already produced there.
* `StableExtraction2Area.lean:123,156` already reads C¹ convergence as locally uniform
  **native area density** and compact area-integral convergence, including within
  derivatives at a source edge, when the embedded-map hypotheses hold.

Thus the upstream weaker-regularity result remains a possible library addition for
future continuous-J applications, but it does not save work for the present smooth
data. Importing `CurveRegularity` brings two PaperLib modules / 2,899 lines. Its selective
L² proof uses the fixed-J linear conjugation helper, two local convergence lemmas, and
the compact covering argument (the local proof begins at :696). That is hundreds of
lines to port where the actual native C¹ consumer already exists. The new draft instead
adds the missing physical-density readback without repeating elliptic estimates.

### Puncture removal with the same map

Upstream `ManifoldNeck.lean:634`,
`DarbouxAtlas.exists_contMDiffOn_extend_puncture`, keeps u on the punctured ball and
produces a smooth fixed-J extension. Inputs include the uniform finite Darboux atlas,
taming, smooth punctured map, its fixed-J equation, and finite physical area.

Exact native counterpart:
`Unconditional/CrossBlock/Compactness/PunctureLimit.lean:560`,
`Confined.exists_contMDiffOn_update_of_finite_area_confined`. It needs a smooth embedding,
a compact confinement set K, the native symplectic form and tamed J, **C³** punctured u,
the native CR equation, and integrable original area. It produces `q ∈ K`, the actual
puncture limit, and the smooth extension `Function.update u z₀ q`. Off z₀ the selected
map is literally unchanged. It covers the actual noncompact cylindrical target by K.
No upstream port is needed.

### Sphere cap with the same affine plane and area

Upstream `ManifoldNeck.lean:896`,
`DarbouxAtlas.exists_sphere_compactification_of_plane`, produces a smooth metric-sphere
map v with `v (stereoSphere z) = w z`. Its public conclusion does not itself state the
total area equality.

Exact and stronger native consumer:
`Unconditional/CrossBlock/Compactness/SphereRemoval.lean:178`,
`Confined.exists_holomorphicSphere_of_finite_area_plane_confined`. The given C³ finite-area
plane u is preserved at **every** finite `OnePoint ℂ` coordinate, the resulting
`Floer.HolomorphicSphere J` has **exactly the same original area**, its infinity value is
the cocompact limit of u, and its entire image stays in the same K. The :110 one-point
extension theorem supplies native smoothness and the CR equation at infinity. This
already uses the sphere model consumed by JainFirst; no metric-sphere conversion,
reselection, or area reconstruction is necessary. A whole `ManifoldNeck` import would
bring seven PaperLib modules / 8,973 lines.

### Connected bubble through the retained node

Upstream `BubbleAnalysis.lean:852`,
`DarbouxAtlas.exists_connected_bubble_at_zero`, is **not** just another positive-area
sphere theorem. From fixed-J curves on `ball 0 R`, bounded physical area, a smooth
fixed-J limit on the entire ball, compact-open and L¹-area convergence off zero,
uniform positive energy concentration at zero, and the atlas/mean-value data, it
produces a nonconstant smooth sphere whose range contains **u_inf 0**.

This same-node conclusion was not found in the native confined local-sphere producer.
It is a genuine potential input to a future actual continuation building's node
matching. However:

* the public conclusion contains **no** `sphere.area ≤ concentration mass` estimate;
* it existentially chooses a connected bubble; it does not attach an independently
  selected native sphere from another extraction;
* it needs an already smooth/removable whole-ball limit and L¹ area convergence off
  the concentration point;
* it is an interior, fixed-J result, with no Lagrangian-boundary disc or moving-boundary
  conclusion.

For the current `cross-block-bubbles--profile-bubble-mass` acceptance contract, a
synchronized node-marked bubble is explicitly **not required**. The exact native
`LocalSphere.lean:56` already supplies a nonconstant sphere for the original frozen J,
area bounded above by the eventual **original local mass**, confinement, and the
rescaling subsequence with all chart jets. `Mass/BubbleCostSphere.lean:248` gives the
native lower bound `4π ≤ area`; `Mass/Literal.lean:63` combines it with the original
labelled-disc bounds into `FrozenBubbleCost` (2π budget). Replacing these by connected
bubbling would lose the public upper-bound interface and add an unnecessary node
condition. No port is proposed for that action.

For continuation node matching, retain this donor as **deferred, genuinely distinct**.
A direct full import costs ten PaperLib modules / 12,348 lines and requires native
same-D graph/confinement and area transport. A selective port of the connected proof
still includes the small-scale mass selection, neck control, constant-bubble analysis,
and induction. There is no small adapter that can manufacture the missing hypotheses.

## Five perspectives and actual remaining work

1. **Fixed interior continuation patch.** Source dependence and H do not obstruct local
   elliptic reuse: ChartC1 already handles them. The new draft attaches the original
   density to that exact retained limit. Uniform localization into charts is still an
   input; no source boundary or escaping end is compactified.
2. **Derivative/energy bridge.** Native C¹ is stronger than the donor L² estimate under
   the hypotheses actually available. The added readback preserves the physical
   Hamiltonian term and arbitrary chart two-form. Compact local equality is separate
   from total no-loss energy equality, particularly the base-stage `energy-equality` gap.
3. **Same-map puncture/cap.** Native confined removal and the OnePoint cap already retain
   the exact affine map, J, area and K. The missing continuation bubble producer cannot
   be replaced by merely assuming such a finite-area fixed-J plane.
4. **Small-bubble mass and native cost.** Native `LocalSphere`, `LocalDisc`, `BubbleCostSphere`,
   and `MassClosed` provide the stronger cost-facing interface. The open profile-mass
   action still needs attachment to the same selected aligned-end-reference datum and
   one retained profile chain. Index-one rigid finiteness is not the index-two mass theorem.
5. **Graph trick / parameters / boundary.** TauCeti `Floer/Graph.lean:398,425,433,463`
   constructs the exact autonomous graph structure, proves its square, regularity,
   and equation equivalence. Native `HamiltonianImageContinuationBoundaryGraph.lean:45`
   implements it for D, with :62 vertical readback to J at the original source point;
   `BoundaryInterior.lean:44` derives C¹ convergence and the exact frozen equation on
   positive-side windows. The closed-edge graph equation is not a proof of compactness
   or removal on the edge. For varying parameters, TauCeti
   `Floer/Compactness/Basic.lean:458,1146` and `Compactness/Manifold` already give extraction
   on **compact parameter windows**. Infinite-dimensional Hilbert parameter balls are
   not thereby compact. The new draft is fixed-D; a varying-D energy readback must retain
   parameter convergence and the actual limiting H/J. The one-real-parameter selected
   homotopy can use a compact parameter window, but its selected-family attachment,
   boundary pieces, matching, and escaping regimes remain the continuation owner's work.

## Verification boundary

The upstream scan found no literal `sorry`, `axiom`, or `megatheorem` markers in the
three PaperLib import closures; this is **not** recursive Std3 verification. No PaperLib
module is imported by the draft. The source-only upstream comparison and the new
conditional native statement must be distinguished from publication of an audited
canonical module.

The draft passed `leanq.py check ... --timeout 120 --agent paperlib-followup-energy`,
using Lean 4.36.0, `-j1 -M4096 -DwarningAsError=true`, in **18.2 seconds**. The successful
source SHA-256 is
`17accc2212b5616c50ad875f626ffa747290294f98b46f0a46041b7c7a4bbd65`.
The exact receipt and four earlier local elaboration repairs are preserved in
`analytic-draft-checks.json`. There were no missing prerequisite artifacts and no prerequisite rebuild.
The draft is now frozen at that checked hash by the parent's request; its opening
source-only status line is retained as a historical archival marker. The current
validation status is this report and `analytic-provenance.json`.

Proposed canonical build targets are the direct prerequisite
`JainFirst.Pairwise.HamiltonianImageContinuationChartC1`, the additive module
`JainFirst.Pairwise.HamiltonianImageContinuationChartEnergy`, and a separate exhaustive
origin/export/kind/recursive-Std3 audit of the additive module. The parent owns these
publication steps. The additive module has two public theorem heads and three private
declarations (jet-density definition, physical-density identity, continuity).

Independent statement review by `/root/reuse_referee` found the jet identity, local
uniform composition, compact domination, and same-map readback mathematically sound.
The theorem has exactly ChartC1's canonical self-model scope. For the actual trine
product model, the referee identified a short transport using two
`modelWithCornersSelf_prod` rewrites; the associated `ChartedSpace ModelProd` instance
normalization is **not** compiled in this draft and no direct trine specialization is
claimed. This is separate from the checked statement's applicability to its explicit
native self-model consumer.
