# Second-pass review: continuation collars and finite counts

Reviewed on 10 December 2026 against committed result
`ae82658f0ab95d0c5e68f2b638720e9759d4b026`, tree
`9443b8414394bed789ce8ee05c210161eba2dfc6`. That result has 137 Open
actions. The first nine retirements and their committed evidence are unchanged.

This report reviews two further candidates at their real consumers. It does
not edit the active graph, promote a status, or claim fresh Lean compilation.
The candidates receive no additional reduction credit until the reviewed
dependency substitutions have actually been applied and independently checked.

## Decisions and exact scope

| Candidate | Decision | Original inputs to preserve at every consumer |
| --- | --- | --- |
| `continuation-maps--breaking-collar` | Retire the separate `FaceCollars` construction after the same-map open-embedding proof | `breaking-local-fullness`, `breaking-native-continuity`, `breaking-carrier-finite` |
| `continuation-maps--finite-counts` | Retire the finiteness consequence of full sequential compactness and native regular isolation | `zero-dimensional-compactness`, `continuation-analysis--native-local-zeros`, `continuation-regularity` |

Neither conclusion requires a new independent geometric adapter. Short
applications, subtype restrictions and record definitions remain to be written
where their retained consumers are formalized. These are not new compiled
continuation-construction theorems. All actual correction, local-fullness,
compactness and count-identity producers keep their original requirements.

## 1. The exact continuation collar contract

The original statement explicitly asks that the retained maps `R ↦ g_b,R`
define `FaceCollars` for the native index-one fibre and its finite original
breaking carrier. The half-interval extension is in this very
`FaceCollars.Space`. Its original assumptions explicitly leave identification
with strip-level convergence to `breaking-coverage`, and global compactness
to the compactification assembly. It does not ask at this stage for an
embedding into a separately supplied geometric compactification.

For each original breaking b, `breaking-injectivity`, an unchanged ancestor
of `breaking-local-fullness`, supplies a threshold and injectivity of the
literal recovered map on its neck ray. The retained `breaking-native-continuity`
supplies continuity of that same map in `C(ChordInterval × ChordInterval, M)`.
The existing `ContinuationClassLocalConstancy.nativeTopology` is precisely
the topology induced by this compactified-map function. Thus
`continuous_induced_rng` and the original index-one subtype give continuity
in the required native fibre. The unchanged recovered-index action supplies
membership in that fibre. No translation quotient or new topology is used.

Local fullness states that the image of every open parameter interval around
a neck contains a neighbourhood of the corresponding point in that native
fibre. Such intervals form a basis of the open ray. Consequently the same
map is open: for a point in the image of any open parameter set, choose an
interval contained in the set and apply the stated neighbourhood property.
`IsOpenEmbedding.of_continuous_injective_isOpenMap` now supplies its open
embedding. Injectivity of the subtype map follows directly from the retained
injectivity under equality of the literal physical maps.

Choose a common positive threshold T above the finitely many original
thresholds and the original correction threshold. The empty breaking carrier
causes no exception: choose any positive T and the dependent assertions are
vacuous. Restrict each original map; do not select another correction.

The accepted source `JainFirst/Pairwise/NativeCoherentBrokenCollar.lean`
already supplies exactly the required construction, for an arbitrary target
space X and carrier B:

```lean
reciprocalNeckHomeomorph (hT : 0 < T) :
  Ioo (0 : ℝ) (1 / T) ≃ₜ Ioi T

collarOfOpenEmbedding (hT : 0 < T)
    (g : Ioi T → X) (hg : IsOpenEmbedding g) :
  Ioo (0 : ℝ) (1 / T) ≃ₜ Set.range g

faceCollarsOfOpenEmbedding (hT : 0 < T)
    (g : B → Ioi T → X) (hg : ∀ b, IsOpenEmbedding (g b)) :
  FaceCollars X B
```

`isOpenEmbedding_restrictRay` handles the later threshold.
`faceCollarsOfOpenEmbedding_chart` states literal readback to the original
map at the reciprocal neck. `mem_tail_faceCollarsOfOpenEmbedding` identifies
a collar tail with the image of the original map at necks above `1 / η`.
There is no representative, norm, frame or coefficient transport in these
theorems.

In `JainFirst/Unconditional/Gluing/CollarAssembly.lean`, the theorems
`closedCollar_zero`, `continuous_closedCollar` and
`isOpenEmbedding_closedCollar` construct and identify the extension with its
own boundary point. They require only the `FaceCollars` record; they do not
assume compactness, limit uniqueness or agreement with a prescribed geometric
convergence relation. The original target has exactly this limited scope.

Replace the retired action at both original consumers,
`continuation-maps--breaking-coverage` and
`continuation-maps--boundary-gluing`, by all three original prerequisites.
The actual all-tail equivalence with strip-level convergence, original energy
convergence and coverage remain unchanged. This argument does not remove an
H-family composition or end-breaking collar, whose original contracts also
require an extension into the retained H compactification.

## 2. Full continuation counts are finite

The original action counts the entire index-zero fibre of the same selected
K, with fixed complete chord paths and original boundary tracks. Its three
inputs already provide full sequential compactness, native zero-chart
coverage and surjectivity of the original state derivative. There is no
energy cutoff and no autonomous-translation quotient.

### Native regular isolation uses the actual same operator

`RetainedNativeChart`, in
`JainFirst/Pairwise/NativeSelectedContinuationRegularityData.lean`, retains:

- the literal selected family and original weight, tube and full ends;
- the joint smooth `sectionMap` and its actual fixed-state derivative;
- the Fredholm witness for that derivative;
- a homeomorphism between its local joint zero set and the original native
  parameter-and-map set, with exact parameter and physical-map readback.

`NativeRegularAt` in the same source retains the represented state x and
selected parameter c, its original Fredholm derivative
`fderiv ℝ (fun y ↦ C.sectionMap (y, c)) x`, its index equality with the
retained state operator, and surjectivity of that derivative. Smoothness on
the retained open region, with x in the original core, supplies the required
`HasFDerivAt`. Its Fredholm witness supplies finite-dimensional kernel.
Use the literal fixed-state index-zero predicate of the counted fibre;
do not substitute an arbitrary auxiliary index function or remove a
parameter from an H-family operator.
The original prerequisite closure already contains
`cylindrical-comparison--actual-index-attachment`; this was checked on the
137-Open graph. Its required attachment of the original index to that same
actual state operator remains explicit and is not supplied by finiteness.

At the unchanged TauCeti pin
`aa3cfad1274c06cff25f2b58848498b3c3f68d0f`, the exact theorem is in
`TauCeti/Analysis/Fredholm/LevelSet/Basic.lean`:

```lean
not_accPt_levelSet_of_index_eq_zero
    (hf : HasFDerivAt f f' a) (hf' : f'.range = ⊤)
    (hfin : FiniteDimensional 𝕜 f'.ker)
    (hindex : ContinuousLinearMap.index f' = 0) :
  ¬ AccPt a (𝓟 {x | f x = c})
```

The result only requires a first derivative, not a further uniform inverse
or gluing estimate. It is already used in the accepted project source
`NativeSelectedStageRegularIsolation.lean`, where the subsequent
`isOpen_singleton_iff_punctured_nhds` and
`nhds_ne_subtype_eq_bot_iff` steps convert this assertion to an open singleton
in the level set. Only this general theorem and elementary conversion are
reused here; the ordinary phase-slice or quotient-isolation theorem is not
applied to a continuation strip.

Restrict the same parameter-preserving zero-chart homeomorphism to the
selected parameter c. Its exact readback identifies this restriction with
the fixed-K native maps in the original open chart. Isolation therefore
transfers to an open singleton in the full fixed-K fibre, and hence in its
index-zero subfibre. This restriction uses only a fixed-coordinate subtype
and the displayed homeomorphism equality; it is not a new native-to-weighted
estimate or an independently chosen chart. Equality of continuation records
with the same `map` is proof irrelevance for their remaining fields.

### Full sequential compactness forces finiteness

The original `zero-dimensional-compactness` says that every sequence in this
entire original index-zero fibre has a subsequence converging to a point of
that same fibre. If the fibre were infinite, choose an injective sequence of
its points. A convergent subsequence must eventually lie in the open singleton
of its limit, and hence be eventually constant. This contradicts the
injectivity of the sequence and its strictly increasing subsequence map.
Thus the full carrier is finite.

This argument needs no global chart, finite chart cover, additional target
compactness or index-locally-constant theorem. Equivalently, the original
map topology is metrizable, so the pinned
`compactSpace_iff_seqCompactSpace` and `finite_of_compact_of_discrete` apply.
The direct sequence argument avoids adding even that metrizability step.

Replace the retired action by all three original prerequisites at its five
original consumers: `continuation-maps`,
`continuation-homotopies--parameter-convergence-topology`,
`continuation-homotopies--composition-preglue`,
`continuation-homotopies--composition-uniform-inverse`, and
`continuation-maps--breaking-carrier-finite`. If the separate
zero-dimensional-compactness assembly is also retired after its own review,
recursively propagate its original prerequisites. No compactness requirement
is discarded by doing so.

## 3. Source and acceptance checks

Every project source in the first six rows below has its current hash in the
active `complete-source-audit.json`. The collar source also matches
`native-coherent-broken-collars-4f7368f19dd0.action-review.json` exactly.
The local TauCeti and Mathlib sources were byte-compared with the Git blobs
at the unchanged project pins; all matched. No dependency upgrade is needed.

| Source | SHA-256 |
| --- | --- |
| `JainFirst/Pairwise/NativeCoherentBrokenCollar.lean` | `850719616e92e9505f51a92a7cf1b10aeaea8840e56a54ff6fefe292a2caab0f` |
| `JainFirst/Unconditional/Gluing/CollarAssembly.lean` | `ccda0621377dfc19fdf7c9329afb6a388d0cd08a84e43ba9cdd5b1d72a304fa9` |
| `JainFirst/Unconditional/ContinuationClassLocalConstancy/Topology.lean` | `d7ffb30303cb86f6a3d23032cf5d06279f88de49b428d63ea45e6ee7c54276ce` |
| `JainFirst/Pairwise/NativeSelectedContinuationRegularityData.lean` | `a890351859b165d005e9bb197bccbdf182eb96ca280d88a68dff553f7907d507` |
| `JainFirst/Pairwise/NativeSelectedContinuationZeroChartsSelectedHomeomorph.lean` | `c4a3d7b8aac0ec85c9a67e83160cd7e623444a64e86e578e2eaac4e7e4b6d0f8` |
| `JainFirst/Pairwise/NativeSelectedStageRegularIsolation.lean` | `2d83795e2909b35c27fa6582d0a00d05b7aab3ba13a866eb7214ca1ab62d94e8` |
| Pinned TauCeti `Analysis/Fredholm/LevelSet/Basic.lean` | `7f1cb73182b96228414ff34ba0462bab79d607adb9a8a870f187a6211d24a187` |
| Pinned Mathlib `Topology/Compactness/Compact.lean` | `cdc05494e34ec5d4163211223acf44d4c980629cac5542a52ca6d7360d80754e` |
| Pinned Mathlib `Topology/Sequences.lean` | `fc1aac3a45c86b94a2e603371d6f41fb5203ec0896f888d43a9c0041b468478e` |

The project acceptance entry points are
`native-continuation-regularity.json` (SHA-256
`4d69d3548b81b31cf9500ee4424149f84bdeb8ad4708c6405553431c81808620`),
`native-continuation-zero-charts.json` (SHA-256
`b4f4f90eef421e021a4a54daed57ced6eed864ebe1adc0356182f6997e904976`),
and the collar action review above (SHA-256
`2c56088b1a708c687e1043eeb5812409de93939cdb2980c585892eede3463406`).
These are historical accepted inputs, not a new compilation receipt.

## 4. Accounting and exclusions

If both reviewed substitutions are applied without other changes, they remove
two Open actions and introduce none. The actual active-graph diff and its
independent validation must determine the published count; this report alone
does not change the currently committed 137 Open actions.
An in-memory-only substitution of these two candidates produced 760 nodes,
615 Proved, 135 Open and 10 Conditional, with no missing dependencies or cycle.
For every surviving node, its prerequisite closure was exactly the original
closure minus these two IDs. Neither candidate has a conditional-hypothesis
pointer. The actual graph remained at 762 nodes and 137 Open.

The broader H composition/end-breaking collars were not counted: their
extensions must lie in a pre-existing H convergence topology. The diagonal
`indexZeroContinuation_finite` energy-zero theorem was not used for arbitrary
K: its uniqueness hypotheses have the wrong scope. No new external Floer
import, cutoff, quotient, index convention or native carrier is introduced.
