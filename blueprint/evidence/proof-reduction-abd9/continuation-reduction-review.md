# Additional continuation obligation reductions

Review baseline: `b8a70fa9593ce6608692b0c32701b776537c02a9` (10 December 2026).
The active baseline has 155 Open actions. PR #225 and the two further disc
retirements reserved by session 2653 are not credited here. This report does
not change the active graph, any Lean source, or the manuscript. Source hashes
were compared with the historical accepted records; no fresh compiler run is
claimed. The exact candidate edges and full original records are in
`continuation-reduction-candidates.json`.

## Recommended: use the general weighted-boundary theorem directly

Retire `continuation-homotopies--parameter-boundary-parity` as a separate Open
action. Its sole consumer is `continuation-homotopies--weighted-boundary`.
Preserve the two original premises, `parameter-boundary-topology` and
`parameter-weight-constancy`, directly at that consumer.

The already accepted theorem
`JainFirst.Pairwise.NativeCylindricalWeightedBoundary.weight_sum_eq_zero`
accepts an arbitrary compact Hausdorff one-manifold with boundary, an injective
finite enumeration of its entire geometric boundary, and a continuous discrete
weight with values in any characteristic-two commutative ring. Its type has
no cylindrical, autonomous, index-two, fixed-family, or particular moduli-space
hypothesis. It applies to the actual homotopy compactification itself.

The companion accepted theorem
`continuous_of_interior_and_boundary_sequences` gives continuity of the same
weight on a first-countable compactification from interior continuity and its
eventual value along every sequence approaching each boundary point. The
retained homotopy topology is metrizable. The original boundary-topology action
already identifies its complete boundary and its actual collars. The original
weight-constancy action supplies continuity on the unbroken locus. The weighted
boundary consumer already requires the actual collar class addition, common
coefficient labels and sewing law. Those same class identities provide the
boundary eventual-weight hypothesis. No equality on a replacement gluing map
or separately chosen class is used.

The resulting weighted boundary proof applies these two generic theorems
within its existing final boundary-term identification. No new compactification,
continuous-weight producer, boundary enumeration theorem or geometric adapter
is introduced. In particular, the class-addition and weight-constancy actions
remain Open. This saves one duplicated parity assembly, not its analytical inputs.

Both current source hashes match
`blueprint/evidence/native-cylindrical-weighted-off-diagonal-identity.json`:

| Source | SHA-256 |
| --- | --- |
| `NativeCylindricalWeightBoundaryParity.lean` | `0c0fa3521045bda4b3858f04e23b5a53944dabb03e2dfd4ebd5a6f65d8f8695c` |
| `NativeCylindricalWeightExtension.lean` | `ca17b5626cc59740c863004e6f8db4575b84f03b10a3f12f89ed314d13d7a92b` |

The evidence records strict checks, the original exact source, all six output
parts, and the required generic public heads. The native application of the
homotopy boundary theorem remains among the retained Open work.

## Recommended: eliminate the duplicate negative-index exclusion

Retire `continuation-homotopies--negative-bubble-remainder`. At every consumer
replace it by its original three premises:

- `continuation-homotopies--bubble-negative-index`;
- `continuation-regularity`;
- `continuation-analysis--parameter-regularity`.

The numerical action already concerns the actual remainder operator of the
same selected family and proves its negative expected dimension. For a fixed
K solution use its actual state derivative. For an H solution use its actual
state-plus-geometric-parameter derivative. The two retained regularity actions
state surjectivity of precisely these operators. The generic theorem
`JainFirst.Floer.SplitProduct.regular_index_nonneg` proves
`0 ≤ D.index` for every surjective continuous linear map D. Consequently the
numerical negative index and actual regularity are contradictory. No ordinary
translation slice, nonstationarity assertion or extra parameter is substituted.

The supporting theorem's current source is `JainFirst/Floer/SplitProductIndex.lean`,
SHA-256 `0ca637fe59a6a4b96c5cbbfa9df143840b8a5bd6edac4d7e1905a7ef14f616e1`.
This matches the project source binding in
`native-coherent-local-fullness-acceptance.json` and the qualified dependency
receipt in `selected-cylindrical-broken-weights-project-source-closure.json`
(receipt SHA-256 `50992fb0899cf80979ac5f9b7bdaf1a73f0dd77c2b6c8d0a081fd3352e14e106`).
The theorem itself is a rewrite by `ContinuousLinearMap.index_of_surjective`
followed by nonnegativity of a natural-number dimension.

This retirement does not remove extraction of an actual bubble, attachment of
its class, the numerical index loss, the actual Maslov-index theorem or
same-family regularity. Those are the real unfinished constructions. It
removes only the repeated contradiction after these results have been supplied.

## Recommended subject to independent review: use the checked geometric index formula

Retire `continuation-analysis--parameter-index`; preserve its original two
premises `parameter-fredholm` and `cylindrical-comparison--actual-index-attachment`
at each consumer. The former retains `parameter-sections` as a prerequisite.

The accepted PR #77 implementation proves
`NativeRelativeContinuationSection.moving_geometricDerivative_index` and
`compact_geometricDerivative_index` for the same literal nonlinear relative
section. The original Hilbert perturbation is held fixed; the remaining
finite-dimensional variable is the real geometric neck. The result is
`index(state-plus-neck derivative) = index(original state block) + 1`.
The map and frame both remain inside the derivative in the moving case. The
formula permits a zero or redundant parameter column. Restricting to the
identity face freezes that parameter and gives the unchanged state index;
there is no autonomous-translation subtraction.

The remaining native readout, coefficient-domain, common-weight and same-state
Fredholm attachments are exactly the already retained original
`parameter-sections` and `parameter-fredholm` constructions. Their original
contracts explicitly require the identical full continuation state block and
actual moving-boundary variation. The independent geometrical interpretation
of that same state index stays in `actual-index-attachment`. This proposal does
not promote either original producer or discharge the H-state attachment by
citing the fixed-K theorem.

Current hashes match the accepted source inventory for strict run
47873926158, proof `2ad2a777af0aaeeb1fd7e1e43c51de2a3f9faa6a`:

| Source | SHA-256 |
| --- | --- |
| `NativeRelativeContinuationSectionMoving.lean` | `e0a70767218dcf844f83b3ccb5a194511313cd0dca095a8f79c441e7fecf7c25` |
| `NativeRelativeContinuationSectionCompact.lean` | `26e903c981f60ff7d771be3c3db91e71b816763e196ceb6a54ada7ccb468a61f` |
| `NativeRelativeContinuationParameterFredholm.lean` | `633e83b81116ebc425eb5dc3702aaee4f98967c73cfbc9f4e27ffbd076b161ca` |

The exact inventory is
`blueprint/evidence/relative-continuation-sections/compiler-47873926158/expected-sources.json`.
The historical acceptance includes thirteen fresh implementation/audit roots,
287 originating declarations and 111 required public heads, using only the
standard three recursive axioms. The original remaining-attachments report
makes the same source/actual-producer distinction.

## Recommended substantive reduction: derive composition energy from compactness

Retire `continuation-homotopies--composition-total-energy` as an independent
neck-energy estimate. Its sole direct consumer is
`continuation-homotopies--composition-collar`, which already requires the
recovered index, physical-jet convergence, native finite energy and the general
parameter compactification. That compactification already requires the exact
parameter-limit-energy theorem and index-zero limit classification.

Fix an original composition pair b=(u1,u2), the original selected H family and
its original coherent correction g_b,tau. The following argument proves the
same energy convergence without estimating the gluing neck separately.

1. On a sufficiently late ray, the retained recovered-index action places each
   g_b,tau in the actual fixed-state-index-zero family. The general fixed-index
   bound gives one energy bound for this family.
2. Start with any sequence tau_n tending to infinity and any subsequence.
   The general ordered extraction and classification produce a further
   subsequence whose limit is a composition pair (v1,v2). At infinite neck,
   the original classification permits no extra autonomous level or bubble.
3. The two comparison-window centres in this extraction are canonical. The
   retained physical-jet convergence says that the SAME two recentered maps
   converge locally to u1 and u2. Extraction gives local convergence of those
   maps to v1 and v2. Uniqueness of pointwise limits and compactified-map
   extensionality identify v1=u1 and v2=u2, including their full chord paths.
   No comparison of independently selected autonomous translation centres is
   needed because these are continuation components with fixed source windows.
4. The retained general `parameter-limit-energy` theorem now gives energy
   convergence to E(u1)+E(u2) along the further subsequence. Every subsequence
   has such a further subsequence, so the usual subsequence criterion gives
   convergence of the original energy sequence. Since the original tau_n was
   arbitrary, the real-parameter limit follows.

The pointwise uniqueness step can use the accepted generic
`ContinuationLimitUniqueness.central_map_unique`, applied after each canonical
window reparametrization, followed by `central_full_ends_eq` and
`continuation_eq_of_map_eq`. Its current source hash
`83b20b3b48dfb236a264a9cecc0cf054f10516a3b7d2265546c600980a9dae71`
matches the exact input inventory of accepted strict run 48425471339
(`docs/validation/continuation-limit-uniqueness-268b/hosted-48425471339-recovered-readable-v1/input-equivalence-new.json`).
Its type accepts arbitrary original continuous compactified maps and uses only
compact-window convergence; no energy premise occurs in that lemma.
The final topological step is the existing `tendsto_of_subseq_tendsto`
sequence criterion (already used in project Lean proofs), or the equivalent
real epsilon/subsequence contradiction.

This is not an assumption of no neck energy: that conclusion remains the
unchanged general `parameter-limit-energy` action, needed independently to
construct the compactification. The redundant gluing-only proof is removed.
It is not circular: the general parameter compactification's dependency cone
contains neither composition corrections nor composition energy nor collars.
The retained composition-collar cone already contains every input above.
No new action and no strengthened existing producer is needed.

### End-breaking energy is not credited

Do not automatically make the same deletion for
`continuation-homotopies--end-breaking-total-energy`. At finite neck parameter,
the extracted autonomous centre and the prescribed gluing centre may differ.
One needs their bounded-relative-centre comparison, or a full no-extra-level
recognition argument for the original varying H data. The existing fixed-K
uniqueness theorem uses total energy and cannot be invoked in reverse to
supply the desired energy. Generic map comparison at bounded centres is
available, but the varying-family centre matching has not been discharged by
this audit. This candidate remains Open and is not included in the count.

## Other examined structural candidates, not credited here

`parameter-gluing`, `capped-weights--continuation-broken-class`, and
`continuation-maps--boundary-gluing` are assembly nodes whose child statements
appear to cover their complete conclusions. They should be checked for purely
duplicate packaging, but this report does not count them: the four reductions
above already have mathematical reuse arguments, and component/union carrier
attachments must not be erased merely from similarity of English statements.

Replacing all continuation homotopies by a fixed-Hamiltonian triangular map
still needs a new regular family varying only J, an exact continuation-cycle
area/index relation and a stationary diagonal count. The current admissible
families regularize by source-dependent Hamiltonians and have curvature.
Choosing equal endpoint Hamiltonians does not remove that term. The outgoing
compact comparison additionally changes the upper support. The previously
recorded missing outgoing gauge/regularity adapters therefore remain real.
This route is not counted as a saving.

## Accounting

If independently accepted, these four retirements give 155 -> 151 Open on
this baseline, with zero new actions and no status promotion of an unmet
producer. The later live-main merge must compute the count again and preserve
all peer progress. The two separate disc retirements in session 2653 would
compose with this count; they are not part of this contribution's credit.
